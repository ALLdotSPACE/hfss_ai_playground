#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
migrate_hfss_2021_to_2026.py
============================

Rebuild an HFSS 2021.2 project (.aedt) in AEDT 2026 *without* going through the
ACIS -> Parasolid conversion that AEDT 2026 asks you to do in AEDT 2024 R2.

How it works
------------
An .aedt file is plain text ($begin/$end blocks).  It stores the full,
parametric modeler history (CreateBox, Move, Subtract, ... with the original
expressions), plus variables, materials, boundaries, ports, mesh operations,
setups, sweeps and far-field setups.  This script:

  1. parses the 2021.2 .aedt file (no AEDT needed for this step),
  2. opens AEDT 2026 through PyAEDT (ansys-aedt-core) in a NEW project,
  3. re-creates, per HFSS design:
       project/design variables -> materials -> coordinate systems ->
       geometry history (replayed op by op, so it stays parametric) ->
       object attributes -> boundaries/ports -> mesh ops -> setups/sweeps ->
       infinite-sphere setups
  4. saves the new project and writes a JSON report of everything that could
     not be migrated automatically.

Face-based assignments (ports, boundaries on faces) need the old face IDs
mapped to the new ones.  Face IDs are kernel-dependent, so faces are matched
geometrically.  For a reliable mapping, run the companion script
``export_from_2021.py`` once inside AEDT 2021.2: it writes face
"fingerprints" (area, centre, vertex centroid) and SAT copies of every body.
Without it the script falls back to the face geometry cached in the .aedt
file (works for faces created by booleans, often not for primitive faces).

The SAT bodies are also used for objects whose history cannot be replayed
(imported/purged bodies, UDMs, "create object from face", ...), and for the
``--geometry sat`` fallback mode (whole geometry imported, non-parametric).

Usage
-----
  # 1) Look at what is in the file and what is/isn't supported (no AEDT needed)
  python migrate_hfss_2021_to_2026.py old.aedt --inspect [--verbose]

  # 2) Dry run: generate every AEDT call into a log, without AEDT
  python migrate_hfss_2021_to_2026.py old.aedt -o new_2026.aedt --dry-run

  # 3) Real run in AEDT 2026
  python migrate_hfss_2021_to_2026.py old.aedt -o new_2026.aedt --version 2026.1 \
         [--migration-dir old_migration] [--geometry history|sat] [--non-graphical]

Requirements: Python 3.8+, ``pip install ansys-aedt-core`` (only for the real run).
The source file is only read, never modified.  The output project is never
overwritten unless --overwrite is given.
"""
from __future__ import annotations

import argparse
import csv
import json
import logging
import math
import os
import re
import sys
from collections import Counter, OrderedDict

LOG = logging.getLogger("hfss_migrate")


def safe_name(name):
    """Must match export_from_2021.py."""
    return re.sub(r"[^A-Za-z0-9_.-]", "_", str(name))


# =============================================================================
# 1. .aedt parser
# =============================================================================
_BEGIN_RE = re.compile(r"^\$begin\s+'(.*)'\s*$")
_END_RE = re.compile(r"^\$end\s+'(.*)'\s*$")
_KEY = r"([^=\(\['\$][^=\(\[']*?)"
_KV_RE = re.compile("^" + _KEY + r"\s*=(.*)$", re.S)
_ARR_RE = re.compile("^" + _KEY + r"\[\s*(\d*)\s*:?(.*)\]$", re.S)
_FUNC_RE = re.compile("^" + _KEY + r"\((.*)\)$", re.S)
_INT_RE = re.compile(r"^[+-]?\d+$")
_FLOAT_RE = re.compile(r"^[+-]?(\d+\.?\d*|\.\d+)([eE][+-]?\d+)?$")


class Block(object):
    """One $begin/$end block. entries = ordered (kind, key, value) tuples,
    kind in {"kv", "arr", "func", "block", "raw"}."""

    __slots__ = ("name", "parent", "entries")

    def __init__(self, name, parent=None):
        self.name = name
        self.parent = parent
        self.entries = []

    def blocks(self, name=None):
        return [v for k, _, v in self.entries if k == "block" and (name is None or v.name == name)]

    def child(self, name):
        for k, _, v in self.entries:
            if k == "block" and v.name == name:
                return v
        return None

    def get(self, key, default=None):
        for k, kk, v in self.entries:
            if k in ("kv", "arr", "func") and kk == key:
                return v
        return default

    def getall(self, key):
        return [v for k, kk, v in self.entries if k in ("kv", "arr", "func") and kk == key]

    def walk(self):
        stack = list(reversed(self.blocks()))
        while stack:
            b = stack.pop()
            yield b
            stack.extend(reversed(b.blocks()))

    def find_first(self, name):
        for b in self.walk():
            if b.name == name:
                return b
        return None

    def find_all(self, name):
        return [b for b in self.walk() if b.name == name]

    def find_key(self, key):
        v = self.get(key)
        if v is not None:
            return v
        for b in self.walk():
            v = b.get(key)
            if v is not None:
                return v
        return None

    def __repr__(self):
        return "<Block %r (%d entries)>" % (self.name, len(self.entries))


def _split_top(s):
    out, buf, depth, inq, i = [], [], 0, False, 0
    while i < len(s):
        c = s[i]
        if inq:
            buf.append(c)
            if c == "\\" and i + 1 < len(s):
                buf.append(s[i + 1])
                i += 2
                continue
            if c == "'":
                inq = False
        elif c == "'":
            inq = True
            buf.append(c)
        elif c in "([":
            depth += 1
            buf.append(c)
        elif c in ")]":
            depth -= 1
            buf.append(c)
        elif c == "," and depth == 0:
            out.append("".join(buf).strip())
            buf = []
        else:
            buf.append(c)
        i += 1
    tail = "".join(buf).strip()
    if tail or out:
        out.append(tail)
    return out


def _scalar(tok):
    t = tok.strip()
    if t == "":
        return ""
    if len(t) >= 2 and t[0] == "'" and t[-1] == "'":
        return t[1:-1].replace("\\'", "'")
    tl = t.lower()
    if tl == "true":
        return True
    if tl == "false":
        return False
    if _INT_RE.match(t):
        return int(t)
    if _FLOAT_RE.match(t):
        return float(t)
    m = re.match(r"^\[\s*\d*\s*:?(.*)\]$", t, re.S)
    if m:
        return [_scalar(x) for x in _split_top(m.group(1))]
    m = re.match(r"^[A-Za-z_]*\((.*)\)$", t, re.S)
    if m:
        return [_scalar(x) for x in _split_top(m.group(1))]
    return t


def _quotes_balanced(s):
    n, i = 0, 0
    while i < len(s):
        if s[i] == "\\":
            i += 2
            continue
        if s[i] == "'":
            n += 1
        i += 1
    return n % 2 == 0


def _consume(stack, s):
    m = _BEGIN_RE.match(s)
    if m:
        b = Block(m.group(1), stack[-1])
        stack[-1].entries.append(("block", b.name, b))
        stack.append(b)
        return
    m = _END_RE.match(s)
    if m:
        name = m.group(1)
        for i in range(len(stack) - 1, 0, -1):
            if stack[i].name == name:
                del stack[i:]
                return
        return
    m = _KV_RE.match(s)
    if m:
        stack[-1].entries.append(("kv", m.group(1).strip(), _scalar(m.group(2))))
        return
    m = _ARR_RE.match(s)
    if m:
        stack[-1].entries.append(("arr", m.group(1).strip(), [_scalar(x) for x in _split_top(m.group(3))]))
        return
    m = _FUNC_RE.match(s)
    if m:
        stack[-1].entries.append(("func", m.group(1).strip(), [_scalar(x) for x in _split_top(m.group(2))]))
        return
    stack[-1].entries.append(("raw", None, s[:200]))


def parse_aedt(path):
    root = Block("<file>")
    stack = [root]
    pending, pending_n = None, 0
    with open(path, "r", encoding="latin-1", newline="") as fh:
        for raw in fh:
            line = raw.rstrip("\r\n")
            if pending is not None:
                pending += "\n" + line
                pending_n += 1
                if _quotes_balanced(pending) or pending_n > 500:
                    _consume(stack, pending.strip())
                    pending = None
                continue
            s = line.strip()
            if not s:
                continue
            if not s.startswith("$") and not _quotes_balanced(s):
                pending, pending_n = s, 0
                continue
            _consume(stack, s)
    if pending:
        _consume(stack, pending.strip())
    return root


# --- block -> AEDT scripting argument array ----------------------------------
def to_args(block, name=None, drop=(), override=None):
    """Convert a parsed block into the ["NAME:xxx", "key:=", value, ...] form used by
    the AEDT scripting API (the file format mirrors the API arguments)."""
    override = override or {}
    out = ["NAME:" + (name or block.name)]
    for kind, key, val in block.entries:
        if kind == "raw" or key in drop:
            continue
        if kind == "block":
            if key in override:
                if override[key] is not None:
                    out.append(override[key])
                continue
            out.append(to_args(val))
            continue
        if key in override:
            if override[key] is None:
                continue
            val = override[key]
        out.extend([key + ":=", val])
    return out


# =============================================================================
# 2. Model extraction
# =============================================================================
# Parameter-block name -> oEditor creation method (signature: params, attributes)
PRIMITIVES = {
    "BoxParameters": "CreateBox",
    "CylinderParameters": "CreateCylinder",
    "SphereParameters": "CreateSphere",
    "ConeParameters": "CreateCone",
    "TorusParameters": "CreateTorus",
    "PolyhedronParameters": "CreateRegularPolyhedron",
    "RectangleParameters": "CreateRectangle",
    "CircleParameters": "CreateCircle",
    "EllipseParameters": "CreateEllipse",
    "RegularPolygonParameters": "CreateRegularPolygon",
    "PolylineParameters": "CreatePolyline",
    "RegionParameters": "CreateRegion",
    "EquationBasedCurveParameters": "CreateEquationCurve",
    "EquationBasedSurfaceParameters": "CreateEquationSurface",
    "BondwireParameters": "CreateBondwire",
}
# Parameter-block name -> (oEditor method, API block name)  (signature: selections, params)
MODIFIERS = {
    "TranslateParameters": ("Move", "TranslateParameters"),
    "RotateParameters": ("Rotate", "RotateParameters"),
    "MirrorParameters": ("Mirror", "MirrorParameters"),
    "ScaleParameters": ("Scale", "ScaleParameters"),
    "VectorSweepParameters": ("SweepAlongVector", "VectorSweepParameters"),
    "AxisSweepParameters": ("SweepAroundAxis", "AxisSweepParameters"),
    "SheetThickenParameters": ("ThickenSheet", "SheetThickenParameters"),
    "SplitToParameters": ("Split", "SplitToParameters"),
    "SplitParameters": ("Split", "SplitToParameters"),
    "HelixParameters": ("CreateHelix", "HelixParameters"),
    "PathSweepParameters": ("SweepAlongPath", "PathSweepParameters"),
}
DUPLICATES = {
    "DuplicateToAlongLineParameters": ("DuplicateAlongLine", "DuplicateToAlongLineParameters"),
    "DuplicateAlongLineParameters": ("DuplicateAlongLine", "DuplicateToAlongLineParameters"),
    "DuplicateAroundAxisParameters": ("DuplicateAroundAxis", "DuplicateAroundAxisParameters"),
    "DuplicateToAroundAxisParameters": ("DuplicateAroundAxis", "DuplicateAroundAxisParameters"),
    "DuplicateToMirrorParameters": ("DuplicateMirror", "DuplicateToMirrorParameters"),
    "DuplicateMirrorParameters": ("DuplicateMirror", "DuplicateToMirrorParameters"),
}
BOOLEANS = {
    "SubtractParameters": "Subtract", "UniteParameters": "Unite", "IntersectParameters": "Intersect",
}
BOOLEAN_TYPES = {"Subtract": "Subtract", "Unite": "Unite", "Intersect": "Intersect"}
NOPARAM_OPS = {"CoverLines": "CoverLines", "CoverSurfaces": "CoverSurfaces",
               "SeparateBody": "SeparateBody", "Connect": "Connect"}
CS_PARAMS = {"RelativeCSParameters", "FaceCSParameters", "ObjectCSParameters"}
DERIVED_RE = re.compile(r"dup|clone|separat|split|section|copy|paste", re.I)
# keys in parameter blocks that are file-internal (IDs, kernel info)
INTERNAL = {"KernelVersion", "TargetID", "SourceID", "BlankPart", "ToolParts", "NumToolParts",
            "TargetPart", "ToolPart", "ToolPartIDs", "BlankPartID", "ParentPartID",
            "ReferenceCoordSystemID", "TargetPartID", "ToolID", "ToolIDs"}
NON_PARAM_CHILDREN = {"OperationIdentity", "Attributes", "Operations", "Dependencies",
                      "GeomTopolBasedOperationIdentityHelper"}
VAR_BLOCKS = {"Properties", "LocalVariables", "ProjectVariables", "Variables"}


class Op(object):
    __slots__ = ("id", "pid", "blk", "ptype", "params", "pname", "suppressed", "cs_name")

    def __init__(self, blk, owner_pid):
        self.blk = blk
        self.id = blk.get("ID", -1)
        ppid = blk.get("ParentPartID", -1)
        self.pid = ppid if isinstance(ppid, int) and ppid >= 0 else owner_pid
        self.ptype = str(blk.get("OperationType", "") or "")
        self.params = None
        for b in blk.blocks():
            if b.name not in NON_PARAM_CHILDREN and b.name.endswith("Parameters"):
                self.params = b
                break
        self.pname = self.params.name if self.params is not None else ""
        self.suppressed = blk.get("IsSuppressed", False) is True
        self.cs_name = None

    def kind(self):
        pn, pt = self.pname, self.ptype
        if pn in CS_PARAMS or "CoordinateSystem" in pt:
            return "cs"
        if pn in PRIMITIVES:
            return "primitive"
        if pn in BOOLEANS or pt in BOOLEAN_TYPES:
            return "boolean"
        if pn in DUPLICATES:
            return "duplicate"
        if pn in MODIFIERS:
            return "modifier"
        if pt in NOPARAM_OPS:
            return "noparam"
        if DERIVED_RE.search(pt + " " + pn):
            return "derived"
        return "unsupported"

    def label(self):
        return self.ptype or self.pname or "?"


class Part(object):
    __slots__ = ("pid", "name", "attrs", "ops", "top", "first_op")

    def __init__(self, pid, name, attrs, ops, top):
        self.pid, self.name, self.attrs, self.ops, self.top = pid, name, attrs, ops, top
        self.first_op = min([o.id for o in ops]) if ops else None


def _collect_vars(block, exclude=()):
    out = OrderedDict()
    blocks = [block] + [b for b in block.walk()]
    excl = set(id(x) for x in exclude)
    for b in blocks:
        # skip anything inside an excluded block
        p, skip = b, False
        while p is not None:
            if id(p) in excl:
                skip = True
                break
            p = p.parent
        if skip or b.name not in VAR_BLOCKS:
            continue
        for k, kk, v in b.entries:
            if k == "func" and kk == "VariableProp" and len(v) >= 4:
                out[str(v[0])] = {"value": str(v[3]), "flags": str(v[1]), "desc": str(v[2])}
    return out


class DesignModel(object):
    def __init__(self, blk):
        self.blk = blk
        self.name = str(blk.get("Name", blk.name))
        self.solution_type = str(blk.find_key("SolutionType") or "DrivenModal")
        self.gc = blk.find_first("GeometryCore")
        gc = self.gc or blk
        self.units = gc.get("Units") or gc.find_key("Units") or "mm"
        self.kernel = gc.get("NativeKernel") or gc.find_key("NativeKernel")
        self.variables = _collect_vars(blk)
        self.parts = OrderedDict()
        self.ops = []
        self.cs_ops = []
        self.cs_ids = {1: "Global"}
        self.file_faces = {}
        if self.gc is not None:
            self._extract_geometry()
        self.boundaries = self._children_of("Boundaries", "BoundType")
        self.mesh_ops = self._children_of("MeshOperations", "Type")
        self.setups = []
        an = blk.find_first("AnalysisSetup")
        if an is not None:
            ss = an.child("SolveSetups") or an
            self.setups = [b for b in ss.blocks() if b.get("SetupType") is not None]
        self.farfield = []
        rf = blk.find_first("RadField")
        if rf is not None:
            ff = rf.child("FarFieldSetups")
            if ff is not None:
                self.farfield = [b for b in ff.blocks() if b.get("SetupType") is not None]
        self.nearfield_count = 0
        if rf is not None and rf.child("NearFieldSetups") is not None:
            self.nearfield_count = len([b for b in rf.child("NearFieldSetups").blocks() if b.get("SetupType")])
        opt = blk.find_first("Optimetrics")
        self.optimetrics_count = len([b for b in opt.walk() if b.get("SetupType")]) if opt is not None else 0
        udm = self.gc.find_first("UserDefinedModels") if self.gc is not None else None
        self.udm_count = len(udm.blocks()) if udm is not None else 0
        lists = self.gc.find_first("GeometryEntityLists") if self.gc is not None else None
        self.list_count = len(lists.blocks()) if lists is not None else 0

    def _children_of(self, container, required_key):
        c = self.blk.find_first(container)
        if c is None:
            return []
        return [b for b in c.blocks() if b.get(required_key) is not None]

    def _extract_geometry(self):
        seen = set()
        for gp in self.gc.find_all("GeometryPart"):
            attrs = gp.child("Attributes") or Block("Attributes")
            opsb = gp.child("Operations")
            blks = opsb.blocks("Operation") if opsb is not None else []
            if not blks:
                continue
            last = max(blks, key=lambda b: b.get("ID", -1))
            pid = last.get("ParentPartID", -1)
            if not isinstance(pid, int) or pid < 0:
                continue
            top = gp.parent is not None and gp.parent.name == "ToplevelParts"
            ops = [Op(b, pid) for b in blks]
            name = str(attrs.get("Name", "Part%d" % pid))
            if pid in self.parts:  # keep the top-level definition if duplicated
                if not top:
                    continue
            self.parts[pid] = Part(pid, name, attrs, [o for o in ops if o.pid == pid], top)
            for o in ops:
                if o.id not in seen:
                    seen.add(o.id)
                    self.ops.append(o)
        # coordinate systems
        for b in self.gc.walk():
            if b.name != "Operation" or id(b) in seen:
                continue
            o = Op(b, -1)
            if o.kind() != "cs" or o.id in seen:
                continue
            seen.add(o.id)
            a = b.child("Attributes")
            nm = (a.get("Name") if a is not None else None) or b.get("Name")
            if nm is None and b.parent is not None:
                pa = b.parent.child("Attributes")
                nm = pa.get("Name") if pa is not None else None
            o.cs_name = str(nm or "CS%d" % o.id)
            self.cs_ops.append(o)
            for cid in (b.get("ID"), b.get("ParentPartID"), b.get("CoordinateSystemID")):
                if isinstance(cid, int) and cid > 1:
                    self.cs_ids[cid] = o.cs_name
        self.ops.sort(key=lambda o: o.id)
        # cached face geometry (fallback face matching)
        for b in self.gc.walk():
            if b.name != "Face":
                continue
            fid = b.get("ID")
            if not isinstance(fid, int):
                continue
            area = b.find_key("Area")
            uv = b.find_key("FcUVMid")
            if isinstance(area, (int, float)) and isinstance(uv, list) and len(uv) >= 3:
                try:
                    self.file_faces[fid] = (float(area), [float(x) for x in uv[:3]])
                except (TypeError, ValueError):
                    pass

    def top_parts(self):
        return [p for p in self.parts.values() if p.top]


class ProjectModel(object):
    def __init__(self, path):
        self.path = path
        self.root = parse_aedt(path)
        self.proj = self.root.child("AnsoftProject") or self.root
        self.designs = []
        dblocks = []
        for b in self.proj.blocks():
            if b.child("ModelSetup") is not None or b.find_first("GeometryCore") is not None:
                dblocks.append(b)
        self.designs = [DesignModel(b) for b in dblocks]
        self.project_vars = OrderedDict(
            (k, v) for k, v in _collect_vars(self.proj, exclude=dblocks).items() if k.startswith("$"))
        self.materials = []
        defs = self.proj.child("Definitions") or self.proj.find_first("Definitions")
        if defs is not None and defs.child("Materials") is not None:
            self.materials = defs.child("Materials").blocks()
        self.datasets = 0
        ds = self.proj.find_first("ProjectDatasets")
        if ds is not None:
            self.datasets = len(ds.blocks())


# =============================================================================
# 3. Inspect
# =============================================================================
def inspect(pm, verbose=False):
    p = print
    p("Project file : %s" % pm.path)
    p("Designs      : %d" % len(pm.designs))
    p("Project vars : %d   Materials: %d   Project datasets: %d (not migrated)"
      % (len(pm.project_vars), len(pm.materials), pm.datasets))
    for d in pm.designs:
        p("\n=== Design '%s'  [%s]  units=%s  kernel=%s ===" % (d.name, d.solution_type, d.units, d.kernel))
        p("  design variables : %d" % len(d.variables))
        if verbose:
            for k, v in d.variables.items():
                p("     %-24s = %s" % (k, v["value"]))
        tops = d.top_parts()
        p("  parts            : %d top-level, %d consumed by booleans" % (len(tops), len(d.parts) - len(tops)))
        p("  coord systems    : %d" % len(d.cs_ops))
        kinds = Counter()
        unsup = Counter()
        unsup_parts = {}
        for o in d.ops:
            k = o.kind()
            kinds[(k, o.label())] += 1
            if k == "unsupported" or (k == "cs" and o.pname == "FaceCSParameters"):
                unsup[o.label()] += 1
                pt = d.parts.get(o.pid)
                unsup_parts.setdefault(o.label(), set()).add(pt.name if pt else str(o.pid))
        for o in d.cs_ops:
            if o.pname != "RelativeCSParameters":
                unsup["CS:" + o.pname] += 1
        p("  operations       : %d" % len(d.ops))
        for (k, lab), n in sorted(kinds.items()):
            p("     %-12s %-34s x%d" % (k, lab, n))
        if unsup:
            p("  !! not replayable (SAT body import from 2021.2 export will be used if available):")
            for lab, n in unsup.items():
                p("     %-30s x%d  parts: %s" % (lab, n, ", ".join(sorted(unsup_parts.get(lab, [])))[:200]))
        p("  boundaries/ports : %d" % len(d.boundaries))
        for b in d.boundaries:
            f, o = b.get("Faces"), b.get("Objects")
            p("     %-28s %-22s faces=%s objects=%s" % (b.name, b.get("BoundType"),
                                                         len(f) if isinstance(f, list) else 0,
                                                         len(o) if isinstance(o, list) else 0))
        p("  mesh operations  : %d" % len(d.mesh_ops))
        for s in d.setups:
            sw = s.child("Sweeps")
            nsw = len([x for x in sw.blocks()]) if sw is not None else 0
            p("  setup            : %-20s %-14s sweeps=%d" % (s.name, s.get("SetupType"), nsw))
        p("  far-field setups : %d   near-field: %d (not migrated)" % (len(d.farfield), d.nearfield_count))
        p("  cached face geom : %d faces (fallback face matching)" % len(d.file_faces))
        p("  NOT migrated     : optimetrics=%d, UDMs=%d, face/edge lists=%d, reports, field overlays"
          % (d.optimetrics_count, d.udm_count, d.list_count))
        if verbose:
            p("  --- operation log ---")
            for o in d.ops:
                pt = d.parts.get(o.pid)
                p("   #%-6s %-10s %-26s part=%-20s cs=%s" % (o.id, o.kind(), o.label(),
                                                             pt.name if pt else o.pid,
                                                             o.blk.get("ReferenceCoordSystemID")))


# =============================================================================
# 4. Backends (real AEDT via PyAEDT, or dry run)
# =============================================================================
def _num(v):
    try:
        return float(v)
    except (TypeError, ValueError):
        m = re.match(r"^\s*([+-]?[\d.eE+-]+)", str(v))
        return float(m.group(1)) if m else None


class AedtBackend(object):
    dry = False

    def __init__(self, version, non_graphical, out_path):
        try:
            from ansys.aedt.core import Desktop, Hfss
        except ImportError:  # older installs
            from pyaedt import Desktop, Hfss  # type: ignore
        self._Hfss = Hfss
        self.version = version
        self.non_graphical = non_graphical
        self.out_path = os.path.abspath(out_path)
        self.desktop = Desktop(version=version, non_graphical=non_graphical, new_desktop=True)
        self.app = None
        self.editor = None

    # --- project / design
    def new_design(self, name, solution_type):
        kw = dict(design=name, solution_type=solution_type, version=self.version, new_desktop=False,
                  non_graphical=self.non_graphical)
        kw["project"] = self.out_path if self.app is None else self.app.project_name
        self.app = self._Hfss(**kw)
        self.editor = self.app.modeler.oeditor

    def set_units(self, units):
        self.editor.SetModelUnits(["NAME:Units Parameter", "Units:=", units, "Rescale:=", False])

    def set_variable(self, name, value, desc=""):
        ok = self.app.variable_manager.set_variable(name, expression=value, description=desc or None)
        if ok is False:
            raise RuntimeError("set_variable returned False")

    # --- raw calls
    def editor_call(self, method, *args):
        return getattr(self.editor, method)(*args)

    def module_call(self, module, method, *args):
        return getattr(self.app.odesign.GetModule(module), method)(*args)

    def defmgr_call(self, method, *args):
        return getattr(self.app.odefinition_manager, method)(*args)

    # --- object helpers
    def list_objects(self):
        n = int(self.editor.GetNumObjects())
        return [str(self.editor.GetObjectName(i)) for i in range(n)]

    def rename(self, old, new):
        self.editor.ChangeProperty(["NAME:AllTabs", ["NAME:Geometry3DAttributeTab", ["NAME:PropServers", old],
                                                     ["NAME:ChangedProps", ["NAME:Name", "Value:=", new]]]])

    def change_props(self, name, props):
        self.editor.ChangeProperty(["NAME:AllTabs", ["NAME:Geometry3DAttributeTab", ["NAME:PropServers", name],
                                                     ["NAME:ChangedProps"] + props]])

    def delete(self, names):
        if names:
            self.editor.Delete(["NAME:Selections", "Selections:=", ",".join(names)])

    def set_wcs(self, cs):
        self.editor.SetWCS(["NAME:SetWCS Parameter", "Working Coordinate System:=", cs,
                            "RegionDepCSOk:=", False])

    def import_cad(self, path):
        try:
            ok = self.app.modeler.import_3d_cad(path)
            if ok is False:
                raise RuntimeError("import_3d_cad returned False")
        except Exception:
            self.editor.Import(["NAME:NativeBodyParameters", "HealOption:=", 0, "Options:=", "-1",
                                "FileType:=", "UnRecognized", "MaxStitchTol:=", -1,
                                "ImportFreeSurfaces:=", False, "GroupByAssembly:=", False,
                                "CreateGroup:=", False, "STLFileUnit:=", "Auto", "MergeFacesAngle:=", -1,
                                "PointCoincidenceTol:=", 1e-06, "CreateLightweightPart:=", False,
                                "ImportMaterialNames:=", False, "SeparateDisjointLumps:=", False,
                                "SourceFile:=", path])

    def face_info(self, name):
        out = []
        for fid in self.editor.GetFaceIDs(name):
            fid = int(fid)
            try:
                area = float(self.editor.GetFaceArea(fid))
            except Exception:
                area = None
            center = None
            try:
                c = self.editor.GetFaceCenter(fid)
                if c and len(c) >= 3:
                    center = [float(x) for x in c[:3]]
            except Exception:
                pass
            verts = []
            try:
                for vid in self.editor.GetVertexIDsFromFace(fid):
                    verts.append([float(x) for x in self.editor.GetVertexPosition(int(vid))[:3]])
            except Exception:
                pass
            out.append({"id": fid, "area": area, "center": center, "vcen": _centroid(verts), "nv": len(verts)})
        return out

    def save(self):
        self.app.save_project(self.out_path)

    def close(self):
        try:
            self.desktop.release_desktop(close_projects=self.non_graphical, close_on_exit=self.non_graphical)
        except Exception:
            pass


class DryRunBackend(object):
    """Records every call and simulates object names, so the replay logic can be
    checked without AEDT. Output: <out>.dryrun.txt"""
    dry = True

    def __init__(self, out_path):
        self.out_path = out_path
        self.calls = []
        self.objs = []
        self.design = None

    def _rec(self, *call):
        self.calls.append("[%s] %s" % (self.design, json.dumps(call, default=str)))

    def new_design(self, name, solution_type):
        self.design = name
        self.objs = []
        self._rec("NewDesign", name, solution_type)

    def set_units(self, u):
        self._rec("SetModelUnits", u)

    def set_variable(self, n, v, d=""):
        self._rec("SetVariable", n, v)

    def module_call(self, module, method, *args):
        self._rec(module, method, *args)

    def defmgr_call(self, method, *args):
        self._rec("DefinitionManager", method, *args)
        return False

    def editor_call(self, method, *args):
        self._rec("oEditor", method, *args)
        if method.startswith("Create") and method not in ("CreateRelativeCS", "CreateHelix"):
            attrs = args[1] if len(args) > 1 else []
            nm = attrs[attrs.index("Name:=") + 1] if "Name:=" in attrs else method[6:]
            self.objs.append(self._unique(nm))
        elif method.startswith("Duplicate"):
            src = args[0][2]
            p = args[1]
            n = p[p.index("NumClones:=") + 1] if "NumClones:=" in p else 2
            try:
                n = int(float(n))
            except (TypeError, ValueError):
                n = 2
            if method == "DuplicateMirror":
                n = 2
            for i in range(1, n):
                self.objs.append(self._unique("%s_%d" % (src, i)))
        elif method in ("Subtract", "Unite", "Intersect"):
            sel, par = args[0], args[1]
            keep = par[par.index("KeepOriginals:=") + 1]
            if not keep:
                if method == "Subtract":
                    tools = sel[sel.index("Tool Parts:=") + 1].split(",")
                else:
                    tools = sel[sel.index("Selections:=") + 1].split(",")[1:]
                self.objs = [o for o in self.objs if o not in tools]

    def _unique(self, nm):
        base, i = nm, 1
        while nm in self.objs:
            nm = "%s%d" % (base, i)
            i += 1
        return nm

    def list_objects(self):
        return list(self.objs)

    def rename(self, old, new):
        self._rec("Rename", old, new)
        self.objs = [new if o == old else o for o in self.objs]

    def change_props(self, name, props):
        self._rec("ChangeProperty", name, props)

    def delete(self, names):
        self._rec("Delete", names)
        self.objs = [o for o in self.objs if o not in names]

    def set_wcs(self, cs):
        self._rec("SetWCS", cs)

    def import_cad(self, path):
        self._rec("Import", path)
        self.objs.append(self._unique(os.path.splitext(os.path.basename(path))[0]))

    def face_info(self, name):
        return []

    def save(self):
        with open(self.out_path + ".dryrun.txt", "w") as fh:
            fh.write("\n".join(self.calls))

    def close(self):
        pass


def _centroid(pts):
    if not pts:
        return None
    n = float(len(pts))
    return [sum(p[i] for p in pts) / n for i in range(3)]


def _dist(a, b):
    return math.sqrt(sum((a[i] - b[i]) ** 2 for i in range(3)))


# =============================================================================
# 5. Face mapping
# =============================================================================
class FaceMapper(object):
    def __init__(self, be, design, csv_path, final_names, report):
        self.be = be
        self.d = design
        self.report = report
        self.final_names = final_names  # set of object names present in new model
        self.src = {}  # old fid -> dict(obj, area, center, vcen)
        self.cache = {}
        if csv_path and os.path.isfile(csv_path):
            with open(csv_path, newline="") as fh:
                rows = [r for r in fh if not r.startswith("#")]
            for r in csv.DictReader(rows):
                try:
                    fid = int(r["face_id"])
                except (KeyError, ValueError):
                    continue
                c = [_num(r.get(k)) for k in ("cx", "cy", "cz")]
                v = [_num(r.get(k)) for k in ("vx", "vy", "vz")]
                self.src[fid] = {"obj": r["object"], "area": _num(r.get("area")),
                                 "center": c if None not in c else None,
                                 "vcen": v if None not in v else None}
            LOG.info("  face fingerprints loaded: %d faces from %s", len(self.src), csv_path)

    def _faces(self, obj):
        if obj not in self.cache:
            try:
                self.cache[obj] = self.be.face_info(obj)
            except Exception as e:
                LOG.debug("face_info(%s) failed: %s", obj, e)
                self.cache[obj] = []
        return self.cache[obj]

    @staticmethod
    def _best(ref_area, ref_pt, cands, pt_key_order, tol_rel):
        best, best_s, ambiguous = None, None, False
        for f in cands:
            if f["area"] is None or ref_area is None:
                continue
            ra = abs(f["area"] - ref_area) / max(abs(ref_area), 1e-30)
            if ra > 2e-3:
                continue
            size = math.sqrt(max(abs(ref_area), 1e-30))
            d = None
            if ref_pt is not None:
                for key in pt_key_order:
                    if f.get(key) is not None:
                        d = _dist(ref_pt[key] if isinstance(ref_pt, dict) else ref_pt, f[key]) \
                            if (not isinstance(ref_pt, dict) or ref_pt.get(key) is not None) else None
                        if d is not None:
                            break
                if d is None or d > tol_rel * size + 1e-9:
                    continue
            s = (d or 0.0) + ra * size
            if best_s is not None and abs(s - best_s) < 1e-12 and ref_pt is None:
                ambiguous = True
            if best_s is None or s < best_s:
                best, best_s = f, s
        if ambiguous:
            return None
        return best

    def map(self, old_fid):
        if self.be.dry:
            return old_fid
        s = self.src.get(old_fid)
        if s is not None and s["obj"] in self.final_names:
            ref = {"center": s["center"], "vcen": s["vcen"]}
            if ref["center"] is None and ref["vcen"] is None:
                ref = None
            f = self._best(s["area"], ref, self._faces(s["obj"]), ("center", "vcen"), 1e-3)
            if f is not None:
                return f["id"]
        ff = self.d.file_faces.get(old_fid)
        if ff is not None:
            area, uv = ff
            cands = []
            for obj in self.final_names:
                cands.extend(self._faces(obj))
            f = self._best(area, uv, cands, ("center", "vcen"), 2e-2)
            if f is not None:
                return f["id"]
        return None


# =============================================================================
# 6. Migration
# =============================================================================
BOUND_FUNCS = {
    "Radiation": "AssignRadiation", "Perfect E": "AssignPerfectE", "Perfect H": "AssignPerfectH",
    "Finite Conductivity": "AssignFiniteCond", "Impedance": "AssignImpedance",
    "Layered Impedance": "AssignLayeredImp", "Anisotropic Impedance": "AssignAnisotropicImpedance",
    "Lumped RLC": "AssignLumpedRLC", "Symmetry": "AssignSymmetry",
    "Master": "AssignMaster", "Slave": "AssignSlave", "Primary": "AssignPrimary", "Secondary": "AssignSecondary",
    "Lattice Pair": "AssignLatticePair", "Lumped Port": "AssignLumpedPort", "Wave Port": "AssignWavePort",
    "Floquet Port": "AssignFloquetPort", "Circuit Port": "AssignCircuitPort", "Terminal": "AssignTerminal",
    "Plane Incident Wave": "AssignPlaneWave", "Screening Impedance": "AssignScreeningImpedance",
}
BOUND_FALLBACK = {"AssignMaster": ("AssignPrimary", {}), "AssignSlave": ("AssignSecondary", {"Master": "Primary"}),
                  "AssignPrimary": ("AssignMaster", {}), "AssignSecondary": ("AssignSlave", {"Primary": "Master"})}
MESH_FUNCS = {
    "LengthBased": "AssignLengthOp", "SkinDepthBased": "AssignSkinDepthOp",
    "DensityControlBased": "AssignDensityControlOp", "SurfApproxBased": "AssignTrueSurfOp",
    "CurvilinearElements": "AssignCurvilinearElementsOp", "ModelResolutionBased": "AssignModelResolutionOp",
    "CylindricalGap": "AssignCylindricalGapOp", "CurvatureExtraction": "AssignCurvatureExtractionOp",
}
SETUP_MINIMAL = ["SolveType", "Frequency", "MaxDeltaS", "MaximumPasses", "MinimumPasses", "MinimumConvergedPasses",
                 "PercentRefinement", "IsEnabled", "BasisOrder", "DoLambdaRefine", "DoMaterialLambda",
                 "SetLambdaTarget", "Target", "UseMaxTetIncrease", "PortAccuracy", "UseABCOnPort",
                 "SetPortMinMaxTri", "EnableSolverDomains", "SaveAnyFields", "SaveRadFieldsOnly"]
ATTR_KEYS = ["Flags", "Color", "Transparency", "PartCoordinateSystem", "UDMId", "MaterialValue",
             "SurfaceMaterialValue", "SolveInside", "ShellElement", "ShellElementThickness",
             "IsMaterialEditable", "UseMaterialAppearance", "IsLightweight"]


def map_solution_type(s):
    s = s.lower()
    if "terminal" in s:
        return "Terminal"
    if "eigen" in s:
        return "Eigenmode"
    if "transient" in s:
        return "Transient"
    if "sbr" in s:
        return "SBR+"
    if "characteristic" in s:
        return "Characteristic"
    return "Modal"


class DesignMigrator(object):
    def __init__(self, be, pm, d, mig_dir, geometry_mode, report):
        self.be, self.pm, self.d = be, pm, d
        self.mig_dir = mig_dir
        self.geometry_mode = geometry_mode
        self.rep = report
        self.live = {}          # pid -> current object name
        self.frozen = set()     # pids imported from SAT (final shape, skip their later ops)
        self.pending = []       # new objects not yet associated with a part
        self.objs = []
        self.wcs = "Global"
        self.cs_names = dict(d.cs_ids)
        self._warned_cs = set()
        sn = safe_name(d.name)
        self.faces_csv = os.path.join(mig_dir, sn + "_faces.csv") if mig_dir else None
        self.all_sat = os.path.join(mig_dir, sn + "_all.sat") if mig_dir else None
        self.bodies_dir = os.path.join(mig_dir, sn + "_bodies") if mig_dir else None

    # ---------------------------------------------------------------- utils
    def warn(self, msg, *a):
        m = msg % a if a else msg
        LOG.warning("  [%s] %s", self.d.name, m)
        self.rep["warnings"].append(m)

    def _refresh(self):
        before = set(self.objs)
        self.objs = self.be.list_objects()
        after = set(self.objs)
        return [o for o in self.objs if o not in before], [o for o in before if o not in after]

    def _call(self, method, *args):
        try:
            self.be.editor_call(method, *args)
            return True
        except Exception as e:
            self.warn("oEditor.%s failed: %s | args=%s", method, e, json.dumps(args, default=str)[:600])
            return False

    def _cs(self, cid):
        if cid in self.cs_names:
            return self.cs_names[cid]
        if cid not in self._warned_cs:
            self._warned_cs.add(cid)
            self.warn("unknown coordinate system id %s -> using Global", cid)
        return "Global"

    def _set_wcs(self, cid):
        name = self._cs(cid if isinstance(cid, int) else 1)
        if name != self.wcs:
            try:
                self.be.set_wcs(name)
                self.wcs = name
            except Exception as e:
                self.warn("SetWCS(%s) failed: %s", name, e)

    def _attributes(self, part, name):
        out = ["NAME:Attributes", "Name:=", name]
        a = part.attrs if part is not None else Block("Attributes")
        for k in ATTR_KEYS:
            v = a.get(k)
            if v is None:
                continue
            if k == "PartCoordinateSystem":
                v = self._cs(v) if isinstance(v, int) else v
            if k == "UDMId":
                v = ""
            out.extend([k + ":=", v])
        if "PartCoordinateSystem:=" not in out:
            out.extend(["PartCoordinateSystem:=", self.wcs])
        return out

    def _sel(self, names):
        return ["NAME:Selections", "Selections:=", ",".join(names), "NewPartsModelFlag:=", "Model"]

    def _ref_ids(self, params):
        ids = []
        if params is None:
            return ids
        for k, key, v in params.entries:
            if k not in ("kv", "arr", "func"):
                continue
            kl = key.lower()
            if kl.startswith("num") or not any(t in kl for t in ("part", "tool", "path", "blank", "profile")):
                continue
            for x in (v if isinstance(v, list) else [v]):
                if isinstance(x, int) and x >= 0:
                    ids.append(x)
        return ids

    def _name(self, pid):
        if pid in self.live:
            return self.live[pid]
        p = self.d.parts.get(pid)
        self.warn("operation references part %s (%s) which does not exist yet", pid, p.name if p else "?")
        return None

    def _assign_new(self, new, removed):
        for r in removed:
            for pid, nm in list(self.live.items()):
                if nm == r:
                    del self.live[pid]
            if r in self.pending:
                self.pending.remove(r)
        known = set(self.live.values())
        by_final = {}
        for p in self.d.parts.values():
            if p.pid not in self.live:
                by_final.setdefault(p.name, p.pid)
        for n in new:
            if n in known:
                continue
            if n in by_final:
                self.live[by_final.pop(n)] = n
            else:
                self.pending.append(n)

    # ---------------------------------------------------------------- variables
    def variables(self):
        todo = list(self.d.variables.items())
        for _ in range(5):
            failed = []
            for k, v in todo:
                try:
                    self.be.set_variable(k, v["value"], v["desc"])
                except Exception as e:
                    failed.append((k, v, e))
            if not failed or len(failed) == len(todo):
                todo = failed
                break
            todo = [(k, v) for k, v, _ in failed]
        for item in todo:
            self.warn("variable %s = %s could not be created: %s", item[0], item[1]["value"], item[2])

    # ---------------------------------------------------------------- geometry
    def geometry(self):
        if self.geometry_mode == "sat" or self.d.gc is None:
            return self._geometry_from_sat()
        items = sorted(self.d.ops + self.d.cs_ops, key=lambda o: o.id)
        for o in items:
            if o.suppressed:
                continue
            try:
                self._replay(o)
            except Exception as e:  # never stop the whole migration
                self.warn("op #%s %s failed: %s", o.id, o.label(), e)
        # leftovers
        if self.pending:
            self.warn("objects created during replay but not matched to a part: %s", ", ".join(self.pending))

    def _replay(self, o):
        k = o.kind()
        if k == "cs":
            return self._create_cs(o)
        self._set_wcs(o.blk.get("ReferenceCoordSystemID", 1))
        part = self.d.parts.get(o.pid)
        if o.pid not in self.live:
            return self._create_part(o, k, part)
        if o.pid in self.frozen:
            if k == "boolean" and o.params is not None and o.params.get("KeepOriginals") is not True:
                tools = [self.live[i] for i in self._ref_ids(o.params) if i != o.pid and i in self.live]
                if tools:
                    self.be.delete(tools)
                    self._assign_new(*self._refresh())
            return
        if part is not None and o.id == part.first_op:
            return  # part already produced by an earlier op (duplicate / separate ...)
        name = self.live[o.pid]
        ok = True
        if k == "modifier":
            method, api = MODIFIERS[o.pname]
            sel = [name]
            if method == "SweepAlongPath":
                sel += [self._name(i) for i in self._ref_ids(o.params) if i != o.pid]
            ok = self._call(method, self._sel([s for s in sel if s]), to_args(o.params, api, INTERNAL))
        elif k == "duplicate":
            method, api = DUPLICATES[o.pname]
            ok = self._call(method, self._sel([name]), to_args(o.params, api, INTERNAL),
                            ["NAME:Options", "DuplicateAssignments:=", False],
                            ["CreateGroupsForNewObjects:=", False])
        elif k == "boolean":
            method = BOOLEANS.get(o.pname) or BOOLEAN_TYPES[o.ptype]
            p = o.params or Block("x")
            ids = self._ref_ids(p)
            blank = p.get("BlankPart", o.pid)
            tools = [self._name(i) for i in ids if i != blank]
            tools = [t for t in tools if t]
            bname = self.live.get(blank, name)
            keep = p.get("KeepOriginals", False) is True
            if not tools:
                self.warn("boolean #%s on %s has no resolvable tool parts", o.id, bname)
                return
            if method == "Subtract":
                sel = ["NAME:Selections", "Blank Parts:=", bname, "Tool Parts:=", ",".join(tools)]
            else:
                sel = ["NAME:Selections", "Selections:=", ",".join([bname] + tools)]
            par = ["NAME:%sParameters" % method, "KeepOriginals:=", keep, "TurnOnNBodyBoolean:=", True]
            try:
                self.be.editor_call(method, sel, par)
            except Exception:
                ok = self._call(method, sel, par[:3])
        elif k == "noparam":
            method = NOPARAM_OPS[o.ptype]
            if method == "SeparateBody":
                ok = self._call(method, self._sel([name]), ["CreateGroupsForNewObjects:=", False])
            elif method == "Connect":
                others = [self._name(i) for i in self._ref_ids(o.params)]
                ok = self._call(method, ["NAME:Selections", "Selections:=", ",".join([name] + [x for x in others if x])])
            else:
                ok = self._call(method, self._sel([name]))
        elif k == "derived":
            return
        else:
            self.warn("op #%s '%s' on '%s' is not supported -> skipped (geometry of this object may differ)",
                      o.id, o.label(), name)
            return
        if ok:
            self._assign_new(*self._refresh())

    def _create_part(self, o, k, part):
        final = part.name if part is not None else "Part%d" % o.pid
        if k == "primitive":
            tmp = final if final not in self.objs else "mig_%d" % o.pid
            if self._call(PRIMITIVES[o.pname], to_args(o.params, drop=INTERNAL), self._attributes(part, tmp)):
                new, removed = self._refresh()
                if new:
                    self.live[o.pid] = new[0]
                    self._assign_new(new[1:], removed)
            return
        dup_like = bool(DERIVED_RE.search(o.ptype + " " + o.pname))
        if self.pending and dup_like:
            self.live[o.pid] = self.pending.pop(0)
            return
        body = os.path.join(self.bodies_dir, safe_name(final) + ".sat") if self.bodies_dir else None
        if body and os.path.isfile(body) and (part is None or part.top):
            try:
                self.be.import_cad(body)
                new, removed = self._refresh()
                if new:
                    self.live[o.pid] = new[0]
                    self.frozen.add(o.pid)
                    self.rep["sat_bodies"].append(final)
                    self._assign_new(new[1:], removed)
                    LOG.info("  '%s' (op %s) imported from SAT body (non-parametric)", final, o.label())
                    return
            except Exception as e:
                self.warn("SAT import of %s failed: %s", body, e)
        if self.pending:
            self.live[o.pid] = self.pending.pop(0)
            self.warn("'%s' (op %s) matched by order to object '%s' - please check", final, o.label(),
                      self.live[o.pid])
            return
        self.warn("cannot create '%s': first op '%s' not replayable and no SAT body found%s", final, o.label(),
                  "" if self.bodies_dir else " (run export_from_2021.py and pass --migration-dir)")

    def _create_cs(self, o):
        self._set_wcs(o.blk.get("ReferenceCoordSystemID", 1))
        if o.pname != "RelativeCSParameters":
            self.warn("coordinate system '%s' (%s) not supported -> objects using it are built in Global",
                      o.cs_name, o.pname)
            for cid, nm in list(self.cs_names.items()):
                if nm == o.cs_name:
                    self.cs_names[cid] = "Global"
            return
        if self._call("CreateRelativeCS", to_args(o.params, drop=INTERNAL),
                      ["NAME:Attributes", "Name:=", o.cs_name]):
            self.wcs = o.cs_name

    def _geometry_from_sat(self):
        if not self.all_sat or not os.path.isfile(self.all_sat):
            self.warn("--geometry sat requested but %s not found", self.all_sat)
            return
        self.be.import_cad(self.all_sat)
        new, _ = self._refresh()
        names = set(new)
        for p in self.d.top_parts():
            if p.name in names:
                self.live[p.pid] = p.name
            else:
                self.warn("object '%s' not found in imported SAT", p.name)
        self.rep["sat_bodies"].append("<all>")

    # ---------------------------------------------------------------- finalize objects
    def finalize_objects(self):
        tops = self.d.top_parts()
        # two-phase rename to the original names
        to_rename = [(p, self.live[p.pid]) for p in tops if p.pid in self.live and self.live[p.pid] != p.name]
        for p, cur in to_rename:
            tmp = "zzmig_%d" % p.pid
            try:
                self.be.rename(cur, tmp)
                self.live[p.pid] = tmp
            except Exception as e:
                self.warn("rename %s failed: %s", cur, e)
        for p, _ in to_rename:
            try:
                self.be.rename(self.live[p.pid], p.name)
                self.live[p.pid] = p.name
            except Exception as e:
                self.warn("rename to %s failed: %s", p.name, e)
        self._refresh()
        # attributes
        for p in tops:
            if p.pid not in self.live:
                self.warn("object '%s' is MISSING in the new model", p.name)
                continue
            a = p.attrs
            props = []
            mat = a.get("MaterialValue")
            if isinstance(mat, str) and mat.strip('"'):
                props.append(["NAME:Material", "Value:=", mat if mat.startswith('"') else '"%s"' % mat])
            if isinstance(a.get("SolveInside"), bool):
                props.append(["NAME:Solve Inside", "Value:=", a.get("SolveInside")])
            col = a.get("Color")
            if isinstance(col, str):
                rgb = re.findall(r"\d+", col)
                if len(rgb) == 3:
                    props.append(["NAME:Color", "R:=", int(rgb[0]), "G:=", int(rgb[1]), "B:=", int(rgb[2])])
            tr = a.get("Transparency")
            if isinstance(tr, (int, float)):
                props.append(["NAME:Transparent", "Value:=", float(tr)])
            if "NonModel" in str(a.get("Flags", "")):
                props.append(["NAME:Model", "Value:=", False])
            for pr in props:
                try:
                    self.be.change_props(self.live[p.pid], [pr])
                except Exception as e:
                    self.warn("set %s on %s failed: %s", pr[0][5:], p.name, e)
        final = set(self.live.get(p.pid) for p in tops)
        extra = [o for o in self.objs if o not in final]
        if extra:
            self.warn("extra objects in new model (not in original): %s", ", ".join(extra))
        self.rep["objects_ok"] = len([p for p in tops if p.pid in self.live])
        self.rep["objects_total"] = len(tops)

    # ---------------------------------------------------------------- assignments
    def _assignment_override(self, blk, what, fm):
        ov = {}
        faces, objs = blk.get("Faces"), blk.get("Objects")
        n_ok = 0
        if isinstance(faces, list) and faces:
            mapped = [fm.map(f) for f in faces]
            bad = [f for f, m in zip(faces, mapped) if m is None]
            good = [m for m in mapped if m is not None]
            if bad:
                self.warn("%s '%s': %d/%d faces could not be mapped (old ids %s)", what, blk.name, len(bad),
                          len(faces), bad[:10])
            ov["Faces"] = good if good else None
            n_ok += len(good)
        if isinstance(objs, list) and objs:
            names = []
            for pid in objs:
                p = self.d.parts.get(pid)
                if p is not None and p.pid in self.live:
                    names.append(p.name)
                else:
                    self.warn("%s '%s': object id %s not found", what, blk.name, pid)
            ov["Objects"] = names if names else None
            n_ok += len(names)
        has_target = isinstance(faces, list) and faces or isinstance(objs, list) and objs
        return ov, (n_ok > 0 or not has_target)

    def boundaries(self, fm):
        for b in self.d.boundaries:
            if isinstance(b.get("ParentBndID"), int) and b.get("ParentBndID") >= 0:
                self.warn("child boundary/terminal '%s' skipped (re-run auto-assign terminals if needed)", b.name)
                continue
            btype = str(b.get("BoundType"))
            func = BOUND_FUNCS.get(btype)
            if func is None:
                self.warn("boundary '%s' of type '%s' not supported", b.name, btype)
                continue
            ov, ok = self._assignment_override(b, "boundary", fm)
            if not ok:
                self.warn("boundary '%s' skipped: no target could be resolved", b.name)
                continue
            args = to_args(b, drop={"ID", "BoundType", "IsComponent", "ParentBndID"}, override=ov)
            try:
                self.be.module_call("BoundarySetup", func, args)
                self.rep["boundaries"] += 1
            except Exception as e:
                fb = BOUND_FALLBACK.get(func)
                if fb:
                    try:
                        args2 = []
                        for a in args:
                            if isinstance(a, str):
                                for k_old, k_new in fb[1].items():
                                    if a == k_old + ":=":
                                        a = k_new + ":="
                            args2.append(a)
                        self.be.module_call("BoundarySetup", fb[0], args2)
                        self.rep["boundaries"] += 1
                        continue
                    except Exception:
                        pass
                self.warn("%s('%s') failed: %s", func, b.name, e)

    def mesh_ops(self, fm):
        for m in self.d.mesh_ops:
            t = str(m.get("Type"))
            func = MESH_FUNCS.get(t)
            if func is None:
                self.warn("mesh operation '%s' of type '%s' not supported", m.name, t)
                continue
            ov, ok = self._assignment_override(m, "mesh op", fm)
            if not ok:
                self.warn("mesh op '%s' skipped: no target resolved", m.name)
                continue
            try:
                self.be.module_call("MeshSetup", func, to_args(m, drop={"ID", "Type"}, override=ov))
                self.rep["mesh_ops"] += 1
            except Exception as e:
                self.warn("%s('%s') failed: %s", func, m.name, e)

    def setups(self):
        for s in self.d.setups:
            stype = str(s.get("SetupType"))
            drop = {"SetupType", "ID", "Sweeps", "NextUniqueID", "MoveBackForward"}
            try:
                self.be.module_call("AnalysisSetup", "InsertSetup", stype, to_args(s, drop=drop))
            except Exception as e:
                minimal = ["NAME:" + s.name]
                for k in SETUP_MINIMAL:
                    if s.get(k) is not None:
                        minimal.extend([k + ":=", s.get(k)])
                mf = s.child("MultipleAdaptiveFreqsSetup")
                if mf is not None:
                    minimal.append(to_args(mf))
                try:
                    self.be.module_call("AnalysisSetup", "InsertSetup", stype, minimal)
                    self.warn("setup '%s' created with reduced settings (full args failed: %s) - review it",
                              s.name, e)
                except Exception as e2:
                    self.warn("setup '%s' failed: %s", s.name, e2)
                    continue
            self.rep["setups"] += 1
            sw = s.child("Sweeps")
            for swp in (sw.blocks() if sw is not None else []):
                try:
                    self.be.module_call("AnalysisSetup", "InsertFrequencySweep", s.name,
                                        to_args(swp, drop={"ID", "SetupType"}))
                    self.rep["sweeps"] += 1
                except Exception as e:
                    self.warn("sweep '%s' of setup '%s' failed: %s", swp.name, s.name, e)

    def farfield(self):
        for f in self.d.farfield:
            if str(f.get("SetupType")) != "Infinite Sphere":
                self.warn("far-field setup '%s' (%s) not supported", f.name, f.get("SetupType"))
                continue
            try:
                self.be.module_call("RadField", "InsertFarFieldSphereSetup", to_args(f, drop={"SetupType", "ID"}))
                self.rep["farfield"] += 1
            except Exception as e:
                self.warn("far-field '%s' failed: %s", f.name, e)

    # ---------------------------------------------------------------- run
    def run(self):
        d = self.d
        LOG.info("Design '%s': units=%s, %d variables, %d ops, %d top-level objects", d.name, d.units,
                 len(d.variables), len(d.ops), len(d.top_parts()))
        try:
            self.be.set_units(d.units)
        except Exception as e:
            self.warn("SetModelUnits(%s) failed: %s", d.units, e)
        self.variables()
        self.geometry()
        self.finalize_objects()
        try:
            self.be.set_wcs("Global")
        except Exception:
            pass
        fm = FaceMapper(self.be, d, self.faces_csv, set(p.name for p in d.top_parts() if p.pid in self.live),
                        self.rep)
        if not self.be.dry and not fm.src:
            self.warn("no face fingerprints (%s) - face-based ports/boundaries rely on cached file geometry only",
                      self.faces_csv)
        self.boundaries(fm)
        self.mesh_ops(fm)
        self.setups()
        self.farfield()
        for what, n in (("optimetrics setups", d.optimetrics_count), ("near-field setups", d.nearfield_count),
                        ("UDMs", d.udm_count), ("face/edge lists", d.list_count)):
            if n:
                self.warn("%d %s not migrated - recreate manually", n, what)


def migrate_materials(be, pm, report):
    n = 0
    for m in pm.materials:
        args = to_args(m, drop={"ModTime", "Library", "LibLocation", "ModSinceLib"})
        try:
            be.defmgr_call("AddMaterial", args)
            n += 1
        except Exception:
            try:
                be.defmgr_call("EditMaterial", m.name, args)
                n += 1
            except Exception as e:
                msg = "material '%s' could not be created/edited: %s" % (m.name, e)
                LOG.warning(msg)
                report["warnings"].append(msg)
    report["materials"] = n


def migrate(pm, args):
    out = os.path.abspath(args.output)
    if os.path.exists(out) and not args.overwrite and not args.dry_run:
        sys.exit("Output %s exists. Choose another name or pass --overwrite." % out)
    mig_dir = args.migration_dir
    if mig_dir is None:
        cand = os.path.join(os.path.dirname(os.path.abspath(pm.path)),
                            safe_name(os.path.splitext(os.path.basename(pm.path))[0]) + "_migration")
        mig_dir = cand if os.path.isdir(cand) else None
    LOG.info("Migration data dir (2021.2 export): %s", mig_dir or "<none>")
    designs = [d for d in pm.designs if not args.design or d.name in args.design]
    if not designs:
        sys.exit("No matching HFSS design found.")
    report = {"source": pm.path, "output": out, "project": {"warnings": []}, "designs": {}}
    be = DryRunBackend(out) if args.dry_run else AedtBackend(args.version, args.non_graphical, out)
    try:
        for i, d in enumerate(designs):
            be.new_design(d.name, map_solution_type(d.solution_type))
            if i == 0:
                for k, v in pm.project_vars.items():
                    try:
                        be.set_variable(k, v["value"], v["desc"])
                    except Exception as e:
                        report["project"]["warnings"].append("project variable %s failed: %s" % (k, e))
                migrate_materials(be, pm, report["project"])
            rep = {"warnings": [], "sat_bodies": [], "boundaries": 0, "mesh_ops": 0, "setups": 0,
                   "sweeps": 0, "farfield": 0}
            report["designs"][d.name] = rep
            DesignMigrator(be, pm, d, mig_dir, args.geometry, rep).run()
        be.save()
    finally:
        be.close()
    rpath = out + ".migration_report.json"
    with open(rpath, "w") as fh:
        json.dump(report, fh, indent=2, default=str)
    print("\n================ SUMMARY ================")
    for dn, r in report["designs"].items():
        print("%-28s objects %s/%s | boundaries %d | mesh ops %d | setups %d (+%d sweeps) | "
              "far-field %d | SAT bodies %d | warnings %d"
              % (dn, r.get("objects_ok"), r.get("objects_total"), r["boundaries"], r["mesh_ops"], r["setups"],
                 r["sweeps"], r["farfield"], len(r["sat_bodies"]), len(r["warnings"])))
    print("project: materials %s, warnings %d" % (report["project"].get("materials"),
                                                    len(report["project"]["warnings"])))
    print("Report : %s" % rpath)
    print("Output : %s" % (out + ".dryrun.txt" if args.dry_run else out))


def main(argv=None):
    ap = argparse.ArgumentParser(description="Rebuild an HFSS 2021.2 .aedt project in AEDT 2026 from its text.")
    ap.add_argument("source", help="HFSS 2021.2 .aedt file (read only)")
    ap.add_argument("-o", "--output", help="new .aedt file to create (AEDT 2026)")
    ap.add_argument("--inspect", action="store_true", help="only print what the file contains / what is supported")
    ap.add_argument("--verbose", action="store_true")
    ap.add_argument("--dry-run", action="store_true", help="no AEDT: write all generated calls to <out>.dryrun.txt")
    ap.add_argument("--version", default="2026.1", help="AEDT version for PyAEDT (default 2026.1)")
    ap.add_argument("--non-graphical", action="store_true")
    ap.add_argument("--design", action="append", help="only migrate this design (repeatable)")
    ap.add_argument("--geometry", choices=["history", "sat"], default="history",
                    help="history = replay parametric history (default); sat = import <design>_all.sat")
    ap.add_argument("--migration-dir", help="folder written by export_from_2021.py "
                                            "(default: <source>_migration next to the source, if present)")
    ap.add_argument("--overwrite", action="store_true", help="allow overwriting an existing output file")
    args = ap.parse_args(argv)

    logging.basicConfig(level=logging.DEBUG if args.verbose else logging.INFO, format="%(levelname)s %(message)s")
    pm = ProjectModel(args.source)
    if args.inspect or not args.output:
        inspect(pm, args.verbose)
        if not args.output:
            return
    migrate(pm, args)


if __name__ == "__main__":
    main()
