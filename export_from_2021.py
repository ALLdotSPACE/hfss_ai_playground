# -*- coding: utf-8 -*-
"""
export_from_2021.py  -  run INSIDE AEDT 2021.2 (IronPython)
    Tools > Run Script...  with the old project open and active.

Read-only for the project (nothing is modified or saved). Writes next to the
project a folder  <project>_migration/  containing, per design:

    <design>_faces.csv          face fingerprints: object, face id, area, centre,
                                vertex centroid  -> used to remap face-based
                                ports/boundaries/mesh ops onto the new geometry
    <design>_all.sat            whole geometry  -> for  --geometry sat  fallback
    <design>_bodies/<obj>.sat   each object alone -> used for objects whose history
                                cannot be replayed (imported, purged, UDM, ...)

Then run migrate_hfss_2021_to_2026.py in a normal Python with AEDT 2026.
"""
import ScriptEnv
ScriptEnv.Initialize("Ansoft.ElectronicsDesktop")
import os
import re

EXPORT_EACH_BODY = True   # set False for very large models if per-body SAT is too slow


def safe(n):
    return re.sub(r"[^A-Za-z0-9_.-]", "_", str(n))


def fl(v):
    try:
        return float(v)
    except Exception:
        return None


def q(s):
    return '"' + str(s).replace('"', '""') + '"'


def num(v):
    return "" if v is None else repr(v)


def msg(t):
    oDesktop.AddMessage("", "", 0, "[export_from_2021] " + t)


def export_sat(oEditor, names, path):
    oEditor.Export(["NAME:ExportParameters",
                    "AllowRegionDependentPartSelectionForPMLCreation:=", True,
                    "AllowRegionSelectionForPMLCreation:=", True,
                    "Selections:=", ",".join(names),
                    "File Name:=", path,
                    "Major Version:=", -1, "Minor Version:=", -1])


oProject = oDesktop.GetActiveProject()
out_dir = os.path.join(oProject.GetPath(), safe(oProject.GetName()) + "_migration")
if not os.path.isdir(out_dir):
    os.makedirs(out_dir)

for dname in oProject.GetTopDesignList():
    dname = str(dname).split(";")[-1]
    oDesign = oProject.SetActiveDesign(dname)
    try:
        oEditor = oDesign.SetActiveEditor("3D Modeler")
    except Exception:
        msg("skip design %s (no 3D modeler)" % dname)
        continue
    sd = safe(dname)
    names = [str(oEditor.GetObjectName(i)) for i in range(int(oEditor.GetNumObjects()))]
    try:
        units = oEditor.GetModelUnits()
    except Exception:
        units = "?"

    # ---- face fingerprints
    lines = ["# units=%s" % units, "object,face_id,area,cx,cy,cz,vx,vy,vz,nverts"]
    for n in names:
        try:
            fids = list(oEditor.GetFaceIDs(n))
        except Exception:
            fids = []
        for fid in fids:
            fid = int(fid)
            area = None
            try:
                area = fl(oEditor.GetFaceArea(fid))
            except Exception:
                pass
            c = [None, None, None]
            try:
                r = oEditor.GetFaceCenter(fid)
                if r and len(r) >= 3:
                    c = [fl(x) for x in list(r)[:3]]
            except Exception:
                pass
            pts = []
            try:
                for vid in oEditor.GetVertexIDsFromFace(fid):
                    p = oEditor.GetVertexPosition(int(vid))
                    pts.append([fl(x) for x in list(p)[:3]])
            except Exception:
                pass
            v = [None, None, None]
            if pts:
                v = [sum([p[i] for p in pts]) / float(len(pts)) for i in range(3)]
            lines.append(",".join([q(n), str(fid), num(area)] + [num(x) for x in c] +
                                  [num(x) for x in v] + [str(len(pts))]))
    f = open(os.path.join(out_dir, sd + "_faces.csv"), "w")
    f.write("\n".join(lines) + "\n")
    f.close()
    msg("%s: %d faces fingerprinted" % (dname, len(lines) - 2))

    # ---- SAT exports
    if names:
        try:
            export_sat(oEditor, names, os.path.join(out_dir, sd + "_all.sat"))
        except Exception as e:
            msg("%s: full SAT export failed: %s" % (dname, e))
    if EXPORT_EACH_BODY:
        bdir = os.path.join(out_dir, sd + "_bodies")
        if not os.path.isdir(bdir):
            os.makedirs(bdir)
        for n in names:
            try:
                export_sat(oEditor, [n], os.path.join(bdir, safe(n) + ".sat"))
            except Exception as e:
                msg("%s: SAT export of %s failed: %s" % (dname, n, e))
    msg("%s: done -> %s" % (dname, out_dir))

msg("All designs exported to " + out_dir)
