import Canon.NormalSurfaces.Knottedness.Proofs.ProgramBridge
import Canon.Other.Proofs.Lemmas.Complexity.LayoutProgram.FaceList

/-!
# The listed tetrahedra of the exterior of a diagram, in the typed layer

The tetrahedra of the exterior of the tube about the greedy runs of a diagram are computed from
the code of the diagram by programs, hence in the typed polynomial-time layer.

## Main results

* `Knottedness.polyTime_tubeTetrahedra`.
-/

namespace NormalSurfaces.Knottedness

open Complexity
open Canon.Complexity (Word IsPolyTimeFun runsIn runsBound isPolyTimeFun_runsIn
  isPolyTimeFun_runsBound coordBound_runsIn_le)

/-- The tetrahedra of the exterior of the runs read from a string, as lists of vertex numbers, in
polynomial time. -/
theorem polyTime_tubeTetrahedra :
    PolyTime fun x : List Bool => Canon.RunTube.tetrahedra (runsIn ⟨x⟩) := by
  have hb := coordBound_runsIn_le
  have hN : IsPolyTimeFun fun w : Word => Canon.RunTube.boxRadius (runsIn w) :=
    ((IsPolyTimeFun.const 2).mul (IsPolyTimeFun.runTubeCoordBound (R := runsIn) (M := runsBound)
      isPolyTimeFun_runsIn isPolyTimeFun_runsBound hb)).add (IsPolyTimeFun.const 4)
  exact polyTime_of_isPolyTimeFun_lists (f := fun w => Canon.RunTube.tetrahedra (runsIn w))
    (IsPolyTimeFun.runTubeTetrahedra (R := runsIn) isPolyTimeFun_runsIn hN)

end NormalSurfaces.Knottedness
