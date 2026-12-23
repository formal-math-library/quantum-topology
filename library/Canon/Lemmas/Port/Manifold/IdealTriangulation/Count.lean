import Canon.Lemmas.Port.Manifold.IdealTriangulation.Side
import Canon.Lemmas.Port.Manifold.StdTriangle
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Counting edges, faces and marked points

A triangulated simply connected surface has fewer edges than it has faces and marked points
together. Otherwise some integral function on the edges would sum to zero around each face without
being a difference of values at the end points; it would give a map to the circle which has no
lift to the real line.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter

namespace Port

/-- The barycentric coordinates of the standard triangle. -/
def stdTriangleCoord (k : Fin 3) (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ![1 - z 0 - z 1, z 0, z 1] k

lemma continuous_stdTriangleCoord (k : Fin 3) : Continuous (stdTriangleCoord k) := by
  fin_cases k <;> unfold stdTriangleCoord <;> simp <;> fun_prop

lemma stdTriangleCoord_sidePath (j k : Fin 3) (s : ℝ) :
    stdTriangleCoord j (sidePath k s) = if j = k then 1 - s else if j = k + 1 then s else 0 := by
  fin_cases j <;> fin_cases k <;>
    simp [stdTriangleCoord, sidePath, stdTriangleVertex, Fin.add_def, Fin.ext_iff]

end Port

end
