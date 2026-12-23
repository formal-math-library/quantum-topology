import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Algebra.Module.Determinant

/-!
# Determinants of linear maps of the plane

The determinant of a continuous linear endomorphism of `ℝ × ℝ` in terms of the images of the
two coordinate vectors.
-/

namespace Canon

/-- The determinant of a linear map of the plane in coordinates. -/
lemma det_prod_eq (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) :
    L.det = (L (1, 0)).1 * (L (0, 1)).2 - (L (0, 1)).1 * (L (1, 0)).2 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ),
    Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]

end Canon
