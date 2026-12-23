/-
Maps of Euclidean space that preserve the standard orientation at a point have positive Jacobian.
-/
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis

/-!
# The standard orientation of Euclidean space and the Jacobian

## Main result

* `Manifold.Orientation.euclidean_preservesAt_iff_fderiv_det_pos`: a map of `ℝⁿ` preserves the
  standard orientation at a point exactly when its Jacobian is positive there.
-/

namespace Manifold.Orientation

/-- A map of `ℝⁿ` preserves the standard orientation at a point where its Jacobian is positive,
and conversely. -/
theorem euclidean_preservesAt_iff_fderiv_det_pos {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} :
    (euclidean n).PreservesAt (euclidean n) f x ↔ 0 < (fderiv ℝ f x).det := by
  rw [euclidean_preservesAt_iff_det_pos]
  exact iff_of_eq (congrArg _ (basisFun_det_apply_single
    (fderiv ℝ f x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))))

end Manifold.Orientation
