/-
Positive bases of Euclidean space.
-/
import Canon.Lemmas.Manifold.SpinHalfPlane.Core

/-!
# Positive bases of Euclidean space

## Main results

* `Manifold.Orientation.euclidean_eq_iff_det_pos`: a basis has the standard orientation exactly when
  the determinant of its coordinates is positive.
-/

open Module
open scoped Manifold

namespace Manifold.Orientation

/-- **Positive bases.**  A basis `b` of `ℝⁿ` has the standard orientation exactly when the matrix of
its coordinates has a positive determinant. -/
theorem euclidean_eq_iff_det_pos {n : ℕ} (b : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    (b.reindex (finCongr (@finrank_euclideanSpace_fin ℝ _ n).symm)).orientation =
        (Orientation.euclidean n).toFun x ↔
      0 < (Matrix.of fun i j => b j i).det := by
  rw [orientation_eq_euclidean_iff]
  simp

end Manifold.Orientation
