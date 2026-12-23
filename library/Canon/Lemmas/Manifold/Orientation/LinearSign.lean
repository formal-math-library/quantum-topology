/-
The local sign of a linear automorphism of positive determinant.
-/
import Canon.Manifold.Orientation.LocalSign
import Canon.Lemmas.Topology.OrientationPreserving

/-!
# The sign of a linear automorphism

A linear automorphism of `ℝⁿ` of positive determinant has the sign `1` at every point.

## Main results

* `Manifold.Orientation.hasLocalSign_of_det_pos`.
-/

noncomputable section

open scoped Manifold
open Module

namespace Manifold.Orientation

variable {n : ℕ}

/-- A linear automorphism of positive determinant preserves the standard orientation. -/
theorem hasLocalSign_of_det_pos (L : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) (h : 0 < LinearMap.det L.toLinearMap) :
    (Orientation.euclidean n).HasLocalSign L y 1 := by
  refine ⟨L, Or.inl ⟨rfl, (_root_.Orientation.map_eq_iff_det_pos _ L (Fintype.card_fin _)).2 h⟩,
    ?_⟩
  convert isOrientationPreservingAt_id y using 1
  funext z
  exact L.symm_apply_apply z

end Manifold.Orientation

end
