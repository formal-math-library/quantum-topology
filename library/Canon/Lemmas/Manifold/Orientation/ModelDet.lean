/-
Maps of a vector space that preserve a constant orientation at a point have positive Jacobian.
-/
import Canon.Lemmas.Manifold.OrientationPreserves

/-!
# Constant orientations and the Jacobian

## Main result

* `Manifold.Orientation.det_pos_of_preservesAt_ofModel`
-/

open Module
open scoped Manifold ContDiff

namespace Manifold.Orientation

/-- A map of a vector space that preserves a constant orientation at a point has positive Jacobian
determinant there. -/
theorem det_pos_of_preservesAt_ofModel {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {w : _root_.Orientation ℝ V (Fin (finrank ℝ V))} {F : V → V} {z : V}
    (h : (ofModel 𝓘(ℝ, V) w).PreservesAt (ofModel 𝓘(ℝ, V) w) F z) :
    0 < (fderiv ℝ F z).det := by
  obtain ⟨T, hT, hTo⟩ := h
  have hm : _root_.Orientation.map (Fin (finrank ℝ V)) T w = w :=
    (reindex_finCongr_self _ _).symm.trans hTo
  have hd := (_root_.Orientation.map_eq_iff_det_pos w T (Fintype.card_fin _)).1 hm
  rwa [show (fderiv ℝ F z).det = LinearMap.det ((show V ≃ₗ[ℝ] V from T) : V →ₗ[ℝ] V) from
    congrArg LinearMap.det (LinearMap.ext fun v => by
      rw [← mfderiv_eq_fderiv]
      exact (hT v).symm)]

end Manifold.Orientation
