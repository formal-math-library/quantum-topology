/-
Maps that exchange the constant orientations of a vector space.
-/
import Canon.Lemmas.Manifold.OrientationPreserves

/-!
# Maps with negative Jacobian determinant

## Main result

* `Manifold.Orientation.preservesAt_ofModel_neg_of_det_neg`: a map of a vector space with negative
  Jacobian determinant exchanges the constant orientations.
-/

open Module
open scoped Manifold ContDiff

namespace Manifold

/-- A map of a vector space with negative Jacobian determinant exchanges the constant
orientations. -/
theorem Orientation.preservesAt_ofModel_neg_of_det_neg {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (oV : _root_.Orientation ℝ V (Fin (finrank ℝ V))) {F : V → V} {z : V}
    (hdet : (fderiv ℝ F z).det < 0) :
    (Orientation.ofModel 𝓘(ℝ, V) oV).PreservesAt (-Orientation.ofModel 𝓘(ℝ, V) oV) F z := by
  let A : V ≃ₗ[ℝ] V := LinearMap.equivOfDetNeZero (fderiv ℝ F z : V →ₗ[ℝ] V) hdet.ne
  have hA : (A : V →ₗ[ℝ] V) = (fderiv ℝ F z : V →ₗ[ℝ] V) := LinearEquiv.coe_ofIsUnitDet _
  refine ⟨A, fun v => ?_, ?_⟩
  · rw [mfderiv_eq_fderiv]
    exact congrArg (fun L : V →ₗ[ℝ] V => L v) hA
  · have h1 : _root_.Orientation.map (Fin (finrank ℝ V)) A oV = -oV :=
      (_root_.Orientation.map_eq_neg_iff_det_neg oV A (by simp)).mpr (by rw [hA]; exact hdet)
    exact (Orientation.reindex_finCongr_self _ _).trans h1

end Manifold
