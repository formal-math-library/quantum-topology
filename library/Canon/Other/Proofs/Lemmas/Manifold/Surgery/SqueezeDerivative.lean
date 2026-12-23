import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ShrinkTube

/-!
# The derivative of the squeeze at the origin

## Main results

* `Canon.hasFDerivAt_squeeze_zero`: at the origin squeezing into a disc scales by its radius.
-/

noncomputable section

open Filter

namespace Canon

/-- At the origin squeezing scales by the radius. -/
theorem hasFDerivAt_squeeze_zero {δ : ℝ} (hδ : 0 < δ) :
    HasFDerivAt (squeeze δ) (δ • ContinuousLinearMap.id ℝ ℂ) 0 := by
  have hc : DifferentiableAt ℝ (fun z : ℂ => δ * (√(1 + ‖z‖ ^ 2))⁻¹) 0 := by
    have h : ContDiff ℝ 1 fun z : ℂ => 1 + ‖z‖ ^ 2 := contDiff_const.add (contDiff_norm_sq ℝ)
    exact (((h.sqrt fun z => by positivity).inv fun z => by positivity).differentiable
      one_ne_zero 0).const_mul δ
  have h := hc.hasFDerivAt.smul (hasFDerivAt_id (0 : ℂ))
  refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z => squeeze_eq hδ z)
  ext; simp

end Canon

end
