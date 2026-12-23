/-
A function holomorphic near a family of circles and along the discs is holomorphic.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.CircleParameter
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Holomorphy from a family of circles

A continuous function of a disc and parameters, holomorphic along each disc and jointly near the
circles, is the Cauchy integral over the circles, so it is jointly holomorphic in the discs.

## Main results

* `StableMappingClass.Recon.differentiableOn_ball_prod_of_sphere`.
-/

open Set Metric Filter Topology StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

/-- **Holomorphy from the circles.** -/
theorem differentiableOn_ball_prod_of_sphere {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {f : ℂ × E → F} {R : ℝ} (hR : 0 < R) {U : Set E} (hU : IsOpen U) {O : Set (ℂ × E)}
    (hO : IsOpen O) (hsub : sphere 0 R ×ˢ U ⊆ O) (hd : DifferentiableOn ℂ f O)
    (hc : ContinuousOn f (closedBall 0 R ×ˢ U))
    (hz : ∀ b ∈ U, DifferentiableOn ℂ (fun z => f (z, b)) (ball 0 R)) :
    DifferentiableOn ℂ f (ball 0 R ×ˢ U) := by
  have := FiniteDimensional.complete ℂ F
  set Φ : (ℂ × E) × ℂ → F := fun q => (q.2 - q.1.1)⁻¹ • f (q.2, q.1.2)
  set W : Set ((ℂ × E) × ℂ) := {q | q.2 ≠ q.1.1 ∧ (q.2, q.1.2) ∈ O}
  have hW : IsOpen W := (isOpen_ne_fun (by fun_prop) (by fun_prop)).inter
    (hO.preimage (by fun_prop : Continuous fun q : (ℂ × E) × ℂ => (q.2, q.1.2)))
  have hΦ : DifferentiableOn ℂ Φ W := fun q hq => by
    refine DifferentiableAt.differentiableWithinAt (DifferentiableAt.smul ?_ ?_)
    · exact (differentiableAt_snd.sub differentiableAt_fst.fst).inv (sub_ne_zero.2 hq.1)
    · exact ((hd _ hq.2).differentiableAt (hO.mem_nhds hq.2)).comp q
        (differentiableAt_snd.prodMk differentiableAt_fst.snd)
  intro p hp
  have hcirc : ∀ w ∈ sphere (0 : ℂ) R, (p, w) ∈ W := fun w hw =>
    ⟨fun h => ((mem_ball_zero_iff.1 hp.1).ne) (by
      rw [← h]; exact mem_sphere_zero_iff_norm.1 hw), hsub ⟨hw, hp.2⟩⟩
  obtain ⟨L, hL, -⟩ := hasFDerivAt_circleIntegral_param hW hΦ hR.le hcirc
  refine (DifferentiableAt.congr_of_eventuallyEq
    (hL.differentiableAt.const_smul (2 * (Real.pi : ℂ) * Complex.I)⁻¹) ?_).differentiableWithinAt
  filter_upwards [(isOpen_ball.prod hU).mem_nhds hp] with q hq
  have hdc : DiffContOnCl ℂ (fun z => f (z, q.2)) (ball 0 R) := ⟨hz _ hq.2, by
    rw [closure_ball _ hR.ne']
    exact hc.comp (by fun_prop) fun z hz => ⟨hz, hq.2⟩⟩
  have h := hdc.circleIntegral_sub_inv_smul hq.1
  simp only [Pi.smul_apply, Φ, h, smul_smul]
  rw [inv_mul_cancel₀ (by simp [Real.pi_ne_zero]), one_smul]

end StableMappingClass.Recon
