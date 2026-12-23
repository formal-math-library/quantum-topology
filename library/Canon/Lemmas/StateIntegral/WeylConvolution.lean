import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Twisted convolution in a Weyl pair

For two strongly continuous groups of isometries with `U(s) V(t) = exp (ist/2π) V(t) U(s)`, a
product of an integral of the group of the sum and an integral of `U` is an integral of `U` whose
coefficients are integrals of `V`.

## Main results

* `StateIntegral.integral_weylSum_integral`
-/

open MeasureTheory Filter Topology Complex
open scoped Real

noncomputable section

namespace StateIntegral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {U V : ℝ → (H →L[ℂ] H)}

/-- The group of the sum of the generators of a Weyl pair, as a product of the two groups. -/
def weylSum (U V : ℝ → (H →L[ℂ] H)) (c : ℝ) : H →L[ℂ] H :=
  exp (I * c ^ 2 / (4 * π)) • (V c).comp (U c)

omit [CompleteSpace H] in
/-- A family of isometries which is continuous at each vector is jointly continuous. -/
theorem continuous_uncurry_of_isometry (hn : ∀ t v, ‖U t v‖ = ‖v‖)
    (hc : ∀ v, Continuous fun t => U t v) : Continuous fun p : ℝ × H => U p.1 p.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨t₀, v₀⟩ => ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _)
    (g := fun p : ℝ × H => ‖p.2 - v₀‖ + ‖U p.1 v₀ - U t₀ v₀‖) (fun p => ?_) ?_
  · calc ‖U p.1 p.2 - U t₀ v₀‖ = ‖U p.1 (p.2 - v₀) + (U p.1 v₀ - U t₀ v₀)‖ := by
          rw [map_sub]; abel_nf
      _ ≤ ‖U p.1 (p.2 - v₀)‖ + ‖U p.1 v₀ - U t₀ v₀‖ := norm_add_le _ _
      _ = _ := by rw [hn]
  · have h : Continuous fun p : ℝ × H => ‖p.2 - v₀‖ + ‖U p.1 v₀ - U t₀ v₀‖ :=
      (continuous_snd.sub continuous_const).norm.add
        (((hc v₀).comp continuous_fst).sub continuous_const).norm
    simpa using h.tendsto (t₀, v₀)

omit [CompleteSpace H] in
/-- An integrable coefficient makes the integral of a family of isometries converge. -/
theorem integrable_smul_apply (hn : ∀ t v, ‖U t v‖ = ‖v‖) (hc : ∀ v, Continuous fun t => U t v)
    {F : ℝ → ℂ} (hF : Integrable F) (v : H) : Integrable fun t => F t • U t v := by
  refine (hF.norm.mul_const ‖v‖).mono' (hF.1.smul (hc v).aestronglyMeasurable)
    (Eventually.of_forall fun t => ?_)
  rw [norm_smul, hn]

/-- **Twisted convolution.** Composing an integral of the group of the sum with an integral of
`U` gives the integral of `U(s)` applied to integrals of `V`. -/
theorem integral_weylSum_integral (hUn : ∀ t v, ‖U t v‖ = ‖v‖)
    (hVn : ∀ t v, ‖V t v‖ = ‖v‖) (hUc : ∀ v, Continuous fun t => U t v)
    (hVc : ∀ v, Continuous fun t => V t v) (hUadd : ∀ s t v, U (s + t) v = U s (U t v))
    (hweyl : ∀ s t v, U s (V t v) = exp (I * s * t / (2 * π)) • V t (U s v))
    {F G : ℝ → ℂ} (hF : Integrable F) (hG : Integrable G) (v : H) :
    ∫ c, F c • weylSum U V c (∫ d, G d • U d v) =
      ∫ s, U s (∫ c, (F c * G (s - c) * exp (I * (c ^ 2 / (4 * π) - c * s / (2 * π)))) • V c v) := by
  have hUj := continuous_uncurry_of_isometry hUn hUc
  have hVj := continuous_uncurry_of_isometry hVn hVc
  set K : ℝ → ℝ → H := fun c s =>
    (F c * G (s - c) * exp (I * (c ^ 2 / (4 * π) - c * s / (2 * π)))) • U s (V c v) with hK
  have hint : Integrable (Function.uncurry K) (volume.prod volume) := by
    have hp : Integrable (fun p : ℝ × ℝ => F p.1 * G (p.2 - p.1)) (volume.prod volume) :=
      (measurePreserving_prod_sub volume volume).integrable_comp
        (hF.mul_prod hG).1 |>.2 (hF.mul_prod hG)
    have hcont : Continuous fun p : ℝ × ℝ => U p.2 (V p.1 v) :=
      hUj.comp (continuous_snd.prodMk ((hVc v).comp continuous_fst))
    refine (hp.norm.mul_const ‖v‖).mono'
      ((hp.1.mul (by fun_prop)).smul hcont.aestronglyMeasurable) (Eventually.of_forall fun p => ?_)
    simp only [Function.uncurry, hK]
    rw [norm_smul, norm_mul, hUn, hVn,
      show I * ((p.1 : ℂ) ^ 2 / (4 * π) - p.1 * p.2 / (2 * π)) =
        ((p.1 ^ 2 / (4 * π) - p.1 * p.2 / (2 * π) : ℝ) : ℂ) * I by push_cast; ring,
      norm_exp_ofReal_mul_I, mul_one]
  have hl : ∀ c : ℝ, F c • weylSum U V c (∫ d, G d • U d v) = ∫ s, K c s := fun c => by
    rw [← ContinuousLinearMap.integral_comp_comm _ (integrable_smul_apply hUn hUc hG v),
      ← integral_smul, ← integral_sub_right_eq_self (fun d => F c • weylSum U V c (G d • U d v)) c]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp only [hK, weylSum, map_smul, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.coe_comp, Function.comp_apply]
    rw [← hUadd, add_sub_cancel, hweyl s c v]
    simp only [smul_smul]
    congr 1
    rw [mul_assoc (F c * G (s - c)), ← exp_add,
      show I * ((c : ℂ) ^ 2 / (4 * π) - c * s / (2 * π)) + I * s * c / (2 * π) =
        I * c ^ 2 / (4 * π) by ring]
    ring
  simp only [hl]
  rw [integral_integral_swap hint]
  refine integral_congr_ae ?_
  filter_upwards [hint.prod_left_ae] with s hs
  have hV : Integrable fun c : ℝ =>
      (F c * G (s - c) * exp (I * (c ^ 2 / (4 * π) - c * s / (2 * π)))) • V c v := by
    have h := hs.norm
    refine h.mono' ?_ (Eventually.of_forall fun c => ?_)
    · refine AEStronglyMeasurable.smul ?_ (hVc v).aestronglyMeasurable
      exact (hF.1.mul (hG.comp_sub_left s).1).mul (by fun_prop)
    · simp only [Function.uncurry, hK, norm_smul, hUn, le_refl]
  rw [← ContinuousLinearMap.integral_comp_comm _ hV]
  simp only [hK, map_smul]

end StateIntegral
