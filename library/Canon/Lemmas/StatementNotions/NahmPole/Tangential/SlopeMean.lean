/-
Weighted square means of difference quotients along the boundary.
-/
import Canon.Lemmas.Analysis.NahmPole.WeightedEstimate
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral

/-!
# Difference quotients along the boundary in weighted square mean

A difference quotient along a vector with `t v = 0` is bounded in weighted square mean by the
derivative along the vector, as the weight and the measure are invariant under the translation.

## Main results

* `NahmPole.integral_weight_slope_sq_le`: the bound, with integrability.
-/

open MeasureTheory Filter Topology Set

noncomputable section

namespace NahmPole

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- The square of a mean over the unit interval is at most the mean of the square. -/
theorem sq_intervalIntegral_le {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 1)) :
    (∫ s in (0 : ℝ)..1, φ s) ^ 2 ≤ ∫ s in (0 : ℝ)..1, φ s ^ 2 := by
  set c := ∫ s in (0 : ℝ)..1, φ s
  have hφ' : ContinuousOn φ (uIcc 0 1) := by rwa [uIcc_of_le zero_le_one]
  have h : 0 ≤ ∫ s in (0 : ℝ)..1, (φ s ^ 2 + (c ^ 2 - 2 * c * φ s)) :=
    intervalIntegral.integral_nonneg zero_le_one fun s _ => by nlinarith [sq_nonneg (φ s - c)]
  have i1 : IntervalIntegrable φ volume 0 1 := hφ'.intervalIntegrable
  have i2 : IntervalIntegrable (fun s => φ s ^ 2) volume 0 1 := (hφ'.pow 2).intervalIntegrable
  rw [intervalIntegral.integral_add i2 (intervalIntegrable_const.sub (i1.const_mul _)),
    intervalIntegral.integral_sub intervalIntegrable_const (i1.const_mul _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul] at h
  simp only [smul_eq_mul, sub_zero, one_mul] at h
  nlinarith

/-- **Difference quotients in weighted square mean.**  Where the segments from `K` along `h • w`
stay in `K'`, the difference quotient of `u` is weighted square integrable on `K`, with norm at
most that of the derivative along `w` on `K'`. -/
theorem integral_weight_slope_sq_le (t : E →L[ℝ] ℝ) {w : E} (htw : t w = 0) {u : E → F}
    {K K' : Set E} (hK : MeasurableSet K) (hK' : MeasurableSet K') {h : ℝ} (hh : h ≠ 0)
    (hseg : ∀ x ∈ K, ∀ s ∈ Icc (0 : ℝ) 1, x + (s * h) • w ∈ K')
    (hu : ∀ x ∈ K', 0 < t x → ContDiffAt ℝ 1 u x) (p : ℝ)
    (hi : IntegrableOn (fun x => t x ^ p * ‖fderiv ℝ u x w‖ ^ 2) (K' ∩ {x | 0 < t x}) μ) :
    IntegrableOn (fun x => t x ^ p * ‖h⁻¹ • (u (x + h • w) - u x)‖ ^ 2)
        (K ∩ {x | 0 < t x}) μ ∧
      ∫ x in K ∩ {x | 0 < t x}, t x ^ p * ‖h⁻¹ • (u (x + h • w) - u x)‖ ^ 2 ∂μ ≤
        ∫ x in K' ∩ {x | 0 < t x}, t x ^ p * ‖fderiv ℝ u x w‖ ^ 2 ∂μ := by
  set S := {x : E | 0 < t x}
  have hS : MeasurableSet S := (isOpen_lt continuous_const t.continuous).measurableSet
  set g : E → ℝ := fun x => t x ^ p * ‖fderiv ℝ u x w‖ ^ 2 with hg
  have hcg : ∀ x ∈ K' ∩ S, ContinuousAt g x := fun x hx =>
    (hasFDerivAt_weight t p hx.2).continuousAt.mul
      ((((hu x hx.1 hx.2).fderiv_right (m := 0) le_rfl).continuousAt.clm_apply
        continuousAt_const).norm.pow 2)
  have hgm : Measurable ((K' ∩ S).indicator g) := by
    classical
    rw [← piecewise_eq_indicator]
    exact (continuousOn_of_forall_continuousAt hcg).measurable_piecewise
      (g := fun _ => (0 : ℝ)) continuousOn_const (hK'.inter hS)
  have hgi : Integrable ((K' ∩ S).indicator g) μ := hi.integrable_indicator (hK'.inter hS)
  have hg0 : ∀ x, 0 ≤ (K' ∩ S).indicator g x := fun x => indicator_nonneg (fun y hy =>
    mul_nonneg (Real.rpow_pos_of_pos hy.2 _).le (sq_nonneg _)) x
  set H : E × ℝ → ℝ := fun q => (K' ∩ S).indicator g (q.1 + (q.2 * h) • w)
  have hHm : StronglyMeasurable H := (hgm.comp (measurable_fst.add
    ((measurable_snd.mul_const h).smul_const w))).stronglyMeasurable
  have hmeas : MeasurableSet (K ∩ S) := hK.inter hS
  have hle : ∀ s : ℝ, ∫ x in K ∩ S, H (x, s) ∂μ ≤ ∫ x in K' ∩ S, g x ∂μ := fun s => by
    refine (setIntegral_le_integral (f := fun x => H (x, s)) (hgi.comp_add_right ((s * h) • w))
      (ae_of_all _ fun x => hg0 _)).trans_eq ?_
    simp only [H]
    rw [integral_add_right_eq_self (fun x => (K' ∩ S).indicator g x),
      integral_indicator (hK'.inter hS)]
  have hnorm : ∀ s x, ‖H (x, s)‖ = H (x, s) := fun s x => abs_of_nonneg (hg0 _)
  have hHi : Integrable H ((μ.restrict (K ∩ S)).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    refine (integrable_prod_iff' hHm.aestronglyMeasurable).2 ⟨ae_of_all _ fun s =>
      ((hgi.comp_add_right ((s * h) • w)).integrableOn : IntegrableOn (fun x => H (x, s)) _ μ),
      ?_⟩
    refine Integrable.mono' (integrable_const (∫ x in K' ∩ S, g x ∂μ))
      hHm.norm.integral_prod_left'.aestronglyMeasurable (ae_of_all _ fun s => ?_)
    simp only [hnorm, Real.norm_eq_abs]
    rw [abs_of_nonneg (setIntegral_nonneg hmeas fun x _ => hg0 _)]
    exact hle s
  have hpt : ∀ x ∈ K ∩ S, t x ^ p * ‖h⁻¹ • (u (x + h • w) - u x)‖ ^ 2 ≤
      ∫ s in Ioc (0 : ℝ) 1, H (x, s) := by
    intro x hx
    set γ : ℝ → E := fun s => x + (s * h) • w
    have htγ : ∀ s, t (γ s) = t x := fun s => by simp [γ, htw]
    have hmem : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ K' ∧ 0 < t (γ s) := fun s hs =>
      ⟨hseg x hx.1 s hs, (htγ s).symm ▸ hx.2⟩
    have hγd : ∀ s, HasDerivAt γ (h • w) s := fun s => by
      simpa [γ] using ((((hasDerivAt_id s).mul_const h).smul_const w).const_add x)
    have hdc : ContinuousOn (fun s => fderiv ℝ u (γ s) w) (Icc 0 1) :=
      continuousOn_of_forall_continuousAt fun s hs =>
        (((hu _ (hmem s hs).1 (hmem s hs).2).fderiv_right (m := 0) le_rfl).continuousAt.comp
          (hγd s).continuousAt).clm_apply continuousAt_const
    have hftc : ∫ s in (0 : ℝ)..1, h • fderiv ℝ u (γ s) w = u (x + h • w) - u x := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := u ∘ γ) (fun s hs => ?_)
        ((hdc.fun_const_smul h).intervalIntegrable_of_Icc zero_le_one)]
      · simp [γ]
      · rw [uIcc_of_le zero_le_one] at hs
        simpa using (((hu _ (hmem s hs).1 (hmem s hs).2).differentiableAt
          one_ne_zero).hasFDerivAt.comp_hasDerivAt s (hγd s))
    rw [← hftc, intervalIntegral.integral_smul, inv_smul_smul₀ hh]
    calc t x ^ p * ‖∫ s in (0 : ℝ)..1, fderiv ℝ u (γ s) w‖ ^ 2
        ≤ t x ^ p * ∫ s in (0 : ℝ)..1, ‖fderiv ℝ u (γ s) w‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _)
            (intervalIntegral.norm_integral_le_integral_norm zero_le_one) 2).trans
              (sq_intervalIntegral_le hdc.norm)) (Real.rpow_pos_of_pos hx.2 _).le
      _ = ∫ s in Ioc (0 : ℝ) 1, H (x, s) := by
          rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one]
          refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
          have hm := hmem s (Ioc_subset_Icc_self hs)
          simp only [H]
          rw [indicator_of_mem (show γ s ∈ K' ∩ S from hm), hg]
          simp only [htγ s]
  have hmeasq : AEStronglyMeasurable
      (fun x => t x ^ p * ‖h⁻¹ • (u (x + h • w) - u x)‖ ^ 2) (μ.restrict (K ∩ S)) := by
    refine (continuousOn_of_forall_continuousAt fun x hx => ?_).aestronglyMeasurable hmeas
    have h0 := hseg x hx.1 0 (left_mem_Icc.2 zero_le_one)
    have h1 := hseg x hx.1 1 (right_mem_Icc.2 zero_le_one)
    simp only [zero_mul, zero_smul, add_zero] at h0
    rw [one_mul] at h1
    exact (hasFDerivAt_weight t p hx.2).continuousAt.mul (((((hu _ h1
      (by simpa [S, htw] using hx.2)).continuousAt.comp (f := fun y => y + h • w)
        (continuousAt_id.add continuousAt_const)).sub
      (hu x h0 hx.2).continuousAt).const_smul h⁻¹).norm.pow 2)
  have hI : Integrable (fun x => ∫ s in Ioc (0 : ℝ) 1, H (x, s)) (μ.restrict (K ∩ S)) :=
    hHi.integral_prod_left
  refine ⟨Integrable.mono' hI hmeasq ((ae_restrict_mem hmeas).mono fun x hx => ?_),
    (setIntegral_mono_on (Integrable.mono' hI hmeasq ((ae_restrict_mem hmeas).mono fun x hx => ?_))
      hI hmeas hpt).trans ?_⟩
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_pos_of_pos hx.2 _).le (sq_nonneg _))]
    exact hpt x hx
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_pos_of_pos hx.2 _).le (sq_nonneg _))]
    exact hpt x hx
  rw [integral_integral_swap (f := fun x s => H (x, s)) hHi]
  refine (setIntegral_mono_on hHi.integral_prod_right (integrableOn_const (by simp))
    measurableSet_Ioc fun s _ => hle s).trans_eq ?_
  simp

end NahmPole
