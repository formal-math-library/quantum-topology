/-
The similarity principle for scalar Cauchy–Riemann inequalities.
-/
import Canon.Lemmas.RiemannSurface.Similarity.CauchyTransform
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# The similarity principle

A twice continuously differentiable function `w` on a disc with `|dbar w| ≤ C |w|` is, on the
disc of half the radius, a continuous non-vanishing factor times a holomorphic function.  The
factor is the exponential of the Cauchy transform of `dbar w / w`; it is reached through the
smooth functions `dbar w conj w / (|w|² + ε)`, whose transforms converge uniformly, and Morera's
theorem gives holomorphy of the limit.  So zeros are isolated and have a finite positive order.

## Main results

* `CauchyTransform.exists_holomorphic_factor`: the similarity principle.
* `CauchyTransform.eventually_eq_zero_or_exists_pow`: the order at a point.
-/

open MeasureTheory Set Filter Complex Metric
open scoped Real Topology ContDiff ComplexConjugate

noncomputable section

namespace CauchyTransform

variable {w : ℂ → ℂ} {z₀ : ℂ} {R C : ℝ}

/-- The truncated quotient `dbar w / w`, made smooth by `ε`. -/
def quotient (w : ℂ → ℂ) (χ : ℂ → ℝ) (ε : ℝ) (z : ℂ) : ℂ :=
  (χ z : ℂ) * (dbar w z * conj (w z) / ((normSq (w z) + ε : ℝ) : ℂ))

/-- The quotient is bounded by the constant of the inequality. -/
theorem norm_quotient_le {χ : ℂ → ℝ} {ε : ℝ} (hε : 0 ≤ ε) (hC : 0 ≤ C) {z : ℂ}
    (hχ : 0 ≤ χ z ∧ χ z ≤ 1) (hle : χ z ≠ 0 → ‖dbar w z‖ ≤ C * ‖w z‖) :
    ‖quotient w χ ε z‖ ≤ C := by
  rcases eq_or_ne (χ z) 0 with h | h
  · simp [quotient, h, hC]
  have hd := hle h
  rw [quotient, norm_mul, norm_div, norm_mul, Complex.norm_conj, norm_real, norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hχ.1,
    abs_of_nonneg (add_nonneg (normSq_nonneg _) hε), normSq_eq_norm_sq]
  refine (mul_le_of_le_one_left (div_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (add_nonneg (sq_nonneg _) hε)) hχ.2).trans ?_
  rcases eq_or_lt_of_le (add_nonneg (sq_nonneg ‖w z‖) hε) with h0 | h0
  · rw [← h0, div_zero]; exact hC
  rw [div_le_iff₀ h0]
  calc ‖dbar w z‖ * ‖w z‖ ≤ C * ‖w z‖ * ‖w z‖ :=
        mul_le_mul_of_nonneg_right hd (norm_nonneg _)
    _ ≤ C * (‖w z‖ ^ 2 + ε) := by nlinarith

/-- The quotient with `ε > 0` is continuously differentiable. -/
theorem contDiff_quotient (hw : ContDiffOn ℝ 2 w (ball z₀ R)) {χ : ℂ → ℝ}
    (hχ : ContDiff ℝ 1 χ) (hsupp : tsupport χ ⊆ ball z₀ R) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ 1 (quotient w χ ε) := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  by_cases hz : z ∈ ball z₀ R
  · have hw2 : ContDiffAt ℝ 2 w z := hw.contDiffAt (isOpen_ball.mem_nhds hz)
    have hd : ContDiffAt ℝ 1 (dbar w) z := by
      have h := hw2.fderiv_right (m := 1) le_rfl
      exact (h.clm_apply contDiffAt_const).add
        (contDiffAt_const.mul (h.clm_apply contDiffAt_const))
    have hw1 : ContDiffAt ℝ 1 w z := hw2.of_le one_le_two
    have hn : ContDiffAt ℝ 1 (fun x => ((normSq (w x) + ε : ℝ) : ℂ)) z := by
      rw [show (fun x => ((normSq (w x) + ε : ℝ) : ℂ)) = fun x => ((‖w x‖ ^ 2 + ε : ℝ) : ℂ) from
        funext fun x => by rw [normSq_eq_norm_sq]]
      exact ofRealCLM.contDiff.contDiffAt.comp z ((hw1.norm_sq ℝ).add contDiffAt_const)
    have hne : ((normSq (w z) + ε : ℝ) : ℂ) ≠ 0 :=
      ofReal_ne_zero.2 (add_pos_of_nonneg_of_pos (normSq_nonneg _) hε).ne'
    unfold quotient
    simp only [div_eq_mul_inv]
    exact (ofRealCLM.contDiff.contDiffAt.comp z hχ.contDiffAt).mul
      ((hd.mul (conjCLE.contDiff.contDiffAt.comp z hw1)).mul (hn.inv hne))
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h => hz (hsupp h)] with x hx
    simp [quotient, hx]

/-- The transform of a bounded function near the point and of an integrable one away from it. -/
theorem norm_transform_le {a : ℂ → ℂ} {M δ : ℝ} (hδ : 0 < δ) (ha : ∀ z, ‖a z‖ ≤ M)
    (hint : Integrable a) (z : ℂ) :
    ‖transform a z‖ ≤ M * (∫ ζ in ball 0 δ, ‖kernel ζ‖) +
      ((2 * π)⁻¹ * δ⁻¹) * ∫ ζ, ‖a ζ‖ := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (ha z)
  have hI : Integrable fun ζ => ‖a (z - ζ)‖ := (hint.comp_sub_left z).norm
  have hK : Integrable ((ball (0 : ℂ) δ).indicator fun ζ => ‖kernel ζ‖) :=
    (integrable_indicator_iff measurableSet_ball).2 ((locallyIntegrable_kernel.integrableOn_isCompact
      (isCompact_closedBall 0 δ)).mono_set ball_subset_closedBall).norm
  refine (norm_integral_le_integral_norm _).trans ?_
  calc ∫ ζ, ‖kernel ζ * a (z - ζ)‖
      ≤ ∫ ζ, (M * (ball (0 : ℂ) δ).indicator (fun ζ => ‖kernel ζ‖) ζ +
          ((2 * π)⁻¹ * δ⁻¹) * ‖a (z - ζ)‖) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun ζ => norm_nonneg _)
          ((hK.const_mul M).add (hI.const_mul _)) (Eventually.of_forall fun ζ => ?_)
        simp only [norm_mul]
        by_cases hζ : ζ ∈ ball (0 : ℂ) δ
        · rw [indicator_of_mem hζ]
          nlinarith [mul_le_mul_of_nonneg_left (ha (z - ζ)) (norm_nonneg (kernel ζ)),
            mul_nonneg (mul_nonneg (inv_nonneg.2 (mul_pos two_pos Real.pi_pos).le)
              (inv_nonneg.2 hδ.le)) (norm_nonneg (a (z - ζ)))]
        · rw [indicator_of_notMem hζ, mul_zero, zero_add, norm_kernel]
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
            (norm_nonneg _)
          exact inv_anti₀ hδ (by simpa using hζ)
    _ = _ := by
        rw [integral_add (hK.const_mul M) (hI.const_mul _), integral_const_mul, integral_const_mul,
          integral_indicator measurableSet_ball, integral_sub_left_eq_self (fun ζ => ‖a ζ‖)]

/-- The integral of the kernel over small discs is small. -/
theorem exists_setIntegral_kernel_lt {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∫ ζ in ball (0 : ℂ) δ, ‖kernel ζ‖ < η := by
  set s : ℕ → Set ℂ := fun n => ball 0 (1 / ((n : ℝ) + 1))
  have hs : Antitone s := fun n m h => ball_subset_ball (by gcongr)
  have hlim := hs.tendsto_setIntegral (μ := volume) (f := fun ζ => ‖kernel ζ‖)
    (fun _ => measurableSet_ball)
    ((locallyIntegrable_kernel.integrableOn_isCompact (isCompact_closedBall 0 1)).mono_set
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by simp)))).norm
  have h0 : (⋂ n, s n) ⊆ {0} := fun x hx => by
    by_contra hne
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (norm_pos_iff.2 hne)
    exact hn.not_gt (by simpa [s] using mem_iInter.1 hx n)
  rw [setIntegral_measure_zero _ (measure_mono_null h0 (measure_singleton 0))] at hlim
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hη)).exists
  exact ⟨_, by positivity, hn⟩

/-- **The similarity principle.**  A function of class `C²` with `|dbar w| ≤ C |w|` on a disc is
the exponential of a continuous function times a holomorphic one on the half disc. -/
theorem exists_holomorphic_factor (hR : 0 < R) (hw : ContDiffOn ℝ 2 w (ball z₀ R))
    (hle : ∀ z ∈ ball z₀ R, ‖dbar w z‖ ≤ C * ‖w z‖) :
    ∃ Φ h : ℂ → ℂ, Continuous Φ ∧ DifferentiableOn ℂ h (ball z₀ (R / 2)) ∧
      ∀ z ∈ ball z₀ (R / 2), w z = exp (Φ z) * h z := by
  wlog hC : 0 ≤ C generalizing C
  · exact this (C := |C|) (fun z hz => (hle z hz).trans
      (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _))) (abs_nonneg C)
  let χ : ContDiffBump z₀ := ⟨R / 2, 3 * R / 4, by positivity, by linarith⟩
  have hts : tsupport (χ : ℂ → ℝ) ⊆ ball z₀ R := by
    rw [χ.tsupport_eq]; exact closedBall_subset_ball (show 3 * R / 4 < R by linarith)
  set e : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with he
  have he0 : ∀ n, 0 < e n := fun n => by positivity
  set α : ℕ → ℂ → ℂ := fun n => quotient w χ (e n) with hα
  set α₀ : ℂ → ℂ := quotient w χ 0 with hα₀
  have hαd : ∀ n, ContDiff ℝ 1 (α n) := fun n =>
    contDiff_quotient hw χ.contDiff hts (he0 n)
  have hχle : ∀ z, (χ : ℂ → ℝ) z ≠ 0 → ‖dbar w z‖ ≤ C * ‖w z‖ := fun z hz =>
    hle z (hts (subset_tsupport _ hz))
  have hαb : ∀ ε, 0 ≤ ε → ∀ z, ‖quotient w χ ε z‖ ≤ C := fun ε hε z =>
    norm_quotient_le hε hC ⟨χ.nonneg, χ.le_one⟩ (hχle z)
  have hαs : ∀ ε, HasCompactSupport (quotient w χ ε) := fun ε =>
    χ.hasCompactSupport.mono' fun z hz => subset_tsupport _ (fun h0 => hz (by simp [quotient, h0]))
  have hlim : ∀ z, Tendsto (fun n => α n z) atTop (𝓝 (α₀ z)) := by
    intro z
    rcases eq_or_ne (w z) 0 with h | h
    · simp [hα, hα₀, quotient, h]
    · have hne : ((normSq (w z) + 0 : ℝ) : ℂ) ≠ 0 := by simpa using h
      have hε : Tendsto (fun n => ((normSq (w z) + e n : ℝ) : ℂ)) atTop
          (𝓝 ((normSq (w z) + 0 : ℝ) : ℂ)) :=
        (continuous_ofReal.tendsto _).comp
          ((tendsto_one_div_add_atTop_nhds_zero_nat).const_add _)
      exact ((tendsto_const_nhds.div hε hne)).const_mul _
  have hαm : ∀ n, AEStronglyMeasurable (α n) := fun n => (hαd n).continuous.aestronglyMeasurable
  have hα₀m : AEStronglyMeasurable α₀ :=
    aestronglyMeasurable_of_tendsto_ae atTop hαm (Eventually.of_forall hlim)
  set S := tsupport (χ : ℂ → ℝ) with hS
  have hSc : IsCompact S := χ.hasCompactSupport
  have hoff : ∀ ε z, z ∉ S → quotient w χ ε z = 0 := fun ε z hz => by
    simp [quotient, image_eq_zero_of_notMem_tsupport hz]
  have hintα : ∀ ε, AEStronglyMeasurable (quotient w χ ε) → 0 ≤ ε →
      Integrable (quotient w χ ε) := fun ε hm hε => by
    refine (integrableOn_iff_integrable_of_support_subset
      (fun z hz => by_contra fun hzS => hz (hoff ε z hzS))).1 ?_
    exact Measure.integrableOn_of_bounded hSc.measure_lt_top.ne hm
      (Eventually.of_forall (hαb ε hε))
  have hiα : ∀ n, Integrable (α n) := fun n => hintα _ (hαm n) (he0 n).le
  have hiα₀ : Integrable α₀ := hintα 0 hα₀m le_rfl
  -- the differences tend to zero in `L¹`
  have hL1 : Tendsto (fun n => ∫ z, ‖α n z - α₀ z‖) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (F := fun n z => ‖α n z - α₀ z‖)
      (f := fun _ => (0 : ℝ)) (S.indicator fun _ => 2 * C)
      (fun n => ((hαm n).sub hα₀m).norm)
      ((integrableOn_const hSc.measure_lt_top.ne).integrable_indicator
        (isClosed_tsupport _).measurableSet)
      (fun n => Eventually.of_forall fun z => ?_)
      (Eventually.of_forall fun z => tendsto_iff_norm_sub_tendsto_zero.1 (hlim z))
    · simpa using h
    rw [norm_norm]
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz]
      linarith [norm_sub_le (α n z) (α₀ z), hαb _ (he0 n).le z, hαb 0 le_rfl z]
    · simp [hα, hα₀, hoff _ z hz, indicator_of_notMem hz]
  have hmul : ∀ a : ℂ → ℂ, Integrable a → ∀ M, (∀ z, ‖a z‖ ≤ M) → ∀ z,
      Integrable fun ζ => kernel ζ * a (z - ζ) := by
    intro a hai M hM z
    have hI : Integrable fun ζ => a (z - ζ) := hai.comp_sub_left z
    have hk : AEStronglyMeasurable kernel := locallyIntegrable_kernel.aestronglyMeasurable
    have hnear : IntegrableOn (fun ζ => kernel ζ * a (z - ζ)) (closedBall 0 1) :=
      (locallyIntegrable_kernel.integrableOn_isCompact (isCompact_closedBall 0 1)).mul_bdd
        (c := M) hI.aestronglyMeasurable.restrict (Eventually.of_forall fun ζ => hM _)
    have hfar : IntegrableOn (fun ζ => kernel ζ * a (z - ζ)) (closedBall 0 1)ᶜ := by
      refine Integrable.bdd_mul (c := (2 * π)⁻¹) hI.integrableOn hk.restrict ?_
      refine (ae_restrict_iff' measurableSet_closedBall.compl).2
        (Eventually.of_forall fun ζ hζ => ?_)
      rw [norm_kernel]
      refine mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ ?_)
      simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hζ
      exact hζ.le
    simpa using hnear.union hfar
  set Φ : ℕ → ℂ → ℂ := fun n => transform (α n) with hΦ
  set Φ₀ : ℂ → ℂ := transform α₀ with hΦ₀
  have hsub : ∀ n z, Φ n z - Φ₀ z = transform (fun ζ => α n ζ - α₀ ζ) z := fun n z => by
    simp only [hΦ, hΦ₀, transform]
    rw [← integral_sub (hmul _ (hiα n) C (hαb _ (he0 n).le) z)
      (hmul _ hiα₀ C (hαb 0 le_rfl) z)]
    simp only [mul_sub]
  have hunif : TendstoUniformly Φ Φ₀ atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro η hη
    obtain ⟨δ, hδ, hδη⟩ := exists_setIntegral_kernel_lt
      (show 0 < η / (2 * (2 * C + 1)) by positivity)
    have hev : ∀ᶠ n in atTop, ((2 * π)⁻¹ * δ⁻¹) * ∫ z, ‖α n z - α₀ z‖ < η / 2 := by
      have := hL1.const_mul ((2 * π)⁻¹ * δ⁻¹)
      rw [mul_zero] at this
      exact this.eventually (gt_mem_nhds (half_pos hη))
    filter_upwards [hev] with n hn z
    rw [dist_comm, dist_eq_norm, hsub]
    have hb := norm_transform_le hδ (M := 2 * C + 1) (a := fun ζ => α n ζ - α₀ ζ)
      (fun ζ => by linarith [norm_sub_le (α n ζ) (α₀ ζ), hαb _ (he0 n).le ζ, hαb 0 le_rfl ζ])
      ((hiα n).sub hiα₀) z
    have h2 : (2 * C + 1) * (η / (2 * (2 * C + 1))) = η / 2 := by
      field_simp
    have := mul_lt_mul_of_pos_left hδη (show 0 < 2 * C + 1 by positivity)
    linarith
  have hTd : ∀ n z, DifferentiableAt ℝ (Φ n) z := fun n z =>
    (hasFDerivAt_transform (hαd n) (hαs _) z).1.differentiableAt
  have hΦ₀c : Continuous Φ₀ := hunif.continuous
    (Frequently.of_forall fun n => (Differentiable.continuous (hTd n)))
  refine ⟨Φ₀, fun z => exp (-Φ₀ z) * w z, hΦ₀c, ?_, fun z _ => by
    rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]⟩
  have hwc : ContinuousOn w (ball z₀ (R / 2)) :=
    hw.continuousOn.mono (ball_subset_ball (by linarith))
  refine (isConservativeOn_and_continuousOn_iff_isDifferentiableOn isOpen_ball).1
    ⟨fun a b hab => ?_, (continuous_exp.comp hΦ₀c.neg).continuousOn.mul hwc⟩
  rw [← add_eq_zero_iff_eq_neg, wedgeIntegral_add_wedgeIntegral_eq]
  set hn : ℕ → ℂ → ℂ := fun n z => exp (-Φ n z) * w z with hhn
  -- the boundary integrals converge
  have hseg : ∀ (γ : ℝ → ℂ) (p q : ℝ), Continuous γ → (∀ t ∈ uIcc p q, γ t ∈ ball z₀ (R / 2)) →
      Tendsto (fun n => ∫ t in p..q, hn n (γ t)) atTop
        (𝓝 (∫ t in p..q, exp (-Φ₀ (γ t)) * w (γ t))) := by
    intro γ p q hγ hγm
    have hwγ : ContinuousOn (fun t => w (γ t)) (uIcc p q) := hwc.comp hγ.continuousOn hγm
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun t => Real.exp (‖Φ₀ (γ t)‖ + 1) * ‖w (γ t)‖) (Eventually.of_forall fun n => ?_) ?_ ?_ ?_
    · have hc : ContinuousOn (fun t => hn n (γ t)) (uIcc p q) :=
        ((continuous_exp.comp (Differentiable.continuous (hTd n)).neg).comp
          hγ).continuousOn.mul hwγ
      exact (hc.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
    · filter_upwards [Metric.tendstoUniformly_iff.1 hunif 1 one_pos] with n hn1
      refine Eventually.of_forall fun t _ => ?_
      rw [hhn]
      simp only [norm_mul, Complex.norm_exp]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
      have h1 := hn1 (γ t)
      rw [dist_eq_norm] at h1
      have h2 := (re_le_norm (-Φ n (γ t)))
      rw [norm_neg] at h2
      linarith [norm_le_norm_add_norm_sub' (Φ n (γ t)) (Φ₀ (γ t)), norm_sub_rev (Φ₀ (γ t)) (Φ n (γ t))]
    · exact (((Real.continuous_exp.comp ((hΦ₀c.comp hγ).norm.add continuous_const)).continuousOn).mul
        hwγ.norm).intervalIntegrable
    · exact Eventually.of_forall fun t _ => ((continuous_exp.tendsto _).comp
        ((hunif.tendsto_at (γ t)).neg)).mul_const _
  have hedge : ∀ c ∈ uIcc a.re b.re, ∀ d ∈ uIcc a.im b.im,
      ((c : ℂ) + d * I) ∈ ball z₀ (R / 2) := fun c hc d hd =>
    hab ⟨by simpa using hc, by simpa using hd⟩
  have hbd := (((hseg _ a.re b.re (by fun_prop : Continuous fun x : ℝ => (x : ℂ) + a.im * I)
      fun t ht => hedge t ht _ left_mem_uIcc).sub
    (hseg _ a.re b.re (by fun_prop : Continuous fun x : ℝ => (x : ℂ) + b.im * I)
      fun t ht => hedge t ht _ right_mem_uIcc)).add
    ((hseg _ a.im b.im (by fun_prop : Continuous fun y : ℝ => (b.re : ℂ) + y * I)
      fun t ht => hedge _ right_mem_uIcc t ht).const_smul I)).sub
    ((hseg _ a.im b.im (by fun_prop : Continuous fun y : ℝ => (a.re : ℂ) + y * I)
      fun t ht => hedge _ left_mem_uIcc t ht).const_smul I)
  refine tendsto_nhds_unique hbd ?_
  set K := uIcc a.re b.re ×ℂ uIcc a.im b.im with hK
  have hKb : K ⊆ ball z₀ (R / 2) := hab
  have hKc : IsCompact K := isCompact_uIcc.reProdIm isCompact_uIcc
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn hΦ₀c.continuousOn
  have hdb : ∀ n, ∀ z ∈ ball z₀ (R / 2),
      dbar (hn n) z = exp (-Φ n z) * (dbar w z - α n z * w z) := by
    intro n z hz
    have hwd : DifferentiableAt ℝ w z :=
      (hw.contDiffAt (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hz))).differentiableAt
        two_ne_zero
    have h : HasFDerivAt (fun x => exp (-Φ n x) * w x) _ z :=
      (((hTd n z).hasFDerivAt.neg).cexp).mul hwd.hasFDerivAt
    have hT := dbar_transform (hαd n) (hαs _) z
    simp only [dbar] at hT ⊢
    rw [show hn n = (fun x => exp (-Φ n x) * w x) from rfl, h.fderiv, ← hT]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      FunLike.coe_neg, Pi.neg_apply, hΦ]
    ring
  have hdbd : ∀ᶠ n in atTop, ∀ z ∈ K,
      ‖I • fderiv ℝ (hn n) z 1 - fderiv ℝ (hn n) z I‖ ≤
        Real.exp (M + 1) * C * Real.sqrt (e n) := by
    filter_upwards [Metric.tendstoUniformly_iff.1 hunif 1 one_pos] with n hn1 z hz
    have hzb := hKb hz
    rw [show I • fderiv ℝ (hn n) z 1 - fderiv ℝ (hn n) z I = I * dbar (hn n) z by
        simp only [dbar, smul_eq_mul, mul_add, ← mul_assoc, I_mul_I]; ring,
      norm_mul, norm_I, one_mul, hdb n z hzb, norm_mul, Complex.norm_exp]
    rw [mul_assoc]
    refine mul_le_mul (Real.exp_le_exp.2 ?_) ?_ (norm_nonneg _) (Real.exp_nonneg _)
    · have h1 := hn1 z
      rw [dist_eq_norm] at h1
      have h2 := re_le_norm (-Φ n z)
      rw [norm_neg] at h2
      linarith [norm_le_norm_add_norm_sub' (Φ n z) (Φ₀ z), norm_sub_rev (Φ₀ z) (Φ n z), hM z hz]
    · have hone : (χ : ℂ → ℝ) z = 1 :=
        χ.one_of_mem_closedBall (ball_subset_closedBall hzb)
      have hpos : 0 < normSq (w z) + e n := add_pos_of_nonneg_of_pos (normSq_nonneg _) (he0 n)
      have heq : dbar w z - α n z * w z =
          dbar w z * ((e n / (normSq (w z) + e n) : ℝ) : ℂ) := by
        simp only [hα, quotient, hone, ofReal_one, one_mul]
        have hne : ((normSq (w z) + e n : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hpos.ne'
        have hc : conj (w z) * w z = (normSq (w z) : ℂ) := (normSq_eq_conj_mul_self).symm
        push_cast at hne ⊢
        field_simp
        linear_combination -(dbar w z) * hc
      rw [heq, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (div_pos (he0 n) hpos)]
      refine (mul_le_mul_of_nonneg_right (hle z (ball_subset_ball (by linarith) hzb))
        (by positivity)).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hC
      rw [← mul_div_assoc, div_le_iff₀ hpos, normSq_eq_norm_sq]
      nlinarith [Real.mul_self_sqrt (he0 n).le, Real.sqrt_nonneg (e n),
        sq_nonneg (‖w z‖ - Real.sqrt (e n)), norm_nonneg (w z)]
  have hzero : Tendsto (fun n => Real.exp (M + 1) * C * Real.sqrt (e n) * |b.im - a.im| *
      |b.re - a.re|) atTop (𝓝 0) := by
    have := (((Real.continuous_sqrt.tendsto 0).comp
      (tendsto_one_div_add_atTop_nhds_zero_nat)).const_mul (Real.exp (M + 1) * C)).mul_const
        |b.im - a.im| |>.mul_const |b.re - a.re|
    simpa [he, Function.comp_def] using this
  refine squeeze_zero_norm' ?_ hzero
  filter_upwards [hdbd] with n hn'
  have hd : DifferentiableOn ℝ (hn n) K := fun z hz =>
    (((hTd n z).neg.cexp).mul ((hw.contDiffAt (isOpen_ball.mem_nhds
      (ball_subset_ball (by linarith) (hKb hz)))).differentiableAt
        two_ne_zero)).differentiableWithinAt
  rw [integral_boundary_rect_of_differentiableOn_real (hn n) a b hd
    (Measure.integrableOn_of_bounded (M := Real.exp (M + 1) * C * Real.sqrt (e n))
      hKc.measure_lt_top.ne ((((measurable_fderiv_apply_const ℝ (hn n) 1).const_smul I).sub
        (measurable_fderiv_apply_const ℝ (hn n) I)).aestronglyMeasurable)
      ((ae_restrict_iff' hKc.measurableSet).2 (Eventually.of_forall hn')))]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun y hy =>
    hn' _ ⟨by simpa using uIoc_subset_uIcc hx, by simpa using uIoc_subset_uIcc hy⟩

/-- **The order at a point.**  Near a point a solution vanishes identically or is a power of the
distance to the point times a continuous factor without zeros. -/
theorem eventually_eq_zero_or_exists_pow (hw : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ 2 w z)
    (hle : ∀ᶠ z in 𝓝 z₀, ‖dbar w z‖ ≤ C * ‖w z‖) :
    (∀ᶠ z in 𝓝 z₀, w z = 0) ∨ ∃ (m : ℕ) (q : ℂ → ℂ), q z₀ ≠ 0 ∧
      (∀ᶠ z in 𝓝 z₀, ContinuousAt q z) ∧ ∀ᶠ z in 𝓝 z₀, w z = (z - z₀) ^ m * q z := by
  obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hw.and hle)
  obtain ⟨Φ, h, hΦ, hh, heq⟩ := exists_holomorphic_factor hR
    (fun z hz => (hball z hz).1.contDiffWithinAt) fun z hz => (hball z hz).2
  have hnhds : ball z₀ (R / 2) ∈ 𝓝 z₀ := ball_mem_nhds _ (half_pos hR)
  have han : AnalyticAt ℂ h z₀ := hh.analyticAt hnhds
  by_cases h0 : ∀ᶠ z in 𝓝 z₀, h z = 0
  · refine Or.inl ?_
    filter_upwards [h0, hnhds] with z hz hzb
    rw [heq z hzb, hz, mul_zero]
  obtain ⟨m, g, hg, hg0, hgm⟩ := han.exists_eventuallyEq_pow_smul_nonzero_iff.2 h0
  refine Or.inr ⟨m, fun z => exp (Φ z) * g z, mul_ne_zero (exp_ne_zero _) hg0, ?_, ?_⟩
  · filter_upwards [hg.eventually_analyticAt] with z hz
    exact ((continuous_exp.comp hΦ).continuousAt).mul hz.continuousAt
  · filter_upwards [hgm, hnhds] with z hz hzb
    rw [heq z hzb, hz, smul_eq_mul]
    ring

/-- **Zeros are isolated.** -/
theorem eventually_eq_zero_or_eventually_ne_zero (hw : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ 2 w z)
    (hle : ∀ᶠ z in 𝓝 z₀, ‖dbar w z‖ ≤ C * ‖w z‖) :
    (∀ᶠ z in 𝓝 z₀, w z = 0) ∨ ∀ᶠ z in 𝓝[≠] z₀, w z ≠ 0 := by
  refine (eventually_eq_zero_or_exists_pow hw hle).imp_right fun ⟨m, q, hq, hqc, hqm⟩ => ?_
  rw [eventually_nhdsWithin_iff]
  filter_upwards [hqm, hqc.self_of_nhds.eventually_ne hq] with z hz hqz hne
  rw [hz]
  exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.2 hne)) hqz

end CauchyTransform
