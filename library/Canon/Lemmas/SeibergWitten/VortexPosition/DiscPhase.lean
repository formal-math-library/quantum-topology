/-
Nearly holomorphic functions of the same length on a disc, for two connections.
-/
import Canon.Lemmas.Analysis.DbarLimit
import Canon.Lemmas.FurtherTheory.Faithful.Bundle.ParametricIntegral
import Canon.Lemmas.MeasurableRiemannMapping.UniformTransform
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Montel
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Meromorphic.NormalForm
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Phases of nearly holomorphic functions on a disc

Let `∂̄f + i b f` be small, where `b` is the part of type `(0, 1)` of a real one-form.  Then `f` is
nearly the product of an exponential and a holomorphic function.  So if two sequences of such
functions, for two sequences of forms, have limits of the same length, these have the same zeros and
differ by a phase.  The change of this phase along a segment is the limit of the integrals of the
difference of the forms.

## Main results

* `SeibergWitten.VortexPosition.exp_mul_eq_of_norm_eq`: the change of the phase.
-/

open Complex Filter MeasureTheory MeasurableRiemann Metric Set StableMappingClass.Moduli
open scoped ContDiff Topology

noncomputable section

namespace SeibergWitten.VortexPosition

/-- **Bounded solutions** of `∂̄u = b` on the unit disc. -/
private theorem exists_wirtingerBar_eq_of_le {R : ℝ} (hR : 1 < R) : ∃ C, 0 ≤ C ∧
    ∀ (b : ℂ → ℂ) (K : ℝ), ContDiffOn ℝ ∞ b (ball 0 R) → (∀ ζ ∈ ball (0 : ℂ) R, ‖b ζ‖ ≤ K) →
      ∃ u : ℂ → ℂ, ContDiff ℝ ∞ u ∧ (∀ ζ, ‖u ζ‖ ≤ C * K) ∧
        ∀ ζ ∈ ball (0 : ℂ) 1, wirtingerBar u ζ = b ζ := by
  let β : ContDiffBump (0 : ℂ) := ⟨1, (1 + R) / 2, one_pos, left_lt_add_div_two.2 hR⟩
  have hβR : closedBall (0 : ℂ) β.rOut ⊆ ball 0 R :=
    closedBall_subset_ball (by change (1 + R) / 2 < R; exact add_div_two_lt_right.2 hR)
  let χ : ℂ → ℂ := fun ζ => (β ζ : ℂ)
  have hχ : ContDiff ℝ ∞ χ := ofRealCLM.contDiff.comp β.contDiff
  have hχc : HasCompactSupport χ :=
    β.hasCompactSupport.comp_left (g := ((↑) : ℝ → ℂ)) ofReal_zero
  have hχ0 : ∀ ζ ∉ closedBall (0 : ℂ) β.rOut, χ ζ = 0 := fun ζ hζ => by
    simp only [χ]
    rw [β.zero_of_le_dist (not_le.1 hζ).le, ofReal_zero]
  have hχs : tsupport χ ⊆ ball 0 R := (closure_minimal (fun ζ (hζ : χ ζ ≠ 0) => by_contra fun h =>
    hζ (hχ0 ζ h)) isClosed_closedBall).trans hβR
  refine ⟨Real.pi⁻¹ * kernelBound β.rOut, mul_nonneg (by positivity) (kernelBound_nonneg _),
    fun b K hb hK => ?_⟩
  have hσ := PlaneVortex.contDiff_mul_of_tsupport isOpen_ball hb hχ hχs
  obtain ⟨h1, h2⟩ := contDiff_cauchyTransform hσ hχc.mul_left
  refine ⟨_, h1, fun ζ => ?_, fun ζ hζ => ?_⟩
  · have h3 := norm_cauchyTransform_sub_le (τ := 0)
      ((norm_nonneg _).trans (hK 0 (mem_ball_self (zero_le_one.trans_lt hR)))) hσ.continuous
          continuous_zero
      (fun x hx => by rw [hχ0 x hx, mul_zero]) (fun x _ => rfl) (fun x hx => ?_) ζ
    · simpa [cauchyTransform] using h3
    · rw [Pi.zero_apply, sub_zero, norm_mul, norm_real, Real.norm_of_nonneg β.nonneg]
      exact (mul_le_of_le_one_right (norm_nonneg _) β.le_one).trans (hK x (hβR hx))
  · rw [h2, show χ ζ = 1 by simp [χ, β.one_of_mem_closedBall (ball_subset_closedBall hζ)], mul_one]

/-- **Nearly holomorphic functions for a connection** are products of exponentials and holomorphic
functions, up to small errors. -/
private theorem exists_norm_sub_exp_mul_le {R : ℝ} (hR : 1 < R) (K : ℝ) : ∃ C, 0 ≤ C ∧
    ∀ (f b : ℂ → ℂ) (δ : ℝ), ContDiffOn ℝ ∞ f (ball 0 R) → ContDiffOn ℝ ∞ b (ball 0 R) →
      (∀ ζ ∈ ball (0 : ℂ) R, ‖b ζ‖ ≤ K ∧ ‖wirtingerBar f ζ + I * b ζ * f ζ‖ ≤ δ) →
      ∃ u H : ℂ → ℂ, ContDiff ℝ ∞ u ∧ DifferentiableOn ℂ H (ball 0 1) ∧ (∀ ζ, ‖u ζ‖ ≤ C) ∧
        ∀ ζ ∈ ball (0 : ℂ) 1, wirtingerBar u ζ = -(I * b ζ) ∧
          ‖f ζ - exp (u ζ) * H ζ‖ ≤ C * δ := by
  obtain ⟨C, hC, h⟩ := exists_wirtingerBar_eq_of_le hR
  refine ⟨max (C * K) (Real.exp (C * K) * (C * Real.exp (C * K))),
    le_max_of_le_right (by positivity), fun f b δ hf hb hδ => ?_⟩
  obtain ⟨u, hu, huC, hub⟩ := h (fun ζ => -(I * b ζ)) K (contDiffOn_const.mul hb).neg
    fun ζ hζ => by simpa using (hδ ζ hζ).1
  have hexp (ζ : ℂ) : ‖exp (-u ζ)‖ ≤ Real.exp (C * K) ∧ ‖exp (u ζ)‖ ≤ Real.exp (C * K) := by
    have h1 := abs_le.1 ((abs_re_le_norm _).trans (huC ζ))
    rw [norm_exp, norm_exp, Real.exp_le_exp, Real.exp_le_exp, neg_re]
    exact ⟨neg_le.2 h1.1, h1.2⟩
  have hf' := (contDiffOn_wirtinger isOpen_ball hf).2
  obtain ⟨T, hT, hTC, hTb⟩ := h (fun ζ => exp (-u ζ) * (wirtingerBar f ζ + I * b ζ * f ζ))
    (Real.exp (C * K) * δ) (hu.neg.cexp.contDiffOn.mul (hf'.add ((contDiffOn_const.mul hb).mul hf)))
    fun ζ hζ => by
      rw [norm_mul]
      exact mul_le_mul (hexp ζ).1 (hδ ζ hζ).2 (norm_nonneg _) (Real.exp_pos _).le
  refine ⟨u, fun ζ => exp (-u ζ) * f ζ - T ζ, hu, fun ζ hζ => ?_,
    fun ζ => (huC ζ).trans (le_max_left _ _), fun ζ hζ => ⟨hub ζ hζ, ?_⟩⟩
  · have hζR : ζ ∈ ball (0 : ℂ) R := ball_subset_ball hR.le hζ
    have h1 := (hu.differentiable (by simp) ζ).hasFDerivAt
    have h2 := ((hf.contDiffAt (isOpen_ball.mem_nhds hζR)).differentiableAt (by simp)).hasFDerivAt
    have h3 := (hT.differentiable (by simp) ζ).hasFDerivAt
    have h4 : HasFDerivAt (fun ζ => exp (-u ζ) * f ζ - T ζ) _ ζ := ((h1.fun_neg.cexp).mul h2).sub h3
    refine (differentiableAt_of_wirtingerBar_eq_zero h4.differentiableAt ?_).differentiableWithinAt
    have h5 := hub ζ hζ
    have h6 := hTb ζ hζ
    rw [wirtingerBar] at h5 h6 ⊢
    rw [h4.fderiv]
    rw [wirtingerBar] at h6
    simp
    linear_combination -2 * exp (-u ζ) * f ζ * h5 - 2 * h6
  · have h1 : f ζ - exp (u ζ) * (exp (-u ζ) * f ζ - T ζ) = exp (u ζ) * T ζ := by
      have h2 : exp (u ζ) * exp (-u ζ) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
      linear_combination -f ζ * h2
    have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hδ 0 (mem_ball_self (zero_le_one.trans_lt hR))).2
    rw [h1, norm_mul]
    refine (mul_le_mul (hexp ζ).2 (hTC ζ) (norm_nonneg _) (Real.exp_pos _).le).trans ?_
    rw [← mul_assoc C, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hδ0

/-- Holomorphic functions on a disc whose lengths are comparable have the same zeros and differ by
an exponential. -/
private theorem exists_exp_mul_eq {ρ C : ℝ} {G : Fin 2 → ℂ → ℂ}
    (hG : ∀ i, DifferentiableOn ℂ (G i) (ball 0 ρ))
    (h : ∀ ζ ∈ ball (0 : ℂ) ρ, ‖G 0 ζ‖ ≤ C * ‖G 1 ζ‖ ∧ ‖G 1 ζ‖ ≤ C * ‖G 0 ζ‖) {a : ℂ}
    (ha : a ∈ ball (0 : ℂ) ρ) (h0 : G 0 a ≠ 0) :
    (∀ ζ ∈ ball (0 : ℂ) ρ, ∀ᶠ w in 𝓝[≠] ζ, G 0 w ≠ 0) ∧
      ∃ k : ℂ → ℂ, DifferentiableOn ℂ k (ball 0 ρ) ∧
        ∀ ζ ∈ ball (0 : ℂ) ρ, G 1 ζ = exp (k ζ) * G 0 ζ := by
  have hA (i : Fin 2) : AnalyticOnNhd ℂ (G i) (ball 0 ρ) := (hG i).analyticOnNhd isOpen_ball
  have hc : IsPreconnected (ball (0 : ℂ) ρ) := (convex_ball 0 ρ).isPreconnected
  have hne : ∀ ζ ∈ ball (0 : ℂ) ρ, ∀ᶠ w in 𝓝[≠] ζ, G 0 w ≠ 0 := fun ζ hζ =>
    (hA 0 ζ hζ).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun h1 =>
      h0 ((hA 0).eqOn_zero_of_preconnected_of_eventuallyEq_zero hc hζ h1 ha)
  -- the quotient has neither zeros nor poles
  have hm : MeromorphicOn (G 1 / G 0) (ball 0 ρ) := fun z hz =>
    (hA 1 z hz).meromorphicAt.div (hA 0 z hz).meromorphicAt
  have hq : ∀ z ∈ ball (0 : ℂ) ρ, ∀ᶠ w in 𝓝[≠] z,
      ‖(G 1 / G 0) w‖ ≤ C ∧ 1 ≤ C * ‖(G 1 / G 0) w‖ := fun z hz => by
    filter_upwards [hne z hz, nhdsWithin_le_nhds (isOpen_ball.mem_nhds hz)] with w hw hwρ
    have hw0 := norm_pos_iff.2 hw
    rw [Pi.div_apply, norm_div, ← mul_div_assoc, div_le_iff₀ hw0, le_div_iff₀ hw0, one_mul]
    exact ⟨(h w hwρ).2, (h w hwρ).1⟩
  have hord : ∀ z ∈ ball (0 : ℂ) ρ, meromorphicOrderAt (G 1 / G 0) z = 0 := fun z hz => by
    rcases lt_trichotomy (meromorphicOrderAt (G 1 / G 0) z) 0 with h1 | h1 | h1
    · have h2 := (tendsto_norm_cobounded_atTop.comp
        (tendsto_cobounded_of_meromorphicOrderAt_neg h1)).eventually_gt_atTop C
      obtain ⟨w, h3, h4⟩ := (h2.and (hq z hz)).exists
      exact absurd h4.1 (not_le.2 h3)
    · exact h1
    · have h2 := ((tendsto_zero_of_meromorphicOrderAt_pos h1).norm.const_mul C).eventually_lt_const
        (show C * ‖(0 : ℂ)‖ < 1 by simp)
      obtain ⟨w, h3, h4⟩ := (h2.and (hq z hz)).exists
      exact absurd h4.2 (not_le.2 h3)
  set N := toMeromorphicNFOn (G 1 / G 0) (ball 0 ρ)
  have hN (z : ℂ) (hz : z ∈ ball (0 : ℂ) ρ) : AnalyticAt ℂ N z ∧ N z ≠ 0 := by
    have h1 := meromorphicNFOn_toMeromorphicNFOn (G 1 / G 0) (ball 0 ρ) hz
    have h2 := (meromorphicOrderAt_toMeromorphicNFOn hm hz).trans (hord z hz)
    exact ⟨h1.meromorphicOrderAt_nonneg_iff_analyticAt.1 h2.ge,
      h1.meromorphicOrderAt_eq_zero_iff.1 h2⟩
  have hNG : ∀ z ∈ ball (0 : ℂ) ρ, G 1 z = N z * G 0 z := fun z hz =>
    (((hA 1 z hz).frequently_eq_iff_eventually_eq ((hN z hz).1.mul (hA 0 z hz))).1
      (Eventually.frequently (by
        filter_upwards [hm.toMeromorphicNFOn_eq_self_on_nhdsNE hz, hne z hz] with w h1 h2
        simp [N, h1, h2]))).self_of_nhds
  -- its logarithm
  have hNd : DifferentiableOn ℂ N (ball 0 ρ) := fun z hz =>
    (hN z hz).1.differentiableAt.differentiableWithinAt
  obtain ⟨k, hk0, hk⟩ := ((hNd.deriv isOpen_ball).div hNd fun z hz =>
    (hN z hz).2).isExactOn_ball.with_val_at a (log (N a))
  refine ⟨hne, k, fun z hz => (hk z hz).differentiableAt.differentiableWithinAt, fun z hz => ?_⟩
  have hd : ∀ t ∈ ball (0 : ℂ) ρ, HasDerivAt (fun t => N t * exp (-k t)) 0 t := fun t ht => by
    refine (((hN t ht).1.differentiableAt.hasDerivAt).mul ((hk t ht).neg.cexp)).congr_deriv ?_
    simp only [Pi.div_apply]
    field_simp [(hN t ht).2]
    ring
  have h1 : N z * exp (-k z) = N a * exp (-k a) := isOpen_ball.is_const_of_deriv_eq_zero hc
    (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt)
    (fun y hy => (hd y hy).deriv) hz ha
  rw [hk0, exp_neg, exp_neg, exp_log (hN a ha).2, mul_inv_cancel₀ (hN a ha).2,
    mul_inv_eq_one₀ (exp_ne_zero _)] at h1
  rw [hNG z hz, h1]


/-- The derivative of the mean of the real part of a solution of `∂̄q = -i β` over a horizontal
segment. -/
private theorem hasDerivAt_integral_re {ρ r y : ℝ} {q β : ℂ → ℂ} (hq : ContDiffOn ℝ ∞ q (ball 0 ρ))
    (hβ : ∀ ζ ∈ ball (0 : ℂ) ρ, wirtingerBar q ζ = -(I * β ζ))
    (hy : ∀ s ∈ Icc (0 : ℝ) 1, ((2 * s - 1) * r + y * I : ℂ) ∈ ball (0 : ℂ) ρ) :
    HasDerivAt (fun y : ℝ => ∫ s in (0 : ℝ)..1, 2 * r * (q ((2 * s - 1) * r + y * I)).re)
      (-(∫ s in (0 : ℝ)..1, 4 * r * (β ((2 * s - 1) * r + y * I)).re) -
        ((q (r + y * I)).im - (q (-r + y * I)).im)) y := by
  let A : ℝ × ℝ →L[ℝ] ℂ := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight I +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ((2 * r : ℝ) : ℂ)
  let z (p : ℝ × ℝ) : ℂ := (2 * p.2 - 1) * r + p.1 * I
  have hz0 : z = fun p => A p - r := funext fun p => by
    simp [z, A]
    ring
  have hz (p : ℝ × ℝ) : HasFDerivAt z A p := hz0 ▸ A.hasFDerivAt.sub_const (r : ℂ)
  have hzs : ContDiff ℝ ∞ z := hz0 ▸ A.contDiff.sub contDiff_const
  have hqd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) := hq.contDiffAt (isOpen_ball.mem_nhds (hy s hs))
  have hqz (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ContDiffAt ℝ 1 (fun p => q (z p)) (y, s) :=
    ((hqd s hs).comp (y, s) hzs.contDiffAt).of_le (by simp)
  let f₁ (p : ℝ × ℝ) : ℝ := 2 * r * (q (z p)).re
  let f₂ (p : ℝ × ℝ) : ℝ := (q (z p)).im
  have h₁ (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ContDiffAt ℝ 1 f₁ (y, s) :=
    contDiffAt_const.mul (reCLM.contDiff.contDiffAt.comp (y, s) (hqz s hs))
  have h₂ (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ContDiffAt ℝ 1 f₂ (y, s) :=
    imCLM.contDiff.contDiffAt.comp (y, s) (hqz s hs)
  have hint {f : ℝ × ℝ → ℝ} (hf : ∀ s ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 f (y, s)) (v : ℝ × ℝ) :
      IntervalIntegrable (fun s => fderiv ℝ f (y, s) v) volume 0 1 :=
    ContinuousOn.intervalIntegrable_of_Icc zero_le_one fun s hs =>
      ((((hf s hs).fderiv_right (m := 0) (by simp)).continuousAt.comp (f := fun s : ℝ => (y, s))
        (by fun_prop)).clm_apply continuousAt_const).continuousWithinAt
  have h1 : ∫ s in (0 : ℝ)..1, 4 * r * (β ((2 * s - 1) * r + y * I)).re =
      -(∫ s in (0 : ℝ)..1, (fderiv ℝ f₁ (y, s) (1, 0) + fderiv ℝ f₂ (y, s) (0, 1))) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le zero_le_one] at hs
    have hd : HasFDerivAt (fun p => q (z p)) ((fderiv ℝ q (z (y, s))).comp A) (y, s) :=
      HasFDerivAt.comp (y, s) ((hqd s hs).differentiableAt (by simp)).hasFDerivAt (hz (y, s))
    have e₁ : HasFDerivAt f₁ _ (y, s) := (reCLM.hasFDerivAt.comp (y, s) hd).const_mul (2 * r)
    have e₂ : HasFDerivAt f₂ _ (y, s) := imCLM.hasFDerivAt.comp (y, s) hd
    have e₃ : fderiv ℝ q (z (y, s)) (2 * r) = (2 * r : ℝ) • fderiv ℝ q (z (y, s)) 1 := by
      rw [← map_smul, real_smul, mul_one, ofReal_mul, ofReal_ofNat]
    have h2 := congrArg im (hβ _ (hy s hs))
    rw [e₁.fderiv, e₂.fderiv]
    rw [wirtingerBar] at h2
    simp [A, e₃] at h2 ⊢
    linear_combination 4 * r * h2
  refine (FurtherTheory.Faithful.hasFDerivAt_integral h₁).differentiableAt.hasDerivAt.congr_deriv ?_
  rw [h1, intervalIntegral.integral_add (hint h₁ _) (hint h₂ _),
    FurtherTheory.Faithful.integral_fderiv_snd h₂, neg_neg]
  refine (fderiv_apply_one_eq_deriv.symm.trans
    (FurtherTheory.Faithful.fderiv_integral h₁ 1)).trans ?_
  norm_num [f₂, z]

/-- **Nearly holomorphic functions of the same length** on a disc, for two connections, have the
same zeros, and their phases differ along a segment by the integral of the difference of the
connections. -/
theorem exp_mul_eq_of_norm_eq {R r K : ℝ} (hr0 : 0 < r) (hr : r < 1) (hR : 1 < R)
    {f b : ℕ → Fin 2 → ℂ → ℂ} {g : Fin 2 → ℂ → ℂ} {δ : ℕ → ℝ} {L : ℝ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0))
    (hf : ∀ n i, ContDiffOn ℝ ∞ (f n i) (ball 0 R) ∧ ContDiffOn ℝ ∞ (b n i) (ball 0 R))
    (h : ∀ n i, ∀ ζ ∈ ball (0 : ℂ) R, ‖f n i ζ‖ ≤ K ∧ ‖b n i ζ‖ ≤ K ∧
      ‖wirtingerBar (f n i) ζ + I * b n i ζ * f n i ζ‖ ≤ δ n)
    (hg : ∀ ζ ∈ ball (0 : ℂ) 1, ‖g 0 ζ‖ = ‖g 1 ζ‖ ∧
      ∀ i, Tendsto (fun n => f n i ζ) atTop (𝓝 (g i ζ)))
    (hL : TendstoUniformlyOnFilter (fun n (y : ℝ) => ∫ s in (0 : ℝ)..1, 4 * r *
      (b n 1 ((2 * s - 1) * r + y * I) - b n 0 ((2 * s - 1) * r + y * I)).re) L atTop (𝓝 0))
    (h0 : g 0 (-r) ≠ 0) :
    g 1 r * g 0 (-r) = exp (-(L 0 * I)) * (g 1 (-r) * g 0 r) ∧
      ∃ᶠ ζ in 𝓝 (r : ℂ), g 0 ζ ≠ 0 := by
  obtain ⟨C, hC, hfac⟩ := exists_norm_sub_exp_mul_le hR K
  choose u H hu hH huC hfH using fun n i => hfac (f n i) (b n i) (δ n) (hf n i).1 (hf n i).2
    fun ζ hζ => (h n i ζ hζ).2
  obtain ⟨D, hD⟩ := hδ.bddAbove_range
  have hexp (n : ℕ) (i : Fin 2) (ζ : ℂ) :
      ‖exp (-u n i ζ)‖ ≤ Real.exp C ∧ ‖exp (u n i ζ)‖ ≤ Real.exp C := by
    have h1 := abs_le.1 ((abs_re_le_norm _).trans (huC n i ζ))
    rw [norm_exp, norm_exp, Real.exp_le_exp, Real.exp_le_exp, neg_re]
    exact ⟨neg_le.2 h1.1, h1.2⟩
  have hHf (n : ℕ) (i : Fin 2) {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) :
      ‖H n i ζ - exp (-u n i ζ) * f n i ζ‖ ≤ Real.exp C * (C * δ n) := by
    have h1 : H n i ζ - exp (-u n i ζ) * f n i ζ =
        -(exp (-u n i ζ) * (f n i ζ - exp (u n i ζ) * H n i ζ)) := by
      have h2 : exp (-u n i ζ) * exp (u n i ζ) = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
      linear_combination -H n i ζ * h2
    rw [h1, norm_neg, norm_mul]
    exact mul_le_mul (hexp n i ζ).1 (hfH n i ζ hζ).2 (norm_nonneg _) (Real.exp_pos _).le
  have hHb (n : ℕ) (i : Fin 2) (ζ : ℂ) (hζ : ζ ∈ ball (0 : ℂ) 1) :
      ‖H n i ζ‖ ≤ Real.exp C * (C * D) + Real.exp C * K := by
    rw [← sub_add_cancel (H n i ζ) (exp (-u n i ζ) * f n i ζ)]
    refine norm_add_le_of_le ((hHf n i hζ).trans ?_) ?_
    · have := hD (mem_range_self n)
      gcongr
    · rw [norm_mul]
      exact mul_le_mul (hexp n i ζ).1 (h n i ζ (ball_subset_ball hR.le hζ)).1 (norm_nonneg _)
        (Real.exp_pos _).le
  obtain ⟨ρ, hrρ, hρ⟩ := exists_between hr
  obtain ⟨σ, G, hσ, hG⟩ := exists_common_subseq hρ hH hHb
  -- the differences of the exponents converge
  let v (n : ℕ) (ζ : ℂ) : ℂ := u n 1 ζ - u n 0 ζ
  have hvb (n : ℕ) (ζ : ℂ) (hζ : ζ ∈ ball (0 : ℂ) 1) :
      wirtingerBar (v n) ζ = -(I * (b n 1 ζ - b n 0 ζ)) := by
    have h1 := (hfH n 1 ζ hζ).1
    have h2 := (hfH n 0 ζ hζ).1
    rw [wirtingerBar] at h1 h2 ⊢
    rw [show fderiv ℝ (v n) ζ = fderiv ℝ (u n 1) ζ - fderiv ℝ (u n 0) ζ from
      fderiv_fun_sub ((hu n 1).differentiable (by simp) ζ) ((hu n 0).differentiable (by simp) ζ)]
    simp only [sub_apply]
    linear_combination h1 - h2
  have hvC (n : ℕ) (ζ : ℂ) : ‖v n ζ‖ ≤ C + C := norm_sub_le_of_le (huC n 1 ζ) (huC n 0 ζ)
  obtain ⟨C', hC'⟩ := exists_norm_sub_le_sqrt hρ (max (C + C) (K + K))
  have heq : Equicontinuous fun n (ζ : closedBall (0 : ℂ) ρ) => v (σ n) ζ := by
    refine Metric.equicontinuous_of_continuity_modulus (fun t => C' * √t) ?_ _ fun x y n => ?_
    · exact Continuous.tendsto' (by fun_prop) _ _ (by simp)
    · rw [dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
      refine hC' _ (((hu _ 1).sub (hu _ 0)).of_le (by simp)).contDiffOn (fun ζ hζ =>
        ⟨(hvC _ ζ).trans (le_max_left _ _), ?_⟩) _ x.2 _ y.2
      rw [hvb _ ζ hζ, norm_neg, norm_mul, norm_I, one_mul]
      exact (norm_sub_le_of_le (h _ 1 ζ (ball_subset_ball hR.le hζ)).2.1
        (h _ 0 ζ (ball_subset_ball hR.le hζ)).2.1).trans (le_max_right _ _)
  have := isCompact_iff_compactSpace.1 (isCompact_closedBall (0 : ℂ) ρ)
  obtain ⟨s, hs, w₀, -, hlim⟩ := heq.exists_subseq_tendstoLocallyUniformly fun ζ =>
    ⟨closedBall 0 (C + C), isCompact_closedBall _ _, fun n => by simpa using hvC _ ζ⟩
  let w : ℂ → ℂ := Function.extend Subtype.val w₀ 0
  let τ (n : ℕ) : ℕ := σ (s n)
  have hτ : Tendsto τ atTop atTop := (hσ.comp hs).tendsto_atTop
  have hw : TendstoUniformlyOn (fun n => v (τ n)) w atTop (closedBall 0 ρ) := by
    refine tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.2 ?_
    rw [show w ∘ Subtype.val = w₀ from
      funext fun z => Subtype.val_injective.extend_apply w₀ 0 z]
    exact tendstoLocallyUniformly_iff_tendstoUniformly_of_compactSpace.1 hlim
  have hρ1 : ball (0 : ℂ) ρ ⊆ ball 0 1 := ball_subset_ball hρ.le
  -- the relations of the limits
  have hsmall (i : Fin 2) {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) ρ) :
      Tendsto (fun n => f (τ n) i ζ - exp (u (τ n) i ζ) * H (τ n) i ζ) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => (hfH _ i ζ (hρ1 hζ)).2) (by
      simpa using (hδ.comp hτ).const_mul C)
  have hfl (i : Fin 2) {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) ρ) :
      Tendsto (fun n => f (τ n) i ζ) atTop (𝓝 (g i ζ)) := ((hg ζ (hρ1 hζ)).2 i).comp hτ
  have hHl (i : Fin 2) {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) ρ) :
      Tendsto (fun n => H (τ n) i ζ) atTop (𝓝 (G i ζ)) :=
    ((hG i).2.2.tendsto_at (ball_subset_closedBall hζ)).comp hs.tendsto_atTop
  have hgG (i : Fin 2) {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) ρ) :
      ‖g i ζ‖ ≤ Real.exp C * ‖G i ζ‖ ∧ ‖G i ζ‖ ≤ Real.exp C * ‖g i ζ‖ := by
    constructor
    · refine le_of_tendsto_of_tendsto' (hfl i hζ).norm
        (by simpa using (hsmall i hζ).norm.add ((hHl i hζ).norm.const_mul (Real.exp C))) fun n => ?_
      rw [← sub_add_cancel (f (τ n) i ζ) (exp (u (τ n) i ζ) * H (τ n) i ζ)]
      refine norm_add_le_of_le (by simp) ((norm_mul _ _).trans_le ?_)
      exact mul_le_mul_of_nonneg_right (hexp _ i ζ).2 (norm_nonneg _)
    · refine le_of_tendsto_of_tendsto' (hHl i hζ).norm (by
        simpa using (((hδ.comp hτ).const_mul C).const_mul (Real.exp C)).add
          ((hfl i hζ).norm.const_mul (Real.exp C))) fun n => ?_
      rw [← sub_add_cancel (H (τ n) i ζ) (exp (-u (τ n) i ζ) * f (τ n) i ζ)]
      refine norm_add_le_of_le (hHf _ i (hρ1 hζ)) ((norm_mul _ _).trans_le ?_)
      exact mul_le_mul_of_nonneg_right (hexp _ i ζ).1 (norm_nonneg _)
  have hrel {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) ρ) : g 1 ζ * G 0 ζ = exp (w ζ) * (g 0 ζ * G 1 ζ) := by
    have hv := (hw.tendsto_at (ball_subset_closedBall hζ)).cexp
    have h1 := ((hsmall 1 hζ).mul (hHl 0 hζ)).sub ((hv.mul (hsmall 0 hζ)).mul (hHl 1 hζ))
    have h2 := ((hfl 1 hζ).mul (hHl 0 hζ)).sub (hv.mul ((hfl 0 hζ).mul (hHl 1 hζ)))
    refine sub_eq_zero.1 (tendsto_nhds_unique h2 ((h1.congr fun n => ?_).trans_eq (by simp)))
    have h3 : exp (v (τ n) ζ) * exp (u (τ n) 0 ζ) = exp (u (τ n) 1 ζ) := by
      rw [← exp_add, sub_add_cancel]
    linear_combination H (τ n) 0 ζ * H (τ n) 1 ζ * h3
  have hrρ' : (-r : ℂ) ∈ ball (0 : ℂ) ρ := by simpa [abs_of_pos hr0] using hrρ
  obtain ⟨hne, k, hk, hkG⟩ := exists_exp_mul_eq (C := Real.exp C * Real.exp C)
    (fun i => (hG i).1) (fun ζ hζ => by
      have h1 := hgG 0 hζ
      have h2 := hgG 1 hζ
      rw [← (hg ζ (hρ1 hζ)).1] at h2
      rw [mul_assoc, mul_assoc]
      exact ⟨h1.2.trans (mul_le_mul_of_nonneg_left h2.1 (Real.exp_pos _).le),
        h2.2.trans (mul_le_mul_of_nonneg_left h1.1 (Real.exp_pos _).le)⟩) hrρ' fun h1 =>
      h0 (norm_le_zero_iff.1 ((hgG 0 hrρ').1.trans_eq (by rw [h1, norm_zero, mul_zero])))
  let q (ζ : ℂ) : ℂ := w ζ + k ζ
  have hq1 {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) ρ) : g 1 ζ = exp (q ζ) * g 0 ζ := by
    by_cases h1 : G 0 ζ = 0
    · have h2 : g 0 ζ = 0 :=
        norm_le_zero_iff.1 ((hgG 0 hζ).1.trans_eq (by rw [h1, norm_zero, mul_zero]))
      rw [h2, mul_zero, ← norm_eq_zero, ← (hg ζ (hρ1 hζ)).1, h2, norm_zero]
    · refine mul_right_cancel₀ h1 ((hrel hζ).trans ?_)
      rw [hkG ζ hζ, exp_add]
      ring
  have hg0 {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) ρ) : ∀ᶠ w in 𝓝[≠] ζ, w ∈ ball (0 : ℂ) ρ ∧ g 0 w ≠ 0 := by
    filter_upwards [hne ζ hζ, nhdsWithin_le_nhds (isOpen_ball.mem_nhds hζ)] with w hw hwρ
    refine ⟨hwρ, fun h1 => hw (norm_le_zero_iff.1 ((hgG 0 hwρ).2.trans_eq ?_))⟩
    rw [h1, norm_zero, mul_zero]
  have hwc : ContinuousOn w (closedBall 0 ρ) :=
    hw.continuousOn (.of_forall fun n => ((hu _ 1).continuous.sub (hu _ 0).continuous).continuousOn)
  have hq0 {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) ρ) : (q ζ).re = 0 := by
    have h1 : ContinuousAt (fun ζ => (q ζ).re) ζ := continuous_re.continuousAt.comp
      ((hwc.continuousAt (closedBall_mem_nhds_of_mem hζ)).add
        (hk.continuousOn.continuousAt (isOpen_ball.mem_nhds hζ)))
    refine tendsto_nhds_unique (h1.tendsto.mono_left (nhdsWithin_le_nhds (s := {ζ}ᶜ)))
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [hg0 hζ] with w hw
    have h2 := (hg w (hρ1 hw.1)).1
    rw [hq1 hw.1, norm_mul, norm_exp, eq_comm, mul_eq_right₀ (norm_ne_zero_iff.2 hw.2),
      Real.exp_eq_one_iff] at h2
    exact h2.symm
  -- the derivative of the mean of the real part
  let l (y : ℝ) : ℝ := -L y - ((q (r + y * I)).im - (q (-r + y * I)).im)
  have hl : HasDerivAt (fun _ : ℝ => (0 : ℝ)) (l 0) 0 := by
    have hy : ∀ᶠ y : ℝ in 𝓝 0, ∀ s ∈ Icc (0 : ℝ) 1,
        ((2 * s - 1) * r + y * I : ℂ) ∈ ball (0 : ℂ) ρ := by
      filter_upwards [ball_mem_nhds (0 : ℝ) (sub_pos.2 hrρ)] with y hy s hs
      rw [mem_ball_zero_iff, Real.norm_eq_abs] at hy
      rw [mem_ball_zero_iff]
      refine (norm_add_le _ _).trans_lt ?_
      have h1 : ‖((2 * s - 1) * r : ℂ)‖ ≤ r := by
        rw [show ((2 * s - 1) * r : ℂ) = ((2 * s - 1) * r : ℝ) by push_cast; rfl, norm_real,
          Real.norm_eq_abs, abs_le]
        constructor <;> nlinarith [hs.1, hs.2]
      have h2 : ‖(y * I : ℂ)‖ = |y| := by simp
      linarith
    have hend {y : ℝ} (hy : ∀ s ∈ Icc (0 : ℝ) 1, ((2 * s - 1) * r + y * I : ℂ) ∈ ball (0 : ℂ) ρ) :
        (r + y * I : ℂ) ∈ closedBall (0 : ℂ) ρ ∧ (-r + y * I : ℂ) ∈ closedBall (0 : ℂ) ρ := by
      have h1 := ball_subset_closedBall (hy 1 (right_mem_Icc.2 zero_le_one))
      have h2 := ball_subset_closedBall (hy 0 (left_mem_Icc.2 zero_le_one))
      norm_num at h1 h2
      simpa using And.intro h1 h2
    have hks : ContDiffOn ℝ ∞ k (ball 0 ρ) := (hk.contDiffOn isOpen_ball).restrict_scalars ℝ
    refine hasDerivAt_of_tendstoUniformlyOnFilter (l := atTop)
      (f := fun n (y : ℝ) => ∫ s in (0 : ℝ)..1,
        2 * r * (v (τ n) ((2 * s - 1) * r + y * I) + k ((2 * s - 1) * r + y * I)).re)
      (f' := fun n (y : ℝ) => -(∫ s in (0 : ℝ)..1, 4 * r * (b (τ n) 1 ((2 * s - 1) * r + y * I) -
        b (τ n) 0 ((2 * s - 1) * r + y * I)).re) - ((v (τ n) (r + y * I) + k (r + y * I)).im -
          (v (τ n) (-r + y * I) + k (-r + y * I)).im)) (g' := l) ?_ ?_ ?_
    · refine Metric.tendstoUniformlyOnFilter_iff.2 fun ε hε => ?_
      have h1 := (hτ.prodMap tendsto_id).eventually
        (Metric.tendstoUniformlyOnFilter_iff.1 hL (ε / 3) (by positivity))
      filter_upwards [h1, (Metric.tendstoUniformlyOn_iff.1 hw (ε / 3) (by positivity)).prod_inl _,
        hy.prod_inr atTop] with p h1 h2 h3
      have h4 := (abs_im_le_norm _).trans_lt ((dist_eq_norm _ _).symm.trans_lt
        (h2 _ (hend h3).1))
      have h5 := (abs_im_le_norm _).trans_lt ((dist_eq_norm _ _).symm.trans_lt
        (h2 _ (hend h3).2))
      rw [Real.dist_eq] at h1 ⊢
      simp only [Prod.map_fst, Prod.map_snd, id_eq] at h1
      simp only [l, q, add_im, sub_im] at h4 h5 ⊢
      rw [abs_lt] at h1 h4 h5 ⊢
      constructor <;> linarith [h1.1, h1.2, h4.1, h4.2, h5.1, h5.2]
    · filter_upwards [hy.prod_inr atTop] with p hp
      refine hasDerivAt_integral_re (q := fun ζ => v (τ p.1) ζ + k ζ)
        (β := fun ζ => b (τ p.1) 1 ζ - b (τ p.1) 0 ζ)
        (((hu _ 1).sub (hu _ 0)).contDiffOn.add hks) (fun ζ hζ => ?_) hp
      rw [(wirtinger_add (((hu _ 1).sub (hu _ 0)).differentiable (by simp) ζ)
        ((hks.contDiffAt (isOpen_ball.mem_nhds hζ)).differentiableAt (by simp))).2,
        hvb _ ζ (hρ1 hζ),
        (wirtinger_of_differentiableAt (hk.differentiableAt (isOpen_ball.mem_nhds hζ))).2, add_zero]
    · filter_upwards [hy] with y hy
      refine Metric.tendsto_nhds.2 fun ε hε => ?_
      filter_upwards [Metric.tendstoUniformlyOn_iff.1 hw (ε / (4 * r)) (by positivity)] with n hn
      have h1 (s : ℝ) (hs : s ∈ uIoc (0 : ℝ) 1) : ‖2 * r * (v (τ n) ((2 * s - 1) * r + y * I) +
          k ((2 * s - 1) * r + y * I)).re‖ ≤ ε / 2 := by
        rw [uIoc_of_le zero_le_one] at hs
        have h2 := hy s (Ioc_subset_Icc_self hs)
        have h3 := (abs_re_le_norm _).trans ((dist_eq_norm _ _).symm.trans_le
          (hn _ (ball_subset_closedBall h2)).le)
        have h4 := hq0 h2
        rw [norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
        rw [sub_re, abs_sub_comm] at h3
        rw [show (v (τ n) ((2 * s - 1) * r + y * I) + k ((2 * s - 1) * r + y * I)).re =
          (v (τ n) ((2 * s - 1) * r + y * I)).re - (w ((2 * s - 1) * r + y * I)).re by
            simp only [q, add_re] at h4 ⊢
            linarith]
        refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq ?_
        field_simp
        ring
      rw [dist_zero_right]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const h1).trans_lt ?_
      simp
      exact hε
  have hl0 : L 0 = -((q r).im - (q (-r)).im) := by
    have := hl.unique (hasDerivAt_const 0 0)
    simp [l] at this
    linarith
  have hrρ'' : (r : ℂ) ∈ ball (0 : ℂ) ρ := by simpa [abs_of_pos hr0] using hrρ
  refine ⟨?_, ((hg0 hrρ'').mono fun w hw => hw.2).frequently.filter_mono nhdsWithin_le_nhds⟩
  have e1 : -(L 0 * I : ℂ) = q r - q (-r) := by
    apply Complex.ext
    · simp [hq0 hrρ', hq0 hrρ'']
    · simp [hl0]
  rw [e1, hq1 hrρ', hq1 hrρ'', exp_sub]
  field_simp [exp_ne_zero]

end SeibergWitten.VortexPosition
