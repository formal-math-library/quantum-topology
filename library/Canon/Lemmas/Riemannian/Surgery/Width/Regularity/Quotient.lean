/-
Difference quotients of approximable maps of the plane.
-/
import Canon.Lemmas.Riemannian.Surgery.Width.Regularity.Oscillation
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Difference quotients of approximable maps

For an approximable pair `(f, f')` of exponent `p ≥ 1` the weak derivative identity holds, the
weighted squares of the increments `f (z + s) - f z` are bounded by `|s|²` against the powers of
the weight and of `f'`, and the difference quotients converge to `f'` in the mean.

## Main results

* `Riemannian.Width.IsApproximable.integral_smul_eq`: the weak derivative identity.
* `Riemannian.Width.IsApproximable.integral_weight_diff_le`: the bound of the increments.
* `Riemannian.Width.IsApproximable.tendsto_integral_norm_diffQuotient_sub`: the convergence.
-/

open Complex MeasureTheory Filter Set Metric
open scoped ContDiff Topology

noncomputable section

namespace Riemannian.Width

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {p : ℝ} {f : ℂ → F} {f' : ℂ → ℂ →L[ℝ] F} {L : Set ℂ}

/-- A number is a small multiple of one plus a large multiple of its power. -/
theorem le_add_rpow_mul {a t p : ℝ} (ha : 0 ≤ a) (ht : 0 < t) (hp : 1 ≤ p) :
    a ≤ t + t ^ (1 - p) * a ^ p := by
  rcases le_total a t with h | h
  · exact le_add_of_le_of_nonneg h (by positivity)
  · refine le_add_of_nonneg_of_le ht.le ?_
    have ha0 : 0 < a := ht.trans_le h
    calc a = a ^ (1 - p) * a ^ p := by rw [← Real.rpow_add ha0]; simp
      _ ≤ t ^ (1 - p) * a ^ p := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos ht h (sub_nonpos.2 hp)) (by positivity)

/-- The increment of a `C¹` map is the mean of its derivative. -/
theorem sub_eq_intervalIntegral {g : ℂ → F} (hg : ContDiff ℝ 1 g) (z s : ℂ) :
    g (z + s) - g z = ∫ t in (0 : ℝ)..1, fderiv ℝ g (z + t • s) s := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => g (z + t • s)) (fderiv ℝ g (z + t • s) s) t :=
    fun t => by
    have h1 : HasDerivAt (fun t : ℝ => z + t • s) s t := by
      simpa using ((hasDerivAt_id t).smul_const s).const_add z
    exact (hg.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t h1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((((hg.continuous_fderiv one_ne_zero).comp (by fun_prop)).clm_apply
      continuous_const).intervalIntegrable 0 1)]
  simp

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] in
/-- The square of a mean is at most the mean of the square. -/
theorem sq_intervalIntegral_le {φ : ℝ → ℝ} (hφ : Continuous φ) :
    (∫ t in (0 : ℝ)..1, φ t) ^ 2 ≤ ∫ t in (0 : ℝ)..1, φ t ^ 2 := by
  set c := ∫ t in (0 : ℝ)..1, φ t
  have h : 0 ≤ ∫ t in (0 : ℝ)..1, (φ t - c) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun t _ => sq_nonneg _
  have e : ∀ t, (φ t - c) ^ 2 = φ t ^ 2 - (2 * c) * φ t + c ^ 2 := fun t => by ring
  simp only [e] at h
  have i1 : IntervalIntegrable (fun t => φ t ^ 2) volume 0 1 := (hφ.pow 2).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun t => 2 * c * φ t) volume 0 1 :=
    (hφ.const_mul _).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (i1.sub i2) intervalIntegrable_const,
    intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const] at h
  simp only [sub_zero, smul_eq_mul, one_mul] at h
  nlinarith

/-- The means over a segment of translates of a continuous function of compact support have the
integral of the function. -/
theorem integral_intervalIntegral_translate {φ : ℂ → ℝ} (hφ : Continuous φ)
    (hc : HasCompactSupport φ) (s : ℂ) :
    Integrable (fun z => ∫ t in (0 : ℝ)..1, φ (z + t • s)) ∧
      ∫ z, (∫ t in (0 : ℝ)..1, φ (z + t • s)) = ∫ z, φ z := by
  have hcont : Continuous fun z => ∫ t in (0 : ℝ)..1, φ (z + t • s) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun z t => φ (z + t • s))
      (hφ.comp (by fun_prop : Continuous fun q : ℂ × ℝ => q.1 + q.2 • s)) 0 1
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
  have hsupp : HasCompactSupport fun z => ∫ t in (0 : ℝ)..1, φ (z + t • s) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) (R + ‖s‖)) fun z hz => ?_
    refine (intervalIntegral.integral_congr fun t ht => ?_).trans intervalIntegral.integral_zero
    refine image_eq_zero_of_notMem_tsupport fun hm => hz ?_
    rw [uIcc_of_le zero_le_one] at ht
    have h1 := mem_closedBall_zero_iff.1 (hR hm)
    have h2 : ‖t • s‖ ≤ ‖s‖ := by
      rw [norm_smul, Real.norm_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg s) ht.2
    refine mem_closedBall_zero_iff.2 ?_
    have h3 := norm_le_norm_add_norm_sub' z (z + t • s)
    rw [sub_add_cancel_left, norm_neg] at h3
    linarith
  refine ⟨hcont.integrable_of_hasCompactSupport hsupp, ?_⟩
  have hK : IsCompact (closedBall (0 : ℂ) (R + ‖s‖)) := isCompact_closedBall _ _
  have hφs : ∀ t : ℝ, ∫ z, φ (z + t • s) = ∫ z, φ z := fun t => integral_add_right_eq_self φ _
  simp only [intervalIntegral.integral_of_le zero_le_one]
  rw [integral_integral_swap ?_]
  · simp [hφs, -Complex.real_smul]
  · have h0 : Continuous fun q : ℂ × ℝ => φ (q.1 + q.2 • s) := by fun_prop
    have hint : IntegrableOn (fun q : ℂ × ℝ => φ (q.1 + q.2 • s))
        (closedBall (0 : ℂ) (R + ‖s‖) ×ˢ Icc (0 : ℝ) 1) (volume.prod volume) :=
      h0.continuousOn.integrableOn_compact (hK.prod isCompact_Icc)
    have h1 : IntegrableOn (fun q : ℂ × ℝ => φ (q.1 + q.2 • s))
        (univ ×ˢ Ioc (0 : ℝ) 1) (volume.prod volume) := by
      refine hint.of_forall_sdiff_eq_zero (MeasurableSet.univ.prod measurableSet_Ioc) fun q hq => ?_
      refine image_eq_zero_of_notMem_tsupport fun hm => hq.2 ?_
      refine ⟨mem_closedBall_zero_iff.2 ?_, Ioc_subset_Icc_self hq.1.2⟩
      have h2 : ‖q.2 • s‖ ≤ ‖s‖ := by
        rw [norm_smul, Real.norm_of_nonneg hq.1.2.1.le]
        exact mul_le_of_le_one_left (norm_nonneg s) hq.1.2.2
      have h3 := norm_le_norm_add_norm_sub' q.1 (q.1 + q.2 • s)
      rw [sub_add_cancel_left, norm_neg] at h3
      linarith [mem_closedBall_zero_iff.1 (hR hm)]
    rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at h1
    exact h1

namespace IsApproximable

omit [CompleteSpace F] in
/-- The derivative of an approximable pair is integrable. -/
theorem integrable_deriv (h : IsApproximable p f f' L) (hp : 1 ≤ p) : Integrable f' := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  refine (((integrable_indicator_iff h.isCompact.measurableSet).2
    (integrableOn_const (C := (1 : ℝ)) h.isCompact.measure_lt_top.ne)).add h.integrable).mono'
    h.measurable ?_
  filter_upwards [h.ae_eq_zero hp0] with z hz
  by_cases hzL : z ∈ L
  · simpa [hzL] using le_add_rpow_mul (norm_nonneg (f' z)) one_pos hp
  · simp [hz hzL, hzL, hp0.ne']

omit [CompleteSpace F] in
/-- The distance in the mean of the derivative to an approximation supported in `L` is controlled
by the distance in the power `p`. -/
theorem integral_norm_sub_le (h : IsApproximable p f f' L) (hp : 1 ≤ p) {g : ℂ → F}
    (hg : ContDiff ℝ ∞ g) (hgL : tsupport g ⊆ L) {t : ℝ} (ht : 0 < t) :
    Integrable (fun z => ‖fderiv ℝ g z - f' z‖) ∧
      ∫ z, ‖fderiv ℝ g z - f' z‖ ≤
        t * volume.real L + t ^ (1 - p) * ∫ z, ‖fderiv ℝ g z - f' z‖ ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hgc : HasCompactSupport g := h.isCompact.of_isClosed_subset (isClosed_tsupport _) hgL
  have hi := h.integrable_sub hp0 hg hgc
  have hI : Integrable (fun z => fderiv ℝ g z - f' z) :=
    ((hg.continuous_fderiv (by simp)).integrable_of_hasCompactSupport (hgc.fderiv ℝ)).sub
      (h.integrable_deriv hp)
  have hc : Integrable (L.indicator fun _ => t) :=
    (integrable_indicator_iff h.isCompact.measurableSet).2
      (integrableOn_const h.isCompact.measure_lt_top.ne)
  refine ⟨hI.norm, ?_⟩
  refine (integral_mono_ae hI.norm (hc.add (hi.const_mul (t ^ (1 - p)))) ?_).trans (le_of_eq ?_)
  · filter_upwards [h.ae_eq_zero hp0] with z hz
    by_cases hzL : z ∈ L
    · simpa [hzL] using le_add_rpow_mul (norm_nonneg (fderiv ℝ g z - f' z)) ht hp
    · simp [hzL, hz hzL, fderiv_of_notMem_tsupport ℝ fun hm => hzL (hgL hm),
        show p ≠ 0 from hp0.ne']
  · simp only [Pi.add_apply]
    rw [integral_add hc (hi.const_mul _), integral_const_mul,
      integral_indicator h.isCompact.measurableSet, setIntegral_const, smul_eq_mul, mul_comm]

omit [CompleteSpace F] in
/-- The derivatives of an approximating sequence converge in the mean. -/
theorem exists_seq_tendsto_mean (h : IsApproximable p f f' L) (hp : 1 ≤ p) :
    ∃ s : ℕ → ℂ → F, (∀ n, ContDiff ℝ ∞ (s n)) ∧ (∀ n, tsupport (s n) ⊆ L) ∧
      TendstoUniformly s f atTop ∧
      Tendsto (fun n => ∫ z, ‖fderiv ℝ (s n) z - f' z‖ ^ p) atTop (𝓝 0) ∧
      (∀ n, Integrable fun z => ‖fderiv ℝ (s n) z - f' z‖) ∧
      Tendsto (fun n => ∫ z, ‖fderiv ℝ (s n) z - f' z‖) atTop (𝓝 0) := by
  obtain ⟨s, hs, hsL, hu, hd⟩ := h.exists_seq
  have hint := fun n => (h.integral_norm_sub_le hp (hs n) (hsL n) one_pos).1
  refine ⟨s, hs, hsL, hu, hd, hint, Metric.tendsto_atTop.2 fun e he => ?_⟩
  set t := e / 2 / (volume.real L + 1)
  have hv : (0 : ℝ) ≤ volume.real L := measureReal_nonneg
  have ht : 0 < t := by positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hd.const_mul (t ^ (1 - p))) (e / 2) (half_pos he)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := (h.integral_norm_sub_le hp (hs n) (hsL n) ht).2
  have h2 := hN n hn
  rw [mul_zero, dist_zero_right, Real.norm_eq_abs, abs_lt] at h2
  rw [dist_zero_right, Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  have h3 : t * volume.real L ≤ e / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  linarith [h2.2]

omit [CompleteSpace F] in
/-- The weak derivative identity. -/
theorem integral_smul_eq (h : IsApproximable p f f' L) (hp : 1 ≤ p) {ψ : ℂ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (v : ℂ) :
    ∫ z, ψ z • f' z v = -∫ z, fderiv ℝ ψ z v • f z := by
  obtain ⟨s, hs, hsL, hu, -, hint, hd⟩ := h.exists_seq_tendsto_mean hp
  have hψd : Continuous fun z => fderiv ℝ ψ z v :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hψdc : HasCompactSupport fun z => fderiv ℝ ψ z v := hψc.fderiv_apply (𝕜 := ℝ) v
  obtain ⟨a, ha⟩ := hψc.exists_bound_of_continuous hψ.continuous
  have i1 : Integrable fun z => ψ z • f' z v := by
    have h0 := ((h.integrable_deriv hp).apply_continuousLinearMap v).bdd_smul (C := a)
      hψ.continuous.aestronglyMeasurable (.of_forall ha)
    exact h0
  have i2 : ∀ {g : ℂ → F}, Continuous g → Integrable fun z => fderiv ℝ ψ z v • g z := fun hg =>
    (hψd.smul hg).integrable_of_hasCompactSupport hψdc.smul_right
  have hn : ∀ n, ∫ z, ψ z • fderiv ℝ (s n) z v = -∫ z, fderiv ℝ ψ z v • s n z := fun n =>
    integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (i2 (hs n).continuous)
      ((hψ.continuous.smul (((hs n).continuous_fderiv (by simp)).clm_apply continuous_const))
        |>.integrable_of_hasCompactSupport hψc.smul_right)
      ((hψ.continuous.smul (hs n).continuous).integrable_of_hasCompactSupport hψc.smul_right)
      (fun z _ => hψ.differentiable (by simp) z) (fun z _ => (hs n).differentiable (by simp) z)
  have l1 : Tendsto (fun n => ∫ z, ψ z • fderiv ℝ (s n) z v) atTop
      (𝓝 (∫ z, ψ z • f' z v)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
      (by simpa using hd.const_mul (|a| * ‖v‖)))
    have i0 : Integrable fun z => ψ z • fderiv ℝ (s n) z v :=
      (hψ.continuous.smul (((hs n).continuous_fderiv (by simp)).clm_apply
        continuous_const)).integrable_of_hasCompactSupport hψc.smul_right
    rw [← integral_sub i0 i1, ← integral_const_mul]
    refine norm_integral_le_of_norm_le ((hint n).const_mul _) (.of_forall fun z => ?_)
    rw [← smul_sub, ← sub_apply, norm_smul, mul_assoc]
    refine mul_le_mul ((ha z).trans (le_abs_self a)) ?_ (norm_nonneg _) (abs_nonneg _)
    rw [mul_comm]
    exact ContinuousLinearMap.le_opNorm _ _
  have l2 : Tendsto (fun n => ∫ z, fderiv ℝ ψ z v • s n z) atTop
      (𝓝 (∫ z, fderiv ℝ ψ z v • f z)) := by
    have iψ : Integrable fun z => |fderiv ℝ ψ z v| :=
      (hψd.integrable_of_hasCompactSupport hψdc).norm
    refine Metric.tendsto_atTop.2 fun e he => ?_
    set I := ∫ z, |fderiv ℝ ψ z v|
    have hI : 0 ≤ I := integral_nonneg fun _ => abs_nonneg _
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
      (Metric.tendstoUniformly_iff.1 hu (e / (I + 1)) (by positivity))
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm, ← integral_sub (i2 (hs n).continuous) (i2 h.continuous)]
    refine lt_of_le_of_lt (norm_integral_le_of_norm_le (iψ.const_mul (e / (I + 1)))
      (.of_forall fun z => ?_)) ?_
    · rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_comm, ← dist_eq_norm, dist_comm]
      exact mul_le_mul_of_nonneg_right (hN n hn z).le (abs_nonneg _)
    · rw [integral_const_mul, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
  exact tendsto_nhds_unique l1 (l2.neg.congr fun n => (hn n).symm)

/-- The weighted squares of the increments are bounded by the square of the translation. -/
theorem integral_weight_diff_le {m : ℝ} (h : IsApproximable (2 + m) f f' L) (hm : 0 ≤ m)
    {M : ℂ → ℝ} (hM : ∀ z, 1 ≤ M z) (hMm : AEStronglyMeasurable M volume) {L' : Set ℂ}
    (hMi : IntegrableOn (fun z => M z ^ (2 + m)) L') (s : ℂ) :
    ∫ z in L', M z ^ m * ‖f (z + s) - f z‖ ^ 2 ≤ ‖s‖ ^ 2 *
      ((∫ z in L', M z ^ (2 + m)) + 2 ^ (2 + m) * ∫ z, ‖f' z‖ ^ (2 + m)) := by
  have hp : 1 ≤ 2 + m := by linarith
  have hp0 : 0 < 2 + m := by linarith
  obtain ⟨g, hg, hgL, hu, hd, -, -⟩ := h.exists_seq_tendsto_mean hp
  have hgc : ∀ n, HasCompactSupport (g n) := fun n =>
    h.isCompact.of_isClosed_subset (isClosed_tsupport _) (hgL n)
  have hM0 : ∀ z, 0 < M z := fun z => zero_lt_one.trans_le (hM z)
  have hMmi : IntegrableOn (fun z => M z ^ m) L' := by
    refine hMi.mono' ((Real.continuous_rpow_const hm).comp_aestronglyMeasurable hMm).restrict
      (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hM0 z).le m)]
    exact Real.rpow_le_rpow_of_exponent_le (hM z) (by linarith)
  have hiC : ∀ {a : ℂ → F}, Continuous a → HasCompactSupport a →
      IntegrableOn (fun z => M z ^ m * ‖a (z + s) - a z‖ ^ 2) L' := fun ha hac => by
    obtain ⟨C, hC⟩ := hac.exists_bound_of_continuous ha
    refine (hMmi.mul_const ((C + C) ^ 2)).mono'
      (((Real.continuous_rpow_const hm).comp_aestronglyMeasurable hMm).mul
        (((ha.comp (continuous_add_const s)).sub ha).norm.pow 2).aestronglyMeasurable).restrict
      (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (hM0 z).le m) (sq_nonneg _))]
    gcongr
    · exact Real.rpow_nonneg (hM0 z).le m
    · exact (norm_sub_le _ _).trans (add_le_add (hC _) (hC _))
  -- the smooth case
  have key : ∀ n, ∫ z in L', M z ^ m * ‖g n (z + s) - g n z‖ ^ 2 ≤
      ‖s‖ ^ 2 * ((∫ z in L', M z ^ (2 + m)) + ∫ z, ‖fderiv ℝ (g n) z‖ ^ (2 + m)) := by
    intro n
    have hg1 : ContDiff ℝ 1 (g n) := (hg n).of_le (by simp)
    have hD : Continuous fun z => ‖fderiv ℝ (g n) z‖ := (hg1.continuous_fderiv one_ne_zero).norm
    have hDp : Continuous fun z => ‖fderiv ℝ (g n) z‖ ^ (2 + m) :=
      hD.rpow_const fun _ => Or.inr hp0.le
    have hDc : HasCompactSupport fun z => ‖fderiv ℝ (g n) z‖ ^ (2 + m) :=
      ((hgc n).fderiv ℝ).comp_left (g := fun w : ℂ →L[ℝ] F => ‖w‖ ^ (2 + m)) (by simp [hp0.ne'])
    obtain ⟨hJi, hJ⟩ := integral_intervalIntegral_translate hDp hDc s
    have hJ0 : ∀ z, 0 ≤ ∫ t in (0 : ℝ)..1, ‖fderiv ℝ (g n) (z + t • s)‖ ^ (2 + m) := fun z =>
      intervalIntegral.integral_nonneg zero_le_one fun t _ => Real.rpow_nonneg (norm_nonneg _) _
    have pt : ∀ z, M z ^ m * ‖g n (z + s) - g n z‖ ^ 2 ≤ ‖s‖ ^ 2 *
        (M z ^ (2 + m) + ∫ t in (0 : ℝ)..1, ‖fderiv ℝ (g n) (z + t • s)‖ ^ (2 + m)) := by
      intro z
      have hc : Continuous fun t : ℝ => ‖fderiv ℝ (g n) (z + t • s)‖ := hD.comp (by fun_prop)
      have h1 : ‖g n (z + s) - g n z‖ ≤ ‖s‖ * ∫ t in (0 : ℝ)..1, ‖fderiv ℝ (g n) (z + t • s)‖ := by
        rw [sub_eq_intervalIntegral hg1, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
          (.of_forall fun t _ => ?_) ((hc.const_mul _).intervalIntegrable _ _)
        rw [mul_comm]
        exact ContinuousLinearMap.le_opNorm _ _
      have hMm0 : 0 ≤ M z ^ m := Real.rpow_nonneg (hM0 z).le m
      calc M z ^ m * ‖g n (z + s) - g n z‖ ^ 2
          ≤ M z ^ m * (‖s‖ * ∫ t in (0 : ℝ)..1, ‖fderiv ℝ (g n) (z + t • s)‖) ^ 2 := by gcongr
        _ = ‖s‖ ^ 2 * (M z ^ m * (∫ t in (0 : ℝ)..1, ‖fderiv ℝ (g n) (z + t • s)‖) ^ 2) := by
          ring
        _ ≤ ‖s‖ ^ 2 * (M z ^ m *
            ∫ t in (0 : ℝ)..1, ‖fderiv ℝ (g n) (z + t • s)‖ ^ 2) := by
          gcongr
          exact sq_intervalIntegral_le hc
        _ = ‖s‖ ^ 2 * ∫ t in (0 : ℝ)..1, M z ^ m * ‖fderiv ℝ (g n) (z + t • s)‖ ^ 2 := by
          rw [intervalIntegral.integral_const_mul]
        _ ≤ ‖s‖ ^ 2 * ∫ t in (0 : ℝ)..1,
            (M z ^ (2 + m) + ‖fderiv ℝ (g n) (z + t • s)‖ ^ (2 + m)) := by
          gcongr
          refine intervalIntegral.integral_mono_on zero_le_one
            ((continuous_const.mul (hc.pow 2)).intervalIntegrable _ _)
            ((continuous_const.add (hc.rpow_const fun _ => Or.inr hp0.le)).intervalIntegrable _ _)
            fun t _ => rpow_mul_sq_le (hM0 z) (norm_nonneg _) hm
        _ = _ := by
          rw [intervalIntegral.integral_add intervalIntegrable_const
            ((hc.rpow_const fun _ => Or.inr hp0.le).intervalIntegrable _ _)]
          simp
    refine (integral_mono (hiC (hg n).continuous (hgc n))
      ((hMi.add hJi.integrableOn).const_mul _) pt).trans ?_
    simp only [Pi.add_apply]
    rw [integral_const_mul, integral_add hMi hJi.integrableOn]
    gcongr
    exact (setIntegral_le_integral hJi (.of_forall hJ0)).trans_eq hJ
  -- the limit
  have hlim : Tendsto (fun n => ∫ z in L', M z ^ m * ‖g n (z + s) - g n z‖ ^ 2) atTop
      (𝓝 (∫ z in L', M z ^ m * ‖f (z + s) - f z‖ ^ 2)) := by
    obtain ⟨C, -, hCf, hCg⟩ := h.exists_bound hu
    refine tendsto_integral_filter_of_dominated_convergence
      (fun z => M z ^ m * (C + C) ^ 2)
      (.of_forall fun n => (hiC (hg n).continuous (hgc n)).aestronglyMeasurable) ?_
      (hMmi.mul_const _) (.of_forall fun z => ?_)
    · filter_upwards [hCg] with n hn
      refine .of_forall fun z => ?_
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (hM0 z).le m) (sq_nonneg _))]
      gcongr
      · exact Real.rpow_nonneg (hM0 z).le m
      · exact (norm_sub_le _ _).trans (add_le_add (hn _) (hn _))
    · exact (((hu.tendsto_at _).sub (hu.tendsto_at _)).norm.pow 2).const_mul _
  have hev : ∀ᶠ n in atTop, ∫ z, ‖fderiv ℝ (g n) z‖ ^ (2 + m) ≤
      2 ^ (2 + m) * ((∫ z, ‖fderiv ℝ (g n) z - f' z‖ ^ (2 + m)) + ∫ z, ‖f' z‖ ^ (2 + m)) := by
    refine .of_forall fun n => ?_
    have hi := h.integrable_sub hp0 (hg n) (hgc n)
    rw [← integral_add hi h.integrable, ← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _)
      ((hi.add h.integrable).const_mul _) (.of_forall fun z => ?_)
    exact (Real.rpow_le_rpow (norm_nonneg _) (norm_le_norm_sub_add _ (f' z)) hp0.le).trans
      (add_rpow_le_two_rpow (norm_nonneg _) (norm_nonneg _) hp0.le)
  have hR : Tendsto (fun n => ‖s‖ ^ 2 * ((∫ z in L', M z ^ (2 + m)) +
      2 ^ (2 + m) * ((∫ z, ‖fderiv ℝ (g n) z - f' z‖ ^ (2 + m)) + ∫ z, ‖f' z‖ ^ (2 + m))))
      atTop (𝓝 (‖s‖ ^ 2 * ((∫ z in L', M z ^ (2 + m)) +
        2 ^ (2 + m) * ∫ z, ‖f' z‖ ^ (2 + m)))) := by
    simpa using ((((hd.add_const (∫ z, ‖f' z‖ ^ (2 + m))).const_mul ((2 : ℝ) ^ (2 + m))).const_add
      (∫ z in L', M z ^ (2 + m))).const_mul (‖s‖ ^ 2))
  refine le_of_tendsto_of_tendsto hlim hR ?_
  filter_upwards [hev] with n hn
  exact (key n).trans (by gcongr)

/-- The difference quotients converge to the derivative in the mean. -/
theorem tendsto_integral_norm_diffQuotient_sub (h : IsApproximable p f f' L) (hp : 1 ≤ p) (e : ℂ) :
    Tendsto (fun r : ℝ => ∫ z, ‖r⁻¹ • (f (z + r • e) - f z) - f' z e‖) (𝓝[≠] 0) (𝓝 0) := by
  obtain ⟨g, hg, hgL, hu, -, hint, hd⟩ := h.exists_seq_tendsto_mean hp
  have hgc : ∀ n, HasCompactSupport (g n) := fun n =>
    h.isCompact.of_isClosed_subset (isClosed_tsupport _) (hgL n)
  have hfi : Integrable fun z => f' z e := (h.integrable_deriv hp).apply_continuousLinearMap e
  set q : (ℂ → F) → ℝ → ℂ → F := fun a r z => r⁻¹ • (a (z + r • e) - a z)
  have hq : ∀ {a : ℂ → F}, Continuous a → HasCompactSupport a → ∀ r, Integrable (q a r) volume :=
    fun ha hac r => by
    have h1 := 
      (ha.integrable_of_hasCompactSupport (μ := volume) hac).comp_add_right (r • e)
    exact (h1.sub (ha.integrable_of_hasCompactSupport hac)).smul r⁻¹
  -- two smooth maps
  have two : ∀ n k, ∀ r : ℝ, ∫ z, ‖q (g k) r z - q (g n) r z‖ ≤
      ‖e‖ * ((∫ z, ‖fderiv ℝ (g k) z - f' z‖) + ∫ z, ‖fderiv ℝ (g n) z - f' z‖) := by
    intro n k r
    rcases eq_or_ne r 0 with rfl | hr
    · simp [q]
      positivity
    set a := fun z => g k z - g n z
    have ha : ContDiff ℝ 1 a := ((hg k).sub (hg n)).of_le (by simp)
    have hac : HasCompactSupport a := (hgc k).sub (hgc n)
    have hD : Continuous fun z => ‖fderiv ℝ a z‖ := (ha.continuous_fderiv one_ne_zero).norm
    obtain ⟨hJi, hJ⟩ := integral_intervalIntegral_translate hD (hac.fderiv ℝ).norm (r • e)
    calc ∫ z, ‖q (g k) r z - q (g n) r z‖
        ≤ ∫ z, ‖e‖ * ∫ t in (0 : ℝ)..1, ‖fderiv ℝ a (z + t • r • e)‖ := by
          refine integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) (hJi.const_mul _)
            (.of_forall fun z => ?_)
          have e1 : q (g k) r z - q (g n) r z = r⁻¹ • (a (z + r • e) - a z) := by
            simp only [q, a, ← smul_sub]; congr 1; abel
          beta_reduce
          rw [e1, sub_eq_intervalIntegral ha, norm_smul, ← intervalIntegral.integral_const_mul]
          refine (mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_of_norm_le
            zero_le_one (g := fun t => ‖r‖ * ‖e‖ * ‖fderiv ℝ a (z + t • r • e)‖)
            (.of_forall fun t _ => ?_) (Continuous.intervalIntegrable (by fun_prop) _ _))
            (norm_nonneg _)).trans (le_of_eq ?_)
          · rw [← norm_smul, mul_comm]
            exact ContinuousLinearMap.le_opNorm _ _
          · rw [← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun t _ => ?_
            rw [norm_inv, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.2 hr), one_mul]
      _ = ‖e‖ * ∫ z, ‖fderiv ℝ a z‖ := by rw [integral_const_mul, hJ]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          rw [← integral_add (hint k) (hint n)]
          refine integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
            ((hint k).add (hint n)) (.of_forall fun z => ?_)
          simp only [a, fderiv_fun_sub ((hg k).differentiable (by simp) z)
            ((hg n).differentiable (by simp) z)]
          refine (norm_sub_le_norm_sub_add_norm_sub _ (f' z) _).trans (le_of_eq ?_)
          rw [norm_sub_rev (f' z)]
  -- the map against one smooth map
  have one : ∀ n, ∀ r : ℝ, ∫ z, ‖q f r z - q (g n) r z‖ ≤
      ‖e‖ * ∫ z, ‖fderiv ℝ (g n) z - f' z‖ := by
    intro n r
    have hl : Tendsto (fun k => ∫ z, ‖q (g k) r z - q (g n) r z‖) atTop
        (𝓝 (∫ z, ‖q f r z - q (g n) r z‖)) := by
      obtain ⟨C, hC0, hCf, hCg⟩ := h.exists_bound hu
      refine tendsto_integral_filter_of_dominated_convergence
        (fun z => |r⁻¹| * (((fun z => z + r • e) ⁻¹' L).indicator (fun _ => C) z +
          L.indicator (fun _ => C) z) + ‖q (g n) r z‖)
        (.of_forall fun k => ((hq (hg k).continuous (hgc k) r).sub
          (hq (hg n).continuous (hgc n) r)).norm.aestronglyMeasurable) ?_ ?_
        (.of_forall fun z => ((((hu.tendsto_at _).sub (hu.tendsto_at _)).const_smul _).sub_const
          _).norm)
      · filter_upwards [hCg] with k hk
        refine .of_forall fun z => ?_
        rw [norm_norm]
        refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
        simp only [q, norm_smul, Real.norm_eq_abs]
        gcongr
        refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
        · by_cases hz : z + r • e ∈ L
          · rw [indicator_of_mem (show z ∈ (fun z => z + r • e) ⁻¹' L from hz)]; exact hk _
          · rw [image_eq_zero_of_notMem_tsupport fun hm => hz (hgL k hm), norm_zero]
            exact indicator_nonneg (fun _ _ => hC0) _
        · by_cases hz : z ∈ L
          · rw [indicator_of_mem hz]; exact hk _
          · rw [image_eq_zero_of_notMem_tsupport fun hm => hz (hgL k hm), norm_zero]
            exact indicator_nonneg (fun _ _ => hC0) _
      · have hL' := ((Homeomorph.addRight (r • e)).isCompact_preimage).2 h.isCompact
        exact ((((integrable_indicator_iff hL'.measurableSet).2
          (integrableOn_const hL'.measure_lt_top.ne)).add
          ((integrable_indicator_iff h.isCompact.measurableSet).2
            (integrableOn_const h.isCompact.measure_lt_top.ne))).const_mul _).add
          (hq (hg n).continuous (hgc n) r).norm
    refine le_of_tendsto_of_tendsto' hl ?_ fun k => two n k r
    simpa using (hd.add_const (∫ z, ‖fderiv ℝ (g n) z - f' z‖)).const_mul ‖e‖
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨n, hn⟩ := ((hd.const_mul (2 * ‖e‖)).eventually_lt_const
    (show 2 * ‖e‖ * 0 < ε / 2 by linarith)).exists
  -- the smooth map
  have hsmooth : Tendsto (fun r : ℝ => ∫ z, ‖q (g n) r z - fderiv ℝ (g n) z e‖) (𝓝[≠] 0) (𝓝 0) := by
    have hK := (hgc n).isCompact.cthickening (r := ‖e‖)
    obtain ⟨C, hC⟩ := ((hgc n).fderiv ℝ).exists_bound_of_continuous
      ((hg n).continuous_fderiv (by simp))
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
    suffices Tendsto (fun r : ℝ => ∫ z, ‖q (g n) r z - fderiv ℝ (g n) z e‖) (𝓝[≠] 0)
        (𝓝 (∫ _z : ℂ, (0 : ℝ))) by simpa using this
    refine tendsto_integral_filter_of_dominated_convergence
      ((cthickening ‖e‖ (tsupport (g n))).indicator fun _ => C * ‖e‖ + C * ‖e‖)
      (.of_forall fun r => ((hq (hg n).continuous (hgc n) r).sub
        ((((hg n).continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
          ((hgc n).fderiv_apply (𝕜 := ℝ) e))).norm.aestronglyMeasurable) ?_
      ((integrable_indicator_iff hK.measurableSet).2 (integrableOn_const hK.measure_lt_top.ne))
      (.of_forall fun z => ?_)
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds (0 : ℝ) one_pos)] with r hr
      rw [mem_closedBall_zero_iff] at hr
      refine .of_forall fun z => ?_
      rw [norm_norm]
      by_cases hz : z ∈ cthickening ‖e‖ (tsupport (g n))
      · rw [indicator_of_mem hz]
        refine (norm_sub_le _ _).trans (add_le_add ?_ ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hC z) (norm_nonneg _))))
        rcases eq_or_ne r 0 with rfl | hr0
        · simp [q]; positivity
        simp only [q, norm_smul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 hr0)]
        have h1 := convex_univ.norm_image_sub_le_of_norm_fderiv_le
          (fun x _ => (hg n).differentiable (by simp) x) (fun x _ => hC x) (mem_univ z)
          (mem_univ (z + r • e))
        refine h1.trans (le_of_eq ?_)
        rw [add_sub_cancel_left, norm_smul]
        ring
      · rw [indicator_of_notMem hz]
        have h1 : g n (z + r • e) = 0 := image_eq_zero_of_notMem_tsupport fun hm => hz
          (mem_cthickening_of_dist_le z (z + r • e) _ _ hm (by
            rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul]
            exact mul_le_of_le_one_left (norm_nonneg _) hr))
        have h2 : z ∉ tsupport (g n) := fun hm => hz (self_subset_cthickening _ hm)
        simp [q, h1, image_eq_zero_of_notMem_tsupport h2, fderiv_of_notMem_tsupport ℝ h2,
          -Complex.real_smul]
    · have hd0 : HasDerivAt (fun r : ℝ => g n (z + r • e)) (fderiv ℝ (g n) z e) 0 := by
        have h1 : HasDerivAt (fun r : ℝ => z + r • e) e 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add z
        exact HasFDerivAt.comp_hasDerivAt (0 : ℝ)
          (by simpa using ((hg n).differentiable (by simp) z).hasFDerivAt) h1
      simpa [q] using tendsto_zero_iff_norm_tendsto_zero.1
        (tendsto_sub_nhds_zero_iff.2 hd0.tendsto_slope_zero)
  filter_upwards [hsmooth.eventually_lt_const (half_pos hε)] with r hr
  rw [dist_zero_right, Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  have hgi : Integrable fun z => fderiv ℝ (g n) z e :=
    (((hg n).continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      ((hgc n).fderiv_apply (𝕜 := ℝ) e)
  have i1 : Integrable fun z => ‖q f r z - q (g n) r z‖ :=
    ((hq h.continuous h.hasCompactSupport r).sub (hq (hg n).continuous (hgc n) r)).norm
  have i2 : Integrable fun z => ‖q (g n) r z - fderiv ℝ (g n) z e‖ :=
    ((hq (hg n).continuous (hgc n) r).sub hgi).norm
  have i3 : Integrable fun z => ‖fderiv ℝ (g n) z e - f' z e‖ := (hgi.sub hfi).norm
  have i12 : Integrable fun z => ‖q f r z - q (g n) r z‖ + ‖q (g n) r z - fderiv ℝ (g n) z e‖ :=
    i1.add i2
  calc ∫ z, ‖r⁻¹ • (f (z + r • e) - f z) - f' z e‖
      ≤ ∫ z, (‖q f r z - q (g n) r z‖ + ‖q (g n) r z - fderiv ℝ (g n) z e‖ +
          ‖fderiv ℝ (g n) z e - f' z e‖) := by
        refine integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) (i12.add i3)
          (.of_forall fun z => ?_)
        exact (norm_sub_le_norm_sub_add_norm_sub _ (q (g n) r z) _).trans ((add_le_add le_rfl
          (norm_sub_le_norm_sub_add_norm_sub _ (fderiv ℝ (g n) z e) _)).trans
            (add_assoc _ _ _).ge)
    _ = (∫ z, ‖q f r z - q (g n) r z‖) + (∫ z, ‖q (g n) r z - fderiv ℝ (g n) z e‖) +
          ∫ z, ‖fderiv ℝ (g n) z e - f' z e‖ := by
        rw [integral_add i12 i3, integral_add i1 i2]
    _ < ε := by
        have h1 := one n r
        have h2 : ∫ z, ‖fderiv ℝ (g n) z e - f' z e‖ ≤
            ‖e‖ * ∫ z, ‖fderiv ℝ (g n) z - f' z‖ := by
          rw [← integral_const_mul]
          refine integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) ((hint n).const_mul _)
            (.of_forall fun z => ?_)
          beta_reduce
          rw [mul_comm]
          exact (fderiv ℝ (g n) z - f' z).le_opNorm e
        linarith

end IsApproximable

end Riemannian.Width
