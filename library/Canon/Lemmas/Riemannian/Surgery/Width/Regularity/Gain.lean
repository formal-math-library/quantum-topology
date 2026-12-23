/-
Smooth approximation in the square of second derivatives of weak solutions in the plane.
-/
import Canon.Lemmas.Riemannian.Surgery.Width.Regularity.SecondDerivative

/-!
# Smooth approximations with converging second derivatives

Where the oscillation is small, mollifications of a weak solution have first derivatives converging
in the fourth power and second derivatives bounded in the square; convex combinations of them have
second derivatives converging in the square.

## Main results

* `Riemannian.Width.exists_smooth_approximation`: the approximation on a disc.
* `Riemannian.Width.exists_smooth_approximation_nhds`: the approximation near every point.
-/

open Complex MeasureTheory Filter Set Metric
open scoped ContDiff Topology ENNReal Convolution

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian.Width

/-- Mollifiers of radius less than `r`, shrinking to the origin. -/
def mollifier {r : ℝ} (hr : 0 < r) (n : ℕ) : ContDiffBump (0 : ℂ) :=
  ⟨r / (2 * ((n : ℝ) + 2)), r / ((n : ℝ) + 2), by positivity,
    div_lt_div_of_pos_left hr (by positivity) (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])⟩

/-- The radii are at most `r`. -/
theorem mollifier_rOut_le {r : ℝ} (hr : 0 < r) (n : ℕ) : (mollifier hr n).rOut ≤ r :=
  (div_le_iff₀ (by positivity)).2 (by nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])

/-- The radii shrink. -/
theorem tendsto_mollifier_rOut {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n => (mollifier hr n).rOut) atTop (𝓝 0) :=
  (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))).const_div_atTop r

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {S : Set ℂ} {K : Set E} {m c C : ℝ}
  {A : ℂ → E → (ℂ →L[ℝ] E) → (ℂ →L[ℝ] E) →L[ℝ] ℝ}
  {B : ℂ → E → (ℂ →L[ℝ] E) → E →L[ℝ] ℝ}
  {u : ℂ → E} {P : ℂ → ℂ →L[ℝ] E} {Lu : Set ℂ} {p : ℝ}

omit [CompleteSpace E] in
/-- The derivative of a mollification is the mollification of the derivative. -/
theorem IsApproximable.fderiv_mollify (hu : IsApproximable p u P Lu) (hp : 1 ≤ p)
    (φ : ContDiffBump (0 : ℂ)) (z : ℂ) :
    fderiv ℝ (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) z =
      (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] P) z := by
  ext1 v
  rw [FloerAnalysis.LP.fderiv_convolution_eq_convolution_of_weak hu.continuous.locallyIntegrable
    (fun ψ h1 h2 => hu.integral_smul_eq hp h1 h2 v) φ.contDiff_normed φ.hasCompactSupport_normed z,
    convolution_def, convolution_def, ContinuousLinearMap.integral_apply]
  · simp
  · exact φ.hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
      φ.continuous_normed (hu.integrable_deriv hp).locallyIntegrable z

/-- The fourth power of the derivative is integrable where the increments are bounded. -/
theorem integrableOn_pow_four (hu : IsApproximable p u P Lu) (hp : 1 ≤ p) {z₀ : ℂ} {r C' : ℝ}
    (hr : 0 < r)
    (hinc : ∀ s : ℂ, ‖s‖ ≤ r →
      IntegrableOn (fun z => (1 + ‖P z‖) ^ 2 * ‖u (z + s) - u z‖ ^ 2) (ball z₀ (2 * r)) ∧
      ∫ z in ball z₀ (2 * r), (1 + ‖P z‖) ^ 2 * ‖u (z + s) - u z‖ ^ 2 ≤ C' * ‖s‖ ^ 2) :
    IntegrableOn (fun z => ‖P z‖ ^ 4) (ball z₀ (2 * r)) := by
  have key : ∀ e : ℂ, ‖e‖ = 1 →
      IntegrableOn (fun z => (1 + ‖P z‖) ^ 2 * ‖P z e‖ ^ 2) (ball z₀ (2 * r)) := by
    intro e he
    obtain ⟨s, hs0, hsr, hs⟩ : ∃ s : ℕ → ℝ, (∀ k, s k ≠ 0) ∧ (∀ k, |s k| ≤ r) ∧
        Tendsto s atTop (𝓝[≠] 0) := by
      refine ⟨fun k => r / ((k : ℝ) + 1), fun k => by positivity, fun k => ?_,
        tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun k => ?_⟩⟩
      · rw [abs_of_pos (by positivity)]
        exact div_le_self hr.le (by linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)])
      · exact (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))).const_div_atTop r
      · exact (by positivity : r / ((k : ℝ) + 1) ≠ 0)
    have hmeas : AEStronglyMeasurable (fun z => P z e) volume :=
      ((hu.integrable_deriv hp).apply_continuousLinearMap e).1
    have hq : ∀ k, Integrable (fun z => (s k)⁻¹ • (u (z + s k • e) - u z) - P z e) := fun k => by
      have h0 := hu.continuous.integrable_of_hasCompactSupport (μ := volume) hu.hasCompactSupport
      exact (((h0.comp_add_right (s k • e)).sub h0).smul _).sub
        ((hu.integrable_deriv hp).apply_continuousLinearMap e)
    have hL1 := (hu.tendsto_integral_norm_diffQuotient_sub hp e).comp hs
    have hmeasure : TendstoInMeasure volume (fun k z => (s k)⁻¹ • (u (z + s k • e) - u z))
        atTop (fun z => P z e) := by
      refine tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero (fun k => ?_) hmeas ?_
      · exact (((hu.continuous.comp (continuous_add_const _)).sub hu.continuous).const_smul
          (s k)⁻¹).aestronglyMeasurable
      · refine ENNReal.tendsto_toReal_iff (fun k => ?_) ENNReal.zero_ne_top |>.1 ?_
        · exact (memLp_one_iff_integrable.2 (hq k)).2.ne
        · refine hL1.congr fun k => ?_
          rw [eLpNorm_one_eq_lintegral_enorm]
          exact integral_norm_eq_lintegral_enorm (hq k).1
    obtain ⟨ns, hns, hae⟩ := hmeasure.exists_seq_tendsto_ae
    have hb : ∀ k, IntegrableOn (fun z => (1 + ‖P z‖) ^ 2 *
        ‖(s k)⁻¹ • (u (z + s k • e) - u z)‖ ^ 2) (ball z₀ (2 * r)) ∧
        ∫ z in ball z₀ (2 * r), (1 + ‖P z‖) ^ 2 * ‖(s k)⁻¹ • (u (z + s k • e) - u z)‖ ^ 2 ≤ C' := by
      intro k
      have hn : ‖s k • e‖ = |s k| := by rw [norm_smul, he, mul_one, Real.norm_eq_abs]
      obtain ⟨h1, h2⟩ := hinc _ (hn.le.trans (hsr k))
      have e1 : ∀ z, (1 + ‖P z‖) ^ 2 * ‖(s k)⁻¹ • (u (z + s k • e) - u z)‖ ^ 2 =
          (s k ^ 2)⁻¹ * ((1 + ‖P z‖) ^ 2 * ‖u (z + s k • e) - u z‖ ^ 2) := fun z => by
        rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow]; ring
      simp only [e1]
      refine ⟨h1.const_mul _, ?_⟩
      rw [integral_const_mul, inv_mul_le_iff₀ (pow_two_pos_of_ne_zero (hs0 k))]
      rw [hn, sq_abs] at h2
      linarith
    exact (integrable_and_integral_le_of_tendsto (fun k => (hb (ns k)).1)
      (fun k z => mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (fun z => mul_nonneg (sq_nonneg _) (sq_nonneg _))
      ((((hu.measurable.norm.const_add 1).pow 2).mul (hmeas.norm.pow 2)).restrict)
      (fun k => (hb (ns k)).2)
      ((ae_restrict_of_ae hae).mono fun z hz => (hz.norm.pow 2).const_mul _)).1
  refine (((key 1 norm_one).add (key I Complex.norm_I)).const_mul 2).mono'
    (hu.measurable.norm.pow 4).restrict (.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h := norm_le_add_norm_apply (P z)
  calc ‖P z‖ ^ 4 = ‖P z‖ ^ 2 * ‖P z‖ ^ 2 := by ring
    _ ≤ (1 + ‖P z‖) ^ 2 * (2 * (‖P z 1‖ ^ 2 + ‖P z I‖ ^ 2)) := by
        refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2)
          ((pow_le_pow_left₀ (norm_nonneg _) h 2).trans add_sq_le) (sq_nonneg _) (sq_nonneg _)
    _ = _ := by simp only [Pi.add_apply]; ring

/-- The mollified derivatives converge in the fourth power inside. -/
theorem tendsto_pow_four (hu : IsApproximable p u P Lu) (hp : 1 ≤ p) {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (h4 : IntegrableOn (fun z => ‖P z‖ ^ 4) (ball z₀ (2 * r))) :
    (∀ n, IntegrableOn (fun z => ‖fderiv ℝ ((mollifier hr n).normed volume
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) z - P z‖ ^ 4) (ball z₀ r)) ∧
      Tendsto (fun n => ∫ z in ball z₀ r, ‖fderiv ℝ ((mollifier hr n).normed volume
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) z - P z‖ ^ 4) atTop (𝓝 0) := by
  set g := (ball z₀ (2 * r)).indicator P
  have hg : MemLp g 4 volume := by
    refine (memLp_indicator_iff_restrict measurableSet_ball).2
      ((integrable_norm_rpow_iff hu.measurable.restrict (by norm_num) (by norm_num)).1 ?_)
    have h4' : Integrable (fun z => ‖P z‖ ^ 4) (volume.restrict (ball z₀ (2 * r))) := h4
    simpa [show (4 : ℝ≥0∞).toReal = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using h4'
  have hmem : ∀ n, MemLp (((mollifier hr n).normed volume
      ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) - g) 4 volume := fun n => by
    refine MemLp.sub ⟨?_, ?_⟩ hg
    · exact ((mollifier hr n).hasCompactSupport_normed.contDiff_convolution_left _
        ((mollifier hr n).contDiff_normed (n := 1))
        (hg.locallyIntegrable (by norm_num))).continuous.aestronglyMeasurable
    · exact (FloerAnalysis.LP.eLpNorm_convolution_le_of_integral_eq_one (by norm_num) (by simp)
        hg.1 (mollifier hr n).continuous_normed (mollifier hr n).hasCompactSupport_normed
        (mollifier hr n).nonneg_normed (mollifier hr n).integral_normed).trans_lt hg.2
  have heq : ∀ n, ∀ z ∈ ball z₀ r, fderiv ℝ ((mollifier hr n).normed volume
      ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) z - P z =
      (((mollifier hr n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) - g) z := by
    intro n z hz
    have hz2 : z ∈ ball z₀ (2 * r) := ball_subset_ball (by linarith) hz
    rw [hu.fderiv_mollify hp, Pi.sub_apply, show g z = P z from indicator_of_mem hz2 _]
    congr 1
    simp only [convolution_def]
    refine integral_congr_ae (.of_forall fun t => ?_)
    by_cases ht : t ∈ ball (0 : ℂ) (mollifier hr n).rOut
    · have : z - t ∈ ball z₀ (2 * r) := by
        rw [mem_ball] at hz ⊢
        rw [mem_ball_zero_iff] at ht
        calc dist (z - t) z₀ ≤ dist (z - t) z + dist z z₀ := dist_triangle _ _ _
          _ < r + r := add_lt_add_of_le_of_lt (by
              simpa [dist_eq_norm] using ht.le.trans (mollifier_rOut_le hr n)) hz
          _ = 2 * r := by ring
      simp [g, this]
    · have : (mollifier hr n).normed volume t = 0 := by
        rw [← Function.notMem_support, (mollifier hr n).support_normed_eq]
        exact ht
      simp [this]
  have hi : ∀ n, Integrable fun z => ‖(((mollifier hr n).normed volume
      ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) - g) z‖ ^ 4 := fun n => by
    simpa using (integrable_norm_rpow_iff (hmem n).1 (by norm_num) (by norm_num)).2 (hmem n)
  refine ⟨fun n => ((hi n).integrableOn.congr_fun (fun z hz => by rw [heq n z hz]) measurableSet_ball), ?_⟩
  have hlim := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (FloerAnalysis.LP.tendsto_eLpNorm_normed_convolution_sub (tendsto_mollifier_rOut hr)
      (by norm_num) (by simp) hg)
  have hlim' := hlim.pow 4
  rw [ENNReal.toReal_zero, zero_pow four_ne_zero] at hlim'
  refine squeeze_zero (fun n => setIntegral_nonneg measurableSet_ball fun z _ => by positivity)
    (fun n => ?_) hlim'
  calc ∫ z in ball z₀ r, ‖fderiv ℝ ((mollifier hr n).normed volume
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) z - P z‖ ^ 4
      = ∫ z in ball z₀ r, ‖(((mollifier hr n).normed volume
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) - g) z‖ ^ 4 :=
        setIntegral_congr_fun measurableSet_ball fun z hz => by rw [heq n z hz]
    _ ≤ ∫ z, ‖(((mollifier hr n).normed volume
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) - g) z‖ ^ 4 :=
        setIntegral_le_integral (hi n) (.of_forall fun _ => by positivity)
    _ = _ := by
        rw [Function.comp_apply, MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
          (hmem n), ENNReal.toReal_ofReal (by positivity)]
        simp only [show (4 : ℝ≥0∞).toReal = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact (Real.rpow_inv_natCast_pow (integral_nonneg fun _ => by positivity) four_ne_zero).symm

/-- The second derivatives of the mollifications are bounded in the square inside. -/
theorem integral_sq_fderiv_fderiv_le (hu : IsApproximable p u P Lu) (hp : 1 ≤ p) {z₀ : ℂ}
    {r C' : ℝ} (hr : 0 < r)
    (hinc : ∀ s : ℂ, ‖s‖ ≤ r →
      IntegrableOn (fun z => ‖P (z + s) - P z‖ ^ 2) (ball z₀ (2 * r)) ∧
      ∫ z in ball z₀ (2 * r), ‖P (z + s) - P z‖ ^ 2 ≤ C' * ‖s‖ ^ 2)
    (n : ℕ) {e : ℂ} (he : ‖e‖ = 1) :
    IntegrableOn (fun z => ‖fderiv ℝ (fderiv ℝ ((mollifier hr n).normed volume
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u)) z e‖ ^ 2) (ball z₀ r) ∧
      ∫ z in ball z₀ r, ‖fderiv ℝ (fderiv ℝ ((mollifier hr n).normed volume
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u)) z e‖ ^ 2 ≤ C' := by
  set φ := mollifier hr n
  set w := φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u
  have hw : ContDiff ℝ ∞ w := φ.hasCompactSupport_normed.contDiff_convolution_left _
    φ.contDiff_normed hu.continuous.locallyIntegrable
  have hDw : ContDiff ℝ 1 (fderiv ℝ w) :=
    (hw.fderiv_right (m := ∞) (by simp)).of_le (by simp)
  have hP := hu.integrable_deriv hp
  set s := fun k : ℕ => r / ((k : ℝ) + 1)
  have hs0 : ∀ k, 0 < s k := fun k => by positivity
  have hsr : ∀ k, s k ≤ r := fun k => div_le_self hr.le (by linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)])
  set q := fun k z => (s k)⁻¹ • (fderiv ℝ w (z + s k • e) - fderiv ℝ w z)
  have hqc : ∀ k, Continuous (q k) := fun k =>
    (((hDw.continuous.comp (continuous_add_const (s k • e))).sub hDw.continuous).const_smul
      (s k)⁻¹ :)
  have hqi : ∀ k, IntegrableOn (fun z => ‖q k z‖ ^ 2) (ball z₀ r) := fun k =>
    (((hqc k).norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall z₀ r)).mono_set
      ball_subset_closedBall
  have hqb : ∀ k, ∫ z in ball z₀ r, ‖q k z‖ ^ 2 ≤ C' := by
    intro k
    have hn : ‖s k • e‖ = s k := by rw [norm_smul, he, mul_one, Real.norm_of_nonneg (hs0 k).le]
    obtain ⟨h1, h2⟩ := hinc _ (hn.le.trans (hsr k))
    rw [hn] at h2
    set a := fun z => (s k)⁻¹ • (P (z + s k • e) - P z)
    have hai : Integrable a := (((hP.comp_add_right (s k • e)).sub hP).smul (s k)⁻¹ :)
    have e0 : ∀ z, ‖a z‖ ^ 2 = (s k ^ 2)⁻¹ * ‖P (z + s k • e) - P z‖ ^ 2 := fun z => by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow]
    have hq : ∀ z, q k z = (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] a) z := by
      intro z
      simp only [q, w, hu.fderiv_mollify hp, convolution_def, ContinuousLinearMap.lsmul_apply, a]
      rw [← integral_sub, ← integral_smul]
      · refine integral_congr_ae (.of_forall fun t => ?_)
        simp only [sub_add_eq_add_sub, smul_sub, smul_comm (φ.normed volume t)]
      · exact φ.hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
          φ.continuous_normed hP.locallyIntegrable _
      · exact φ.hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
          φ.continuous_normed hP.locallyIntegrable _
    have hm2 : MemLp a 2 (volume.restrict (ball z₀ (2 * r))) :=
      (memLp_two_iff_integrable_sq_norm hai.1.restrict).2 (by simpa only [e0] using h1.const_mul _)
    calc ∫ z in ball z₀ r, ‖q k z‖ ^ 2
        = ∫ z in ball z₀ r, ‖(φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] a) z‖ ^ 2 :=
          by simp only [hq]
      _ ≤ ∫ z in ball z₀ (2 * r), ‖a z‖ ^ 2 :=
          integral_sq_convolution_le φ measurableSet_ball measurableSet_ball
            (fun x hx y hy => by
              rw [mem_ball] at hx hy ⊢
              linarith [dist_triangle y x z₀, mollifier_rOut_le hr n]) hm2
      _ ≤ C' := by
          simp only [e0]
          rw [integral_const_mul, inv_mul_le_iff₀ (pow_pos (hs0 k) 2)]
          linarith
  refine integrable_and_integral_le_of_tendsto hqi (fun k z => sq_nonneg _) (fun z => sq_nonneg _)
    (((hDw.continuous_fderiv one_ne_zero).clm_apply continuous_const).norm.pow 2).aestronglyMeasurable
    hqb (.of_forall fun z => ?_)
  have h0 : HasDerivAt (fun t : ℝ => fderiv ℝ w (z + t • e)) (fderiv ℝ (fderiv ℝ w) z e) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => z + t • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add z
    exact HasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (by simpa using (hDw.differentiable one_ne_zero z).hasFDerivAt) h1
  have hs : Tendsto s atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2
    ⟨(tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))).const_div_atTop r,
      .of_forall fun k => (hs0 k).ne'⟩
  have := h0.tendsto_slope_zero.comp hs
  simp only [zero_add, zero_smul, add_zero] at this
  exact (this.norm.pow 2).congr fun k => by simp [q, Function.comp]

/-- The square of the norm in `L²`. -/
theorem norm_toLp_two_sq {α V : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup V] {f : α → V} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ z, ‖f z‖ ^ 2 ∂μ := by
  rw [Lp.norm_toLp, MemLp.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top hf,
    ENNReal.toReal_ofReal (by positivity)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ => sq_nonneg _)]
  norm_num

/-- A Cauchy sequence in the mean of squares converges in it. -/
theorem exists_tendsto_integral_sq {α V : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup V] [CompleteSpace V] {f : ℕ → α → V} (hf : ∀ n, MemLp (f n) 2 μ)
    (hc : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ j ≥ N, ∫ z, ‖f n z - f j z‖ ^ 2 ∂μ ≤ ε) :
    ∃ H : α → V, MemLp H 2 μ ∧
      Tendsto (fun n => ∫ z, ‖f n z - H z‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  have hcauchy : CauchySeq fun n => (hf n).toLp (f n) := by
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := hc ((ε / 2) ^ 2) (by positivity)
    refine ⟨N, fun i hi j hj => ?_⟩
    have h := hN i hi j hj
    have e : ‖((hf i).sub (hf j)).toLp (f i - f j)‖ ^ 2 = ∫ z, ‖f i z - f j z‖ ^ 2 ∂μ :=
      norm_toLp_two_sq _
    rw [dist_eq_norm, ← (hf i).toLp_sub (hf j)]
    rw [← e] at h
    linarith [(pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h]
  obtain ⟨Hl, hHl⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨Hl, Lp.memLp Hl, ?_⟩
  have h0 := (tendsto_iff_norm_sub_tendsto_zero.1 hHl).pow 2
  rw [zero_pow two_ne_zero] at h0
  refine h0.congr fun n => ?_
  have e : ‖((hf n).sub (Lp.memLp Hl)).toLp (f n - ⇑Hl)‖ ^ 2 = ∫ z, ‖f n z - Hl z‖ ^ 2 ∂μ :=
    norm_toLp_two_sq _
  rw [← e, (hf n).toLp_sub (Lp.memLp Hl), Lp.toLp_coeFn]

/-- A sequence with second derivatives bounded in the square on a set has convex combinations of
its tails with second derivatives converging in the square there. -/
theorem exists_convexCombination {w : ℕ → ℂ → E} (hw : ∀ n, ContDiff ℝ ∞ (w n)) {T : Set ℂ}
    {C' : ℝ} (hi : ∀ n (e : ℂ), ‖e‖ = 1 →
      IntegrableOn (fun z => ‖fderiv ℝ (fderiv ℝ (w n)) z e‖ ^ 2) T ∧
      ∫ z in T, ‖fderiv ℝ (fderiv ℝ (w n)) z e‖ ^ 2 ≤ C') :
    ∃ (ι : ℕ → Type) (_ : ∀ n, Fintype (ι n)) (l : ∀ n, ι n → ℝ) (k : ∀ n, ι n → ℕ)
      (H : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] E),
      (∀ n i, 0 ≤ l n i) ∧ (∀ n, ∑ i, l n i = 1) ∧ (∀ n i, n ≤ k n i) ∧
      MemLp H 2 (volume.restrict T) ∧
      Tendsto (fun n => ∫ z in T,
        ‖fderiv ℝ (fderiv ℝ (fun y => ∑ i, l n i • w (k n i) y)) z - H z‖ ^ 2) atTop (𝓝 0) := by
  set μ := volume.restrict T
  let e : Fin 2 → ℂ := ![1, I]
  have he : ∀ i, ‖e i‖ = 1 := fun i => by fin_cases i <;> simp [e]
  set a : ℕ → Fin 2 × Fin 2 → ℂ → E :=
    fun n ij z => fderiv ℝ (fderiv ℝ (w n)) z (e ij.1) (e ij.2)
  have hD : ∀ n, Continuous (fderiv ℝ (fderiv ℝ (w n))) := fun n =>
    ((hw n).fderiv_right (m := ∞) (by simp)).continuous_fderiv (by simp)
  have hale : ∀ n ij z, ‖a n ij z‖ ≤ ‖fderiv ℝ (fderiv ℝ (w n)) z (e ij.1)‖ := fun n ij z => by
    simpa [he] using (fderiv ℝ (fderiv ℝ (w n)) z (e ij.1)).le_opNorm (e ij.2)
  have ham : ∀ n ij, AEStronglyMeasurable (a n ij) μ := fun n ij =>
    (((hD n).clm_apply continuous_const).clm_apply continuous_const).aestronglyMeasurable
  have ha2 : ∀ n ij, Integrable (fun z => ‖a n ij z‖ ^ 2) μ := fun n ij =>
    (hi n _ (he ij.1)).1.mono' ((ham n ij).norm.pow 2) (.of_forall fun z => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hale n ij z) 2)
  have hmem : ∀ n ij, MemLp (a n ij) 2 μ := fun n ij =>
    (memLp_two_iff_integrable_sq_norm (ham n ij)).2 (ha2 n ij)
  have hnorm : ∀ {f : ℂ → E} (hf : MemLp f 2 μ), ‖hf.toLp f‖ ^ 2 = ∫ z, ‖f z‖ ^ 2 ∂μ :=
    fun hf => norm_toLp_two_sq hf
  set x : ℕ → PiLp 2 (fun _ : Fin 2 × Fin 2 => Lp E 2 μ) := fun n =>
    WithLp.toLp 2 fun ij => (hmem n ij).toLp (a n ij)
  have hx : ∀ n, ‖x n‖ ≤ Real.sqrt (4 * C') := fun n => by
    refine Real.le_sqrt_of_sq_le ?_
    rw [PiLp.norm_sq_eq_of_L2]
    refine (Finset.sum_le_card_nsmul _ _ C' fun ij _ => ?_).trans (le_of_eq (by simp))
    simp only [x, hnorm]
    exact (integral_mono (ha2 n ij) (hi n _ (he ij.1)).1 fun z =>
      pow_le_pow_left₀ (norm_nonneg _) (hale n ij z) 2).trans (hi n _ (he ij.1)).2
  obtain ⟨y, lim, hy, hlim⟩ := InnerProductSpace.exists_tendsto_mem_convexHull_tail hx
  have hrep : ∀ n, ∃ (ι : Type) (_ : Fintype ι) (l : ι → ℝ) (k : ι → ℕ),
      (∀ i, 0 ≤ l i) ∧ ∑ i, l i = 1 ∧ (∀ i, n ≤ k i) ∧ ∑ i, l i • x (k i) = y n := by
    intro n
    obtain ⟨ι, hι, l, z, h1, h2, h3, h4⟩ := mem_convexHull_iff_exists_fintype.1 (hy n)
    choose k hk hkx using fun i => h3 i
    exact ⟨ι, hι, l, k, h1, h2, hk, by simpa only [hkx] using h4⟩
  choose ι hι l k hl hls hk hlx using hrep
  set v := fun n z => ∑ i, l n i • w (k n i) z
  set h2 := fun n => fderiv ℝ (fderiv ℝ (v n))
  have hDv : ∀ n, h2 n = fun z => ∑ i, l n i • fderiv ℝ (fderiv ℝ (w (k n i))) z := fun n => by
    have h1 : fderiv ℝ (v n) = fun z => ∑ i, l n i • fderiv ℝ (w (k n i)) z := funext fun z =>
      (HasFDerivAt.fun_sum fun i _ =>
        ((hw (k n i)).differentiable (by simp) z).hasFDerivAt.const_smul (l n i)).fderiv
    funext z
    simp only [h2, h1]
    exact (HasFDerivAt.fun_sum fun i _ => ((((hw (k n i)).fderiv_right (m := ∞)
      (by simp)).differentiable (by simp) z).hasFDerivAt.const_smul (l n i))).fderiv
  have hh2c : ∀ n, Continuous (h2 n) := fun n => by
    rw [hDv n]
    exact continuous_finsetSum _ fun i _ => ((hD (k n i)).const_smul (l n i) :)
  have hbound : ∀ (L : ℂ →L[ℝ] ℂ →L[ℝ] E),
      ‖L‖ ^ 2 ≤ 4 * ∑ ij : Fin 2 × Fin 2, ‖L (e ij.1) (e ij.2)‖ ^ 2 := fun L => by
    have h := (ContinuousLinearMap.opNorm_le_bound L
      (M := ‖L 1 1‖ + ‖L 1 I‖ + (‖L I 1‖ + ‖L I I‖)) (by positivity) fun z => ?_)
    · refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
      rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [e, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [sq_nonneg (‖L 1 1‖ - ‖L 1 I‖), sq_nonneg (‖L I 1‖ - ‖L I I‖),
        sq_nonneg (‖L 1 1‖ + ‖L 1 I‖ - ‖L I 1‖ - ‖L I I‖)]
    · have hz : z = z.re • (1 : ℂ) + z.im • I := by simp
      calc ‖L z‖ = ‖z.re • L 1 + z.im • L I‖ := by rw [← map_smul, ← map_smul, ← map_add, ← hz]
        _ ≤ |z.re| * ‖L 1‖ + |z.im| * ‖L I‖ := by
            simpa [norm_smul] using norm_add_le (z.re • L 1) (z.im • L I)
        _ ≤ ‖z‖ * (‖L 1 1‖ + ‖L 1 I‖) + ‖z‖ * (‖L I 1‖ + ‖L I I‖) := by
            gcongr
            exacts [abs_re_le_norm z, norm_le_add_norm_apply _, abs_im_le_norm z,
              norm_le_add_norm_apply _]
        _ = _ := by ring
  have hcomb : ∀ n ij, ((y n).ofLp ij : ℂ → E) =ᵐ[μ] fun z => h2 n z (e ij.1) (e ij.2) := by
    intro n ij
    have h0 : (y n).ofLp ij = ∑ i, l n i • (hmem (k n i) ij).toLp (a (k n i) ij) := by
      rw [← hlx n]; simp [x, WithLp.ofLp_sum]
    rw [h0]
    filter_upwards [Lp.coeFn_finsetSum Finset.univ
        (fun i => l n i • (hmem (k n i) ij).toLp (a (k n i) ij)),
      eventually_countable_forall.2 fun i => Lp.coeFn_smul (l n i) ((hmem (k n i) ij).toLp _),
      eventually_countable_forall.2 fun i => (hmem (k n i) ij).coeFn_toLp] with z h1 h2' h3
    rw [h1, Finset.sum_apply, hDv n]
    simp only [sum_apply, smul_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [h2' i, Pi.smul_apply, h3 i]
  have hcomp : ∀ n (ij : Fin 2 × Fin 2), MemLp (fun z => h2 n z (e ij.1) (e ij.2)) 2 μ := fun n ij =>
    (Lp.memLp _).ae_eq (hcomb n ij)
  have hh2m : ∀ n, MemLp (h2 n) 2 μ := fun n => by
    refine (memLp_two_iff_integrable_sq_norm (hh2c n).aestronglyMeasurable).2 ?_
    refine ((integrable_finsetSum Finset.univ fun ij _ =>
      (memLp_two_iff_integrable_sq_norm (hcomp n ij).1).1 (hcomp n ij)).const_mul 4).mono'
      ((hh2c n).norm.pow 2).aestronglyMeasurable (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hbound _
  -- the distance in the square is controlled in the Hilbert space
  have hdist : ∀ n j, ∫ z, ‖h2 n z - h2 j z‖ ^ 2 ∂μ ≤ 4 * ‖y n - y j‖ ^ 2 := by
    intro n j
    have hc' : ∀ ij : Fin 2 × Fin 2,
        MemLp (fun z => (h2 n z - h2 j z) (e ij.1) (e ij.2)) 2 μ := fun ij =>
      (hcomp n ij).sub (hcomp j ij)
    rw [PiLp.norm_sq_eq_of_L2]
    calc ∫ z, ‖h2 n z - h2 j z‖ ^ 2 ∂μ
        ≤ ∫ z, 4 * ∑ ij : Fin 2 × Fin 2, ‖(h2 n z - h2 j z) (e ij.1) (e ij.2)‖ ^ 2 ∂μ :=
          integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
            ((integrable_finsetSum Finset.univ fun ij _ =>
              (memLp_two_iff_integrable_sq_norm (hc' ij).1).1 (hc' ij)).const_mul 4)
            (.of_forall fun z => hbound _)
      _ = 4 * ∑ ij : Fin 2 × Fin 2, ‖(y n - y j).ofLp ij‖ ^ 2 := by
          rw [integral_const_mul, integral_finsetSum _ fun ij _ =>
            (memLp_two_iff_integrable_sq_norm (hc' ij).1).1 (hc' ij)]
          congr 1
          refine Finset.sum_congr rfl fun ij _ => ?_
          rw [← hnorm (hc' ij)]
          congr 2
          refine Lp.ext ((hc' ij).coeFn_toLp.trans ?_)
          filter_upwards [Lp.coeFn_sub ((y n).ofLp ij) ((y j).ofLp ij), hcomb n ij, hcomb j ij]
            with z h1 h2' h3
          rw [WithLp.ofLp_sub, Pi.sub_apply, h1, Pi.sub_apply, h2', h3]
          rfl
  obtain ⟨H, hH, hHlim⟩ := exists_tendsto_integral_sq hh2m fun ε hε => by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hlim.cauchySeq (Real.sqrt (ε / 4))
      (Real.sqrt_pos.2 (by positivity))
    refine ⟨N, fun i hi' j hj => (hdist i j).trans ?_⟩
    have h := pow_le_pow_left₀ dist_nonneg (hN i hi' j hj).le 2
    rw [dist_eq_norm, Real.sq_sqrt (by positivity)] at h
    linarith
  exact ⟨ι, hι, l, k, H, hl, hls, hk, hH, hHlim⟩

/-- **The gain of one derivative on a disc.** -/
theorem exists_smooth_approximation (hm : 0 ≤ m) (hc : 0 < c) (hC : 0 ≤ C) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ (S : Set ℂ) (K : Set E) (A : ℂ → E → (ℂ →L[ℝ] E) → (ℂ →L[ℝ] E) →L[ℝ] ℝ)
        (B : ℂ → E → (ℂ →L[ℝ] E) → E →L[ℝ] ℝ) (u : ℂ → E) (P : ℂ → ℂ →L[ℝ] E) (Lu : Set ℂ),
        IsQuasilinear S K m c C A B → IsApproximable (2 + m) u P Lu → IsCriticalOn S A B u P →
        (∀ z ∈ S, u z ∈ K) → ∀ x₀ : E, (∀ z ∈ S, ‖u z - x₀‖ ≤ δ₀) →
        ∀ (z₀ : ℂ) (r : ℝ), 0 < r → closedBall z₀ (4 * r) ⊆ S →
          IntegrableOn (fun z => ‖P z‖ ^ 4) (ball z₀ r) ∧
          ∃ (v : ℕ → ℂ → E) (H : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] E), (∀ n, ContDiff ℝ ∞ (v n)) ∧
            MemLp H 2 (volume.restrict (ball z₀ r)) ∧ TendstoUniformly v u atTop ∧
            Tendsto (fun n => ∫ z in ball z₀ r, ‖fderiv ℝ (v n) z - P z‖ ^ 4) atTop (𝓝 0) ∧
            Tendsto (fun n => ∫ z in ball z₀ r, ‖fderiv ℝ (fderiv ℝ (v n)) z - H z‖ ^ 2)
              atTop (𝓝 0) := by
  obtain ⟨δ₀, D, hδ₀, hD, hbound⟩ := exists_translation_bound (E := E) hm hc hC
  refine ⟨δ₀, hδ₀, fun S K A B u P Lu hq hu hcrit huK x₀ hosc z₀ r hr hball => ?_⟩
  have hp : 1 ≤ 2 + m := by linarith
  obtain ⟨C', hC'⟩ := exists_increment_bound hm hD hu hr hball
    (hbound S K A B u P Lu hq hu hcrit huK x₀ hosc)
  have h4 := integrableOn_pow_four hu hp hr fun s hs => ⟨(hC' s hs).2.1, (hC' s hs).2.2.2⟩
  refine ⟨h4.mono_set (ball_subset_ball (by linarith)), ?_⟩
  set w := fun n => (mollifier hr n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u
  have hw : ∀ n, ContDiff ℝ ∞ (w n) := fun n =>
    (mollifier hr n).hasCompactSupport_normed.contDiff_convolution_left _
      (mollifier hr n).contDiff_normed hu.continuous.locallyIntegrable
  obtain ⟨ι, hι, l, k, H, hl, hls, hk, hH, hlim⟩ := exists_convexCombination hw fun n e he =>
    integral_sq_fderiv_fderiv_le hu hp hr (fun s hs => ⟨(hC' s hs).1, (hC' s hs).2.2.1⟩) n he
  refine ⟨fun n y => ∑ i, l n i • w (k n i) y, H,
    fun n => ContDiff.sum fun i _ => (hw _).const_smul _, hH, ?_, ?_, hlim⟩
  · refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
    obtain ⟨η, hη, huη⟩ := Metric.uniformContinuous_iff.1
      (hu.hasCompactSupport.uniformContinuous_of_continuous hu.continuous) (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_mollifier_rOut hr).eventually_lt_const hη)
    refine eventually_atTop.2 ⟨N, fun n hn z => ?_⟩
    have hone : ∀ i, ‖u z - w (k n i) z‖ ≤ ε / 2 := fun i => by
      rw [← dist_eq_norm, dist_comm]
      exact ContDiffBump.dist_normed_convolution_le hu.continuous.aestronglyMeasurable
        fun y hy => (huη (lt_trans (mem_ball.1 hy) (hN _ (hn.trans (hk n i))))).le
    rw [dist_eq_norm]
    calc ‖u z - ∑ i, l n i • w (k n i) z‖ = ‖∑ i, l n i • (u z - w (k n i) z)‖ := by
          simp [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hls n]
      _ ≤ ∑ i, l n i * (ε / 2) := norm_sum_le_of_le _ fun i _ => by
          rw [norm_smul, Real.norm_of_nonneg (hl n i)]
          exact mul_le_mul_of_nonneg_left (hone i) (hl n i)
      _ < ε := by rw [← Finset.sum_mul, hls n]; linarith
  · obtain ⟨hi, h40⟩ := tendsto_pow_four hu hp hr h4
    refine Metric.tendsto_atTop.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 h40 (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_zero_right, Real.norm_of_nonneg (setIntegral_nonneg measurableSet_ball
      fun _ _ => by positivity)]
    calc ∫ z in ball z₀ r, ‖fderiv ℝ (fun y => ∑ i, l n i • w (k n i) y) z - P z‖ ^ 4
        ≤ ∫ z in ball z₀ r, ∑ i, l n i * ‖fderiv ℝ (w (k n i)) z - P z‖ ^ 4 := by
          refine integral_mono_of_nonneg (.of_forall fun _ => by positivity)
            (integrable_finsetSum _ fun i _ => (hi (k n i)).const_mul _) (.of_forall fun z => ?_)
          have hd : HasFDerivAt (fun y => ∑ i, l n i • w (k n i) y)
              (∑ i, l n i • fderiv ℝ (w (k n i)) z) z := HasFDerivAt.fun_sum fun i _ =>
            ((hw (k n i)).differentiable (by simp) z).hasFDerivAt.const_smul (l n i)
          beta_reduce
          rw [hd.fderiv]
          calc ‖(∑ i, l n i • fderiv ℝ (w (k n i)) z) - P z‖ ^ 4
              = ‖∑ i, l n i • (fderiv ℝ (w (k n i)) z - P z)‖ ^ 4 := by
                simp [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hls n]
            _ ≤ (∑ i, l n i * ‖fderiv ℝ (w (k n i)) z - P z‖) ^ 4 := by
                gcongr
                exact norm_sum_le_of_le _ fun i _ => by
                  rw [norm_smul, Real.norm_of_nonneg (hl n i)]
            _ ≤ _ := Real.pow_arith_mean_le_arith_mean_pow_of_even _ _ _ (fun i _ => hl n i)
                (hls n) (by decide)
      _ = ∑ i, l n i * ∫ z in ball z₀ r, ‖fderiv ℝ (w (k n i)) z - P z‖ ^ 4 := by
          rw [integral_finsetSum _ fun i _ => (hi (k n i)).const_mul _]
          simp only [w, integral_const_mul]
      _ ≤ ∑ i, l n i * (ε / 2) := by
          gcongr with i
          · exact hl n i
          · exact (le_abs_self _).trans (le_of_lt (by
              simpa [Real.dist_eq] using hN _ (hn.trans (hk n i))))
      _ < ε := by rw [← Finset.sum_mul, hls n]; linarith

/-- **The gain of one derivative near every point.** -/
theorem exists_smooth_approximation_nhds (hq : IsQuasilinear S K m c C A B) (hS : IsOpen S)
    (hu : IsApproximable (2 + m) u P Lu) (hcrit : IsCriticalOn S A B u P)
    (huK : ∀ z ∈ S, u z ∈ K) {z₀ : ℂ} (hz₀ : z₀ ∈ S) :
    ∃ r > 0, ball z₀ r ⊆ S ∧ IntegrableOn (fun z => ‖P z‖ ^ 4) (ball z₀ r) ∧
      ∃ (v : ℕ → ℂ → E) (H : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] E), (∀ n, ContDiff ℝ ∞ (v n)) ∧
        MemLp H 2 (volume.restrict (ball z₀ r)) ∧ TendstoUniformly v u atTop ∧
        Tendsto (fun n => ∫ z in ball z₀ r, ‖fderiv ℝ (v n) z - P z‖ ^ 4) atTop (𝓝 0) ∧
        Tendsto (fun n => ∫ z in ball z₀ r, ‖fderiv ℝ (fderiv ℝ (v n)) z - H z‖ ^ 2)
          atTop (𝓝 0) := by
  obtain ⟨δ₀, hδ₀, h⟩ := exists_smooth_approximation (E := E) hq.growth_nonneg hq.pos hq.nonneg
  obtain ⟨R, hR, hRS⟩ := Metric.isOpen_iff.1 hS z₀ hz₀
  obtain ⟨η, hη, hu0⟩ := Metric.continuous_iff.1 hu.continuous z₀ δ₀ hδ₀
  set ρ := min R η
  have hρ : 0 < ρ := lt_min hR hη
  have hsub : ball z₀ ρ ⊆ S := (ball_subset_ball (min_le_left R η)).trans hRS
  refine ⟨ρ / 8, by positivity, (ball_subset_ball (by linarith)).trans hsub, ?_⟩
  exact h (ball z₀ ρ) K A B u P Lu (hq.mono hsub subset_rfl) hu
    (fun ξ h1 h2 h3 => hcrit ξ h1 h2 (h3.trans hsub)) (fun z hz => huK z (hsub hz)) (u z₀)
    (fun z hz => by
      rw [← dist_eq_norm]
      exact (hu0 z (lt_of_lt_of_le (mem_ball.1 hz) (min_le_right R η))).le)
    z₀ (ρ / 8) (by positivity) (closedBall_subset_ball (by linarith))

end Riemannian.Width
