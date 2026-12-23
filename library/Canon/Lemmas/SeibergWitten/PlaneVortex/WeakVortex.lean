/-
Continuous weak solutions of the vortex equations.
-/
import Canon.Lemmas.Analysis.WeakHolomorphic
import Canon.Lemmas.SeibergWitten.PlaneVortex.AlmostVortex

/-!
# Weak vortices

A continuous function on the plane that solves the vortex equations weakly, for the connection in
the radial gauge with the curvature prescribed by the function, is a vortex: its mollifications and
the connections with mollified curvature are almost vortices.

## Main results

* `SeibergWitten.PlaneVortex.two_mul_im_wirtinger_radialConnection`: the connection in the radial
  gauge with a given curvature.
* `SeibergWitten.PlaneVortex.isVortex_of_weak`: weak vortices are vortices.
-/

open Complex DiracSystem Filter MeasureTheory Metric Set StableMappingClass.Moduli Topology
  WeakHolomorphic
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.PlaneVortex

/-- The connection in the radial gauge with a real curvature. -/
theorem radialConnection_ofReal (F : ℂ → ℝ) (z : ℂ) : radialConnection (fun w => (F w : ℂ)) z =
    I * z * ((∫ s in (0 : ℝ)..1, s * F (s * z) : ℝ) : ℂ) := by
  rw [radialConnection, ← intervalIntegral.integral_ofReal]
  simp

/-- The connection is in the radial gauge. -/
theorem re_conj_mul_radialConnection (F : ℂ → ℝ) (z : ℂ) :
    (conj z * radialConnection (fun w => (F w : ℂ)) z).re = 0 := by
  rw [radialConnection_ofReal, ← mul_assoc, mul_left_comm, mul_assoc, conj_mul', ← ofReal_pow,
    ← ofReal_mul, I_mul_re, ofReal_im, neg_zero]

/-- The curvature of the connection in the radial gauge. -/
theorem two_mul_im_wirtinger_radialConnection {F : ℂ → ℝ} (hF : ContDiff ℝ ∞ F) (z : ℂ) :
    2 * (wirtinger (radialConnection fun w => (F w : ℂ)) z).im = F z := by
  set q := radialConnection fun w => (F w : ℂ) with hq'
  have hq : ContDiff ℝ ∞ q := contDiff_infty.2 fun n =>
    contDiff_radialConnection (ofRealCLM.contDiff.comp (hF.of_le (by exact_mod_cast le_top)))
  have h1 : (fun z => 2 * (wirtinger q z).im) = F := by
    refine Continuous.ext_on (dense_compl_singleton (0 : ℂ)) ?_ hF.continuous fun z hz => ?_
    · exact continuous_const.mul (continuous_im.comp (contDiff_wirtinger hq).1.continuous)
    have h2 := hasDerivAt_radialGauge (R := ‖z‖ + 1) (hq.differentiable (by simp)).differentiableOn
      (fun w _ => re_conj_mul_radialConnection F w) (z := z) (s := 1) (by simp)
    have h3 : Continuous fun u : ℝ => u * F (u * z) :=
      continuous_id.mul (hF.continuous.comp (by fun_prop))
    have h4 := (h3.integral_hasStrictDerivAt 0 1).hasDerivAt.const_mul (‖z‖ ^ 2)
    have h5 := h2.unique (h4.congr_of_eventuallyEq (.of_forall fun t => ?_))
    · have h6 : ‖z‖ ^ 2 ≠ 0 := by simpa using hz
      simpa [h6] using h5
    · simp only [hq', radialConnection_ofReal]
      have h6 := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
        (fun u : ℝ => u * F (u * z)) t
      rw [mul_zero, mul_one] at h6
      have h7 : ∫ x in (0 : ℝ)..1, t * x * F ((t * x : ℝ) * z) =
          t * ∫ s in (0 : ℝ)..1, s * F (s * (t * z)) := by
        rw [← intervalIntegral.integral_const_mul]
        congr with s
        rw [ofReal_mul, mul_comm (t : ℂ), mul_assoc (s : ℂ), mul_assoc t]
      rw [← h6, h7, ← normSq_eq_norm_sq, normSq_apply]
      simp only [mul_im, mul_re, conj_re, conj_im, I_re, I_im, ofReal_re, ofReal_im, smul_eq_mul]
      ring
  exact congrFun h1 z

/-- **Continuous weak solutions** of the vortex equations in the radial gauge are vortices. -/
theorem isVortex_of_weak {κ : ℝ} (hκ : 0 < κ) {α : ℂ → ℂ}
    (hα : ∀ r : ℝ, ∃ C, LipschitzOnWith C α (ball 0 r)) (h1 : ∀ z, ‖α z‖ ≤ 1)
    (hi : Integrable fun z => 1 - ‖α z‖ ^ 2) {q : ℂ → ℂ}
    (hq : q = radialConnection fun z => ((κ * (1 - ‖α z‖ ^ 2) : ℝ) : ℂ))
    (h : ∀ ψ : ℂ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ z, (fderiv ℝ ψ z I - I * fderiv ℝ ψ z 1) * α z = ∫ z, ψ z * -(q z * α z)) :
    IsVortex κ q α := by
  have hαc : Continuous α := continuous_iff_continuousAt.2 fun z => by
    obtain ⟨C, hC⟩ := hα (‖z‖ + 1)
    exact hC.continuousOn.continuousAt (isOpen_ball.mem_nhds (by simp))
  set F : ℂ → ℝ := fun z => κ * (1 - ‖α z‖ ^ 2) with hF
  have hFc : Continuous F := by fun_prop
  have hqc : Continuous q := by
    rw [hq]
    exact (contDiff_radialConnection (n := 0)
      (contDiff_zero.2 (continuous_ofReal.comp hFc))).continuous
  let αs (n : ℕ) : ℂ → ℂ := mollify volume (1 / (n + 1)) α
  let Fs (n : ℕ) : ℂ → ℝ := mollify volume (1 / (n + 1)) F
  let qs (n : ℕ) : ℂ → ℂ := radialConnection fun z => (Fs n z : ℂ)
  have hε (n : ℕ) : (0 : ℝ) < 1 / (n + 1) := by positivity
  have hαs (n : ℕ) : ContDiff ℝ ∞ (αs n) := contDiff_mollify (hε n) hαc.locallyIntegrable
  have hFs (n : ℕ) : ContDiff ℝ ∞ (Fs n) := contDiff_mollify (hε n) hFc.locallyIntegrable
  have hqs (n : ℕ) : ContDiff ℝ ∞ (qs n) := contDiff_infty.2 fun m =>
    contDiff_radialConnection (ofRealCLM.contDiff.comp ((hFs n).of_le (by exact_mod_cast le_top)))
  have tα (K : ℝ) : TendstoUniformlyOn αs α atTop (closedBall 0 K) :=
    tendstoUniformlyOn_mollify hαc (isCompact_closedBall 0 K)
  have tF (K : ℝ) : TendstoUniformlyOn Fs F atTop (closedBall 0 K) :=
    tendstoUniformlyOn_mollify hFc (isCompact_closedBall 0 K)
  have tq (K : ℝ) : TendstoUniformlyOn qs q atTop (closedBall 0 K) := by
    rw [hq]
    exact tendstoUniformlyOn_radialConnection (.of_forall fun n =>
      (continuous_ofReal.comp (hFs n).continuous).continuousOn) (continuous_ofReal.comp hFc)
      (isometry_ofReal.uniformContinuous.comp_tendstoUniformlyOn (tF K))
  have hle (n : ℕ) (z : ℂ) : ‖αs n z‖ ≤ 1 := by
    rw [← sub_zero (αs n z)]
    exact norm_mollify_sub_le hαc (hε n) fun t _ => by simpa using h1 _
  have hdbar (K : ℝ) : TendstoUniformlyOn (fun n => dbar (qs n) (αs n)) (fun _ => 0) atTop
      (closedBall 0 K) := by
    have h2 := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      (isCompact_closedBall (0 : ℂ) K)).1 ((tq K).tendstoLocallyUniformlyOn.fun_mul₀
        (tα K).tendstoLocallyUniformlyOn hqc.continuousOn hαc.continuousOn)
    have h3 := ((tendstoUniformlyOn_mollify (μ := volume) (w := fun z => -(q z * α z))
      (hqc.mul hαc).neg (isCompact_closedBall (0 : ℂ) K)).add h2)
    have h4 := (ContinuousLinearMap.mul ℝ ℂ (-I)).uniformContinuous.comp_tendstoUniformlyOn h3
    refine (h4.congr (.of_forall fun n z _ => ?_)).congr_right fun z _ => by simp
    have h5 := fderiv_mollify_sub (μ := volume) hαc h (hε n) z
    simp only [Function.comp_apply, Pi.add_apply, ContinuousLinearMap.mul_apply', dbar,
      wirtingerBar, αs]
    linear_combination (-I) * h5 - fderiv ℝ (mollify volume (1 / (n + 1)) α) z 1 * I_mul_I
  have hcurv (K : ℝ) : TendstoUniformlyOn
      (fun n z => 2 * (wirtinger (qs n) z).im - κ * (1 - ‖αs n z‖ ^ 2)) (fun _ => 0) atTop
      (closedBall 0 K) := by
    simp only [qs, two_mul_im_wirtinger_radialConnection (hFs _)]
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε'
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 (tF K) (ε / 2) (half_pos hε'),
      Metric.tendstoUniformlyOn_iff.1 (tα K) (ε / (4 * κ)) (by positivity)] with n h2 h3 z hz
    have h4 := h2 z hz
    have h5 := h3 z hz
    rw [Real.dist_eq] at h4
    rw [dist_eq_norm, lt_div_iff₀ (by positivity)] at h5
    have h6 : |‖α z‖ - ‖αs n z‖| ≤ ‖α z - αs n z‖ := abs_norm_sub_norm_le _ _
    have h7 : |‖α z‖ ^ 2 - ‖αs n z‖ ^ 2| ≤ 2 * ‖α z - αs n z‖ := by
      rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul (by linarith [h1 z, hle n z]) h6 (abs_nonneg _) zero_le_two
    rw [dist_zero_left, Real.norm_eq_abs]
    have h8 : Fs n z - κ * (1 - ‖αs n z‖ ^ 2) =
        -(F z - Fs n z) - κ * (‖α z‖ ^ 2 - ‖αs n z‖ ^ 2) := by
      simp only [hF]
      ring
    rw [h8]
    refine (abs_sub _ _).trans_lt ?_
    rw [abs_neg, abs_mul, abs_of_pos hκ]
    have h9 := mul_le_mul_of_nonneg_left h7 hκ.le
    linarith
  have hdel (K : ℝ) : ∃ C, ∀ᶠ n in atTop, ∀ z ∈ closedBall 0 K, ‖del (qs n) (αs n) z‖ ≤ C := by
    obtain ⟨C, hC⟩ := hα (K + 1 + 1)
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) K).exists_bound_of_continuousOn hqc.continuousOn
    refine ⟨C + C + (M + 1), ?_⟩
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 (tq K) 1 one_pos] with n h2 z hz
    have h3 : ‖fderiv ℝ (αs n) z‖ ≤ C := by
      refine norm_fderiv_le_of_lipschitzOn ℝ (s := ball 0 (K + 1)) ?_
        (lipschitzOnWith_mollify hαc (hε n) (hC.mono (ball_subset_ball ?_)))
      · exact isOpen_ball.mem_nhds (mem_ball_zero_iff.2
          ((mem_closedBall_zero_iff.1 hz).trans_lt (lt_add_one K)))
      · gcongr
        exact (div_le_one (by positivity)).2 (by simp)
    have h4 (v : ℂ) (hv : ‖v‖ = 1) : ‖fderiv ℝ (αs n) z v‖ ≤ C := by
      simpa [hv] using (fderiv ℝ (αs n) z).le_of_opNorm_le h3 v
    have h5 : ‖qs n z‖ ≤ M + 1 := by
      have h6 := h2 z hz
      rw [dist_comm, dist_eq_norm] at h6
      have h7 := norm_sub_norm_le (qs n z) (q z)
      linarith [hM z hz]
    have h6 : del (qs n) (αs n) z = fderiv ℝ (αs n) z 1 - I * fderiv ℝ (αs n) z I -
        I * conj (qs n z) * αs n z := by
      rw [del, wirtinger]
      ring
    rw [h6]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add (h4 1 norm_one)
      ?_)) ?_)
    · rw [norm_mul, norm_I, one_mul]
      exact h4 I norm_I
    · rw [norm_mul, norm_mul, norm_I, one_mul, norm_conj]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hle n z)).trans h5
  have hE (K ε : ℝ) (hε' : 0 < ε) : ∀ᶠ n in atTop,
      ∫ z in closedBall 0 K, κ * (1 - ‖αs n z‖ ^ 2) ≤ (∫ z, F z) + ε := by
    have h2 : Tendsto (fun n => ∫ z in closedBall 0 K, κ * (1 - ‖αs n z‖ ^ 2)) atTop
        (𝓝 (∫ z in closedBall 0 K, F z)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => κ) (fun n => ?_)
        (integrableOn_const measure_closedBall_lt_top.ne) (fun n => .of_forall fun z => ?_)
        (ae_restrict_of_forall_mem measurableSet_closedBall fun z hz =>
          ((((tα K).tendsto_at hz).norm.pow 2).const_sub 1).const_mul κ)
      · have := (hαs n).continuous
        exact Continuous.aestronglyMeasurable (by fun_prop)
      · have h3 := pow_le_one₀ (n := 2) (norm_nonneg _) (hle n z)
        rw [Real.norm_of_nonneg (mul_nonneg hκ.le (by linarith))]
        exact mul_le_of_le_one_right hκ.le (by linarith [sq_nonneg ‖αs n z‖])
    have h3 : ∫ z in closedBall 0 K, F z ≤ ∫ z, F z :=
      setIntegral_le_integral (hi.const_mul κ) (.of_forall fun z =>
        mul_nonneg hκ.le (sub_nonneg.2 (pow_le_one₀ (norm_nonneg _) (h1 z))))
    exact (h2.eventually_lt_const (show _ < (∫ z, F z) + ε by linarith)).mono fun n hn => hn.le
  obtain ⟨s, q', α', hs, h2, -, -, h3⟩ := exists_subseq_isVortex hκ
    (R := fun n => (n : ℝ)) tendsto_natCast_atTop_atTop (fun n => (hqs n).contDiffOn)
    (fun n => (hαs n).contDiffOn) (fun n z _ => re_conj_mul_radialConnection (Fs n) z) hdbar hcurv
    (fun K ε hε' => .of_forall fun n z _ => (hle n z).trans (by linarith)) hdel hE
  have e1 : α' = α := funext fun z => tendsto_nhds_unique
    ((h3 ‖z‖).2.tendsto_at (by simp)) (((tα ‖z‖).tendsto_at (by simp)).comp hs.tendsto_atTop)
  have e2 : q' = q := funext fun z => tendsto_nhds_unique
    ((h3 ‖z‖).1.tendsto_at (by simp)) (((tq ‖z‖).tendsto_at (by simp)).comp hs.tendsto_atTop)
  rwa [e1, e2] at h2

end SeibergWitten.PlaneVortex
