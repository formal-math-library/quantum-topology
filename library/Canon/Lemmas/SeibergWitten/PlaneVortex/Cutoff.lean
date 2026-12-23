/-
Cut-off functions on the plane and the square mean of the covariant derivative of a vortex.
-/
import Canon.Lemmas.SeibergWitten.PlaneVortex.Coercive

/-!
# Cut-off functions on the plane

Stretched cut-off functions have small derivatives, and these are bounded in square mean. So the
covariant derivative of a vortex is square integrable, and the equation `4 ∂∂̄ g = m g` with `m ≥ 0`
has no solution for which `m |g|²` is integrable, if `m` is bounded below at infinity.

## Main results

* `SeibergWitten.PlaneVortex.eq_zero_of_wirtinger_wirtingerBar`: solutions vanish.
* `SeibergWitten.PlaneVortex.IsVortex.integrable_norm_sq_del`: the covariant derivative.
-/

open Complex MeasureTheory StableMappingClass.Moduli Filter Topology
open scoped ComplexConjugate ContDiff RealInnerProductSpace

noncomputable section

namespace SeibergWitten.PlaneVortex

variable {κ : ℝ} {q α : ℂ → ℂ} {z : ℂ}

/-- Smooth cut-off functions with small derivatives, bounded in square mean. -/
theorem exists_cutoff_sequence : ∃ (χ : ℕ → ℂ → ℝ) (C : ℝ), ∀ n : ℕ, ContDiff ℝ ∞ (χ n) ∧
    HasCompactSupport (χ n) ∧ (∀ z, χ n z ∈ Set.Icc 0 1) ∧ (∀ z, ‖z‖ ≤ n + 1 → χ n z = 1) ∧
      (∀ z, ‖wirtinger (fun w => (χ n w : ℂ)) z‖ ≤ C / (n + 1)) ∧
        ∫ z, ‖wirtinger (fun w => (χ n w : ℂ)) z‖ ^ 2 ≤ C := by
  set b : ContDiffBump (0 : ℂ) := ⟨1, 2, one_pos, one_lt_two⟩
  set B : ℂ → ℂ := fun w => (b w : ℂ)
  have hB : ContDiff ℝ ∞ B := ofRealCLM.contDiff.comp b.contDiff
  have hBc : HasCompactSupport B := b.hasCompactSupport.comp_left (g := ofReal) ofReal_zero
  obtain ⟨C, hC⟩ := (contDiff_wirtinger hB).1.continuous.bounded_above_of_compact_support
    (hasCompactSupport_wirtinger hBc).1
  have hs : ∀ (n : ℕ) (z : ℂ), wirtinger (fun w => (b ((n + 1 : ℝ)⁻¹ • w) : ℂ)) z =
      (n + 1 : ℝ)⁻¹ * wirtinger B ((n + 1 : ℝ)⁻¹ • z) := fun n z => by
    rw [wirtinger, wirtinger, fderiv_comp_smul (f := B)]
    simp only [smul_apply, real_smul]
    ring
  refine ⟨fun n z => b ((n + 1 : ℝ)⁻¹ • z), max C (∫ z, ‖wirtinger B z‖ ^ 2), fun n =>
    ⟨b.contDiff.comp (contDiff_const_smul _), b.hasCompactSupport.comp_smul (by positivity),
      fun z => ⟨b.nonneg, b.le_one⟩, fun z hz => ?_, fun z => ?_, ?_⟩⟩
  · refine b.one_of_mem_closedBall (mem_closedBall_zero_iff.2 ?_)
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]
    exact hz.trans_eq (mul_one _).symm
  · rw [hs, norm_mul, norm_real, Real.norm_of_nonneg (by positivity), inv_mul_eq_div]
    exact div_le_div_of_nonneg_right ((hC _).trans (le_max_left _ _)) (by positivity)
  · simp only [hs, norm_mul, norm_real, mul_pow, integral_const_mul]
    rw [Measure.integral_comp_smul volume (fun z => ‖wirtinger B z‖ ^ 2), finrank_real_complex,
      Real.norm_eq_abs, sq_abs, abs_of_nonneg (by positivity), smul_eq_mul,
      mul_inv_cancel_left₀ (by positivity)]
    exact le_max_right _ _

/-- Integration by parts for `4 ∂∂̄ g = m g` with `m ≥ 0`, multiplied with a cut-off function. -/
theorem integral_cutoff_le {g : ℂ → ℂ} {m : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) (hm : Continuous m)
    (he : ∀ z, 4 * wirtinger (wirtingerBar g) z = m z * g z) {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) :
    ∫ z, χ z ^ 2 * (2 * ‖wirtingerBar g z‖ ^ 2 + m z * ‖g z‖ ^ 2) ≤
      ∫ z, 8 * (‖wirtinger (fun w => (χ w : ℂ)) z‖ ^ 2 * ‖g z‖ ^ 2) := by
  have hw := (contDiff_wirtinger hg).2
  have hχ' : ContDiff ℝ ∞ fun z => (χ z : ℂ) := ofRealCLM.contDiff.comp hχ
  have hχw := (contDiff_wirtinger hχ').1.continuous
  set ζ : ℂ → ℂ := fun z => (χ z : ℂ) * ((χ z : ℂ) * (2 * wirtingerBar g z))
  have hζ : ContDiff ℝ ∞ ζ := hχ'.mul (hχ'.mul (contDiff_const.mul hw))
  have hz0 : ∀ z ∉ tsupport χ, χ z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport hz
  have hz1 : ∀ z ∉ tsupport χ, wirtinger (fun w => (χ w : ℂ)) z = 0 := fun z hz =>
    (wirtinger_of_notMem_tsupport fun h => hz (closure_mono
      (fun w (hw : (χ w : ℂ) ≠ 0) (h0 : χ w = 0) => hw (by simp [h0])) h)).1
  have hζc : HasCompactSupport ζ := .intro hc.isCompact fun z hz => by simp [ζ, hz0 z hz]
  have h := integral_inner_dbar (q := 0) contDiff_const hg hζ (.inr hζc)
  have h1 : ∀ z, dbar 0 g z = 2 * wirtingerBar g z := fun z => by simp [dbar]
  have h2 : ∀ z, del 0 ζ z = 4 * (χ z * wirtinger (fun w => (χ w : ℂ)) z * (2 * wirtingerBar g z)) +
      (χ z) ^ 2 * (m z * g z) := fun z => by
    have d1 := hχ'.differentiable (by simp) z
    have d2 := hw.differentiable (by simp) z
    rw [del, (wirtinger_mul d1 (d1.fun_mul (d2.const_mul 2))).1,
      (wirtinger_mul d1 (d2.const_mul 2)).1, (wirtinger_const_mul 2 d2).1, ← he z]
    simp
    ring
  simp only [h1, h2] at h
  have hcg := hg.continuous
  have hcw := hw.continuous
  have hcχ := hχ.continuous
  have i1 : Integrable fun z => ⟪2 * wirtingerBar g z, ζ z⟫ :=
    Continuous.integrable_of_hasCompactSupport ((continuous_const.mul hcw).inner hζ.continuous)
      (.intro hc.isCompact fun z hz => by simp [ζ, hz0 z hz])
  have i2 : Integrable fun z => ⟪g z, 4 * (χ z * wirtinger (fun w => (χ w : ℂ)) z *
      (2 * wirtingerBar g z)) + (χ z) ^ 2 * (m z * g z)⟫ :=
    Continuous.integrable_of_hasCompactSupport (hcg.inner (by fun_prop))
      (.intro hc.isCompact fun z hz => by simp [hz0 z hz])
  have i3 : Integrable fun z => 8 * (‖wirtinger (fun w => (χ w : ℂ)) z‖ ^ 2 * ‖g z‖ ^ 2) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (.intro hc.isCompact fun z hz => by simp [hz1 z hz])
  have i4 : Integrable fun z => χ z ^ 2 * (2 * ‖wirtingerBar g z‖ ^ 2 + m z * ‖g z‖ ^ 2) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (.intro hc.isCompact fun z hz => by simp [hz0 z hz])
  have h3 := integral_mono i4 ((i1.fun_add i2).fun_add i3) fun z => by
    have e1 : ⟪2 * wirtingerBar g z, ζ z⟫ = χ z ^ 2 * (4 * ‖wirtingerBar g z‖ ^ 2) := by
      simp only [ζ, ← real_smul, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_mul,
        Complex.norm_ofNat]
      ring
    have e2 : ⟪g z, (χ z : ℂ) ^ 2 * (m z * g z)⟫ = χ z ^ 2 * (m z * ‖g z‖ ^ 2) := by
      rw [← ofReal_pow, ← real_smul, ← real_smul, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq]
    have e3 := neg_le_of_abs_le (abs_real_inner_le_norm (g z)
      (4 * (χ z * wirtinger (fun w => (χ w : ℂ)) z * (2 * wirtingerBar g z))))
    simp only [norm_mul, Complex.norm_ofNat, norm_real, Real.norm_eq_abs] at e3
    dsimp only
    rw [e1, inner_add_right, e2]
    nlinarith [sq_nonneg (|χ z| * ‖wirtingerBar g z‖ -
      2 * (‖wirtinger (fun w => (χ w : ℂ)) z‖ * ‖g z‖)), sq_abs (χ z)]
  rwa [integral_add (i1.fun_add i2) i3, integral_add i1 i2, h, neg_add_cancel, zero_add] at h3

/-- A solution of `4 ∂∂̄ g = m g`, with `m ≥ 0` bounded below at infinity, vanishes if `m |g|²` is
integrable. -/
theorem eq_zero_of_wirtinger_wirtingerBar {g : ℂ → ℂ} {m : ℂ → ℝ} {c R : ℝ} (hg : ContDiff ℝ ∞ g)
    (hm : Continuous m) (hm0 : ∀ z, 0 ≤ m z)
    (he : ∀ z, 4 * wirtinger (wirtingerBar g) z = m z * g z) (hc : 0 < c)
    (hR : ∀ z, R ≤ ‖z‖ → c ≤ m z) (hi : Integrable fun z => m z * ‖g z‖ ^ 2) (z : ℂ) :
    2 * ‖wirtingerBar g z‖ ^ 2 + m z * ‖g z‖ ^ 2 = 0 := by
  obtain ⟨χ, C, hχ⟩ := exists_cutoff_sequence
  have hcg := hg.continuous
  have hcw := (contDiff_wirtinger hg).2.continuous
  set F : ℂ → ℝ := fun z => 2 * ‖wirtingerBar g z‖ ^ 2 + m z * ‖g z‖ ^ 2
  have hF : Continuous F := by fun_prop
  have hF0 : ∀ z, 0 ≤ F z := fun z =>
    add_nonneg (by positivity) (mul_nonneg (hm0 z) (by positivity))
  have hFχ : ∀ n, Continuous fun z => χ n z ^ 2 * F z := fun n =>
    ((hχ n).1.continuous.pow 2).mul hF
  have hFc : ∀ n, HasCompactSupport fun z => χ n z ^ 2 * F z := fun n =>
    .intro (hχ n).2.1.isCompact fun z hz => by simp [image_eq_zero_of_notMem_tsupport hz]
  -- the integrals tend to zero
  have h1 : ∀ n : ℕ, R ≤ n → ∫ z, χ n z ^ 2 * F z ≤
      8 * (C / (n + 1)) ^ 2 / c * ∫ z, m z * ‖g z‖ ^ 2 := fun n hn => by
    refine (integral_cutoff_le hg hm he (hχ n).1 (hχ n).2.1).trans ?_
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun z => by positivity) (hi.const_mul _)
      (ae_of_all _ fun z => ?_)
    dsimp only
    rcases lt_or_ge ‖z‖ (n + 1) with hz | hz
    · have h2 : wirtinger (fun w => (χ n w : ℂ)) z = 0 := by
        rw [(wirtinger_congr (g := fun _ => 1) ?_).1]
        · simp [wirtinger]
        · filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with w hw
          rw [(hχ n).2.2.2.1 w (le_of_lt hw), ofReal_one]
      rw [h2, norm_zero, zero_pow two_ne_zero, zero_mul, mul_zero]
      have := hm0 z
      positivity
    · have h2 := hR z (hn.trans (by linarith))
      have h3 := pow_le_pow_left₀ (norm_nonneg _) ((hχ n).2.2.2.2.1 z) 2
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      have h4 := mul_le_mul h3 (mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖g z‖)) (by positivity)
        (by positivity)
      linarith
  have h2 : ∀ k, ∫ z, χ k z ^ 2 * F z ≤ 0 := fun k => by
    obtain ⟨r, hr⟩ := (hχ k).2.1.isCompact.isBounded.subset_closedBall 0
    have h3 : Tendsto (fun n : ℕ => 8 * (C / (n + 1 : ℝ)) ^ 2 / c * ∫ z, m z * ‖g z‖ ^ 2) atTop
        (𝓝 (8 * 0 ^ 2 / c * ∫ z, m z * ‖g z‖ ^ 2)) :=
      (((((tendsto_const_div_atTop_nhds_zero_nat C).comp (tendsto_add_atTop_nat 1)).congr
        fun n => by simp).pow 2).const_mul 8).div_const c |>.mul_const _
    rw [zero_pow two_ne_zero, mul_zero, zero_div, zero_mul] at h3
    refine ge_of_tendsto h3 ?_
    filter_upwards [eventually_ge_atTop ⌈max r R⌉₊] with n hn
    have hn' := Nat.ceil_le.1 hn
    refine (integral_mono ((hFχ k).integrable_of_hasCompactSupport (hFc k))
      ((hFχ n).integrable_of_hasCompactSupport (hFc n)) fun z => ?_).trans
        (h1 n ((le_max_right _ _).trans hn'))
    refine mul_le_mul_of_nonneg_right ?_ (hF0 z)
    by_cases hz : z ∈ tsupport (χ k)
    · have h4 := mem_closedBall_zero_iff.1 (hr hz)
      rw [(hχ n).2.2.2.1 z (by linarith [(le_max_left r R).trans hn']), one_pow]
      exact pow_le_one₀ ((hχ k).2.2.1 z).1 ((hχ k).2.2.1 z).2
    · rw [image_eq_zero_of_notMem_tsupport hz, zero_pow two_ne_zero]
      positivity
  by_contra h0
  obtain ⟨k, hk⟩ := exists_nat_ge ‖z‖
  refine (h2 k).not_gt ((hFχ k).integral_pos_of_hasCompactSupport_nonneg_nonzero (hFc k)
    (fun z => mul_nonneg (sq_nonneg _) (hF0 z)) (x := z) ?_)
  rw [(hχ k).2.2.2.1 z (by linarith), one_pow, one_mul]
  exact h0

/-- The operator `D₁ + i D₂` of a vortex, cut off. -/
theorem IsVortex.norm_dbar_cutoff_le (h : IsVortex κ q α) (hκ : 0 ≤ κ) {χ : ℂ → ℝ}
    (hχ : DifferentiableAt ℝ (fun w => (χ w : ℂ)) z) (h01 : χ z ∈ Set.Icc 0 1) :
    0 ≤ (wirtinger q z).im ∧ ‖dbar q (fun w => χ w * α w) z‖ ^ 2 +
      4 * (wirtinger q z).im * ‖χ z * α z‖ ^ 2 ≤
        4 * ‖wirtinger (fun w => (χ w : ℂ)) z‖ ^ 2 + 2 * κ * (1 - ‖α z‖ ^ 2) := by
  have h2 := h.curvature_eq z
  have h3 : ‖α z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (h.norm_le_one z)
  have h4 : 0 ≤ (wirtinger q z).im := by nlinarith
  refine ⟨h4, ?_⟩
  have h5 : dbar q (fun w => χ w * α w) z = 2 * wirtingerBar (fun w => (χ w : ℂ)) z * α z := by
    have h6 := h.dbar_eq_zero z
    rw [dbar] at h6
    rw [dbar, (wirtinger_mul hχ (h.contDiff_section.differentiable (by simp) z)).2]
    linear_combination χ z * h6
  have h6 : ‖wirtinger (fun w => (χ w : ℂ)) z‖ = ‖wirtingerBar (fun w => (χ w : ℂ)) z‖ := by
    have := (wirtinger_conj hχ).1
    simp only [conj_ofReal] at this
    rw [this, norm_conj]
  have h7 : χ z ^ 2 * ‖α z‖ ^ 2 ≤ 1 :=
    mul_le_one₀ (pow_le_one₀ h01.1 h01.2) (by positivity) h3
  rw [h5, h6, norm_mul, norm_mul, norm_mul, norm_real, Real.norm_eq_abs, Complex.norm_ofNat,
    mul_pow, mul_pow, mul_pow, sq_abs]
  have h8 := mul_le_mul_of_nonneg_left h3 (sq_nonneg ‖wirtingerBar (fun w => (χ w : ℂ)) z‖)
  have h9 := mul_le_mul_of_nonneg_left h7 h4
  linarith

/-- **The covariant derivative of a vortex is square integrable.** -/
theorem IsVortex.integrable_norm_sq_del (h : IsVortex κ q α) (hκ : 0 ≤ κ) :
    Integrable fun z => ‖del q α z‖ ^ 2 := by
  obtain ⟨χ, C, hχ⟩ := exists_cutoff_sequence
  have hq := h.contDiff_connection
  have hα := h.contDiff_section
  have hc : Continuous fun z => ‖del q α z‖ ^ 2 := (contDiff_dbar hq hα).2.continuous.norm.pow 2
  refine AECover.integrable_of_integral_bounded_of_nonneg_ae
    (aecover_closedBall (x := (0 : ℂ)) tendsto_natCast_atTop_atTop)
    (4 * C + 2 * κ * ∫ z, (1 - ‖α z‖ ^ 2))
    (fun n => hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
    (ae_of_all _ fun z => by positivity) (Eventually.of_forall fun n => ?_)
  obtain ⟨h1, h2, h3, h4, -, h5⟩ := hχ n
  generalize χ n = f at *
  have hf : ContDiff ℝ ∞ fun z => (f z : ℂ) := ofRealCLM.contDiff.comp h1
  have hη : ContDiff ℝ ∞ fun z => f z * α z := hf.mul hα
  have hηc : HasCompactSupport fun z => f z * α z :=
    .intro h2.isCompact fun z hz => by simp [image_eq_zero_of_notMem_tsupport hz]
  have hd : ∀ z ∈ Metric.closedBall (0 : ℂ) n, ‖del q α z‖ ^ 2 =
      ‖del q (fun w => f w * α w) z‖ ^ 2 := fun z hz => by
    have h6 : (fun w => f w * α w) =ᶠ[𝓝 z] α := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
        ((mem_closedBall_zero_iff.1 hz).trans_lt (lt_add_one _))] with w hw
      rw [h4 w (le_of_lt hw), ofReal_one, one_mul]
    rw [del, del, (wirtinger_congr h6).1, h6.eq_of_nhds]
  have hi : Integrable fun z => ‖del q (fun w => f w * α w) z‖ ^ 2 :=
    ((contDiff_dbar hq hη).2.continuous.norm.pow 2).integrable_of_hasCompactSupport
      (.intro hηc.isCompact fun z hz => by simp [dbar_of_notMem_tsupport (q := q) hz])
  have hfc : HasCompactSupport fun z => (f z : ℂ) := h2.comp_left (g := ofReal) ofReal_zero
  have hwi : Integrable fun z => ‖wirtinger (fun w => (f w : ℂ)) z‖ ^ 2 :=
    ((contDiff_wirtinger hf).1.continuous.norm.pow 2).integrable_of_hasCompactSupport
      (.intro hfc.isCompact fun z hz => by simp [(wirtinger_of_notMem_tsupport hz).1])
  have hle := fun z => h.norm_dbar_cutoff_le hκ (hf.differentiable (by simp) z) (h3 z)
  rw [setIntegral_congr_fun measurableSet_closedBall hd]
  refine (setIntegral_le_integral hi (ae_of_all _ fun z => by positivity)).trans ?_
  rw [integral_norm_sq_del hq hη hηc]
  refine (integral_mono_of_nonneg (ae_of_all _ fun z => ?_)
    ((hwi.const_mul 4).fun_add (h.integrable.const_mul (2 * κ)))
      (ae_of_all _ fun z => (hle z).2)).trans ?_
  · have := (hle z).1
    positivity
  · rw [integral_add (hwi.const_mul 4) (h.integrable.const_mul _), integral_const_mul,
      integral_const_mul]
    linarith

end SeibergWitten.PlaneVortex
