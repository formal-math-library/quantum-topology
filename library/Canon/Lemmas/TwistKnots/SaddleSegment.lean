import Canon.Lemmas.SixJ.Laplace
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The saddle point method on a segment

An integral of `g N t * exp (N φ t)` over a segment on which the real part of `φ` has its only
maximum `φ 0 = 0` in the interior, with a nondegenerate second derivative.  The factor `g N` is
bounded and has a limit different from zero at the maximum, and the ends of the segment may move.

## Main results

* `KashaevVolumeConjecture.TwistKnots.isLittleO_of_critical`: the expansion at a critical point.
* `KashaevVolumeConjecture.TwistKnots.tendsto_sqrt_mul_integral`: the limit.
-/

noncomputable section

open MeasureTheory Filter Topology Set Asymptotics
open scoped Real

namespace KashaevVolumeConjecture.TwistKnots

/-- At a critical point a holomorphic function differs from its value by half the second derivative
times the square, up to a smaller term. -/
theorem isLittleO_of_critical {f f' : ℂ → ℂ} {u k : ℂ} (hf : ∀ᶠ z in 𝓝 u, HasDerivAt f (f' z) z)
    (h0 : f' u = 0) (hk : HasDerivAt f' k u) :
    (fun z => f (u + z) - f u - k / 2 * z ^ 2) =o[𝓝 0] fun z => z ^ 2 := by
  rw [isLittleO_iff]
  intro ε hε
  have h1 := isLittleO_iff.1 (hasDerivAt_iff_isLittleO_nhds_zero.1 hk) hε
  have h2 : ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt f (f' (u + z)) (u + z) := by
    have : Tendsto (fun z => u + z) (𝓝 0) (𝓝 u) := by
      simpa using (continuous_const_add u).tendsto 0
    exact this.eventually hf
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and h2)
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hδ] with z hz
  have hsub : Metric.closedBall (0 : ℂ) ‖z‖ ⊆ Metric.ball 0 δ :=
    Metric.closedBall_subset_ball (by simpa using hz)
  have h := (convex_closedBall (0 : ℂ) ‖z‖).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun z => f (u + z) - f u - k / 2 * z ^ 2) (f' := fun z => f' (u + z) - k * z)
    (C := ε * ‖z‖) (x := 0) (y := z) (fun w hw => ?_) (fun w hw => ?_) (by simp) (by simp)
  · simpa [sq, mul_assoc] using h
  · have h3 := ((hball w (hsub hw)).2.comp_const_add u w).sub_const (f u)
    refine ((h3.sub ((hasDerivAt_pow 2 w).const_mul (k / 2))).congr_deriv ?_).hasDerivWithinAt
    push_cast
    ring
  · have h3 := (hball w (hsub hw)).1
    rw [h0, sub_zero, smul_eq_mul, mul_comm w] at h3
    exact h3.trans (mul_le_mul_of_nonneg_left (by simpa using hw) hε.le)

/-- **The saddle point method on a segment.** -/
theorem tendsto_sqrt_mul_integral {φ : ℝ → ℂ} {σ : ℂ} (hσ : 0 < σ.re) {A B : ℝ}
    (hφ : ContinuousOn φ (Icc A B))
    (h2 : (fun t : ℝ => φ t + σ / 2 * (t : ℂ) ^ 2) =o[𝓝 0] fun t => t ^ 2)
    (hneg : ∀ t ∈ Icc A B, t ≠ 0 → (φ t).re < 0) {g : ℕ → ℝ → ℂ} {G : ℂ} {M : ℝ}
    (hg : ∀ᶠ N in atTop, ContinuousOn (g N) (Icc A B))
    (hM : ∀ᶠ N in atTop, ∀ t ∈ Icc A B, ‖g N t‖ ≤ M)
    (hlim : ∀ t : ℕ → ℝ, Tendsto t atTop (𝓝 0) → Tendsto (fun N => g N (t N)) atTop (𝓝 G))
    (hG : G ≠ 0) {a b : ℕ → ℝ} {a₀ b₀ : ℝ} (ha : Tendsto a atTop (𝓝 a₀))
    (hb : Tendsto b atTop (𝓝 b₀)) (ha₀ : a₀ ∈ Ioo A 0) (hb₀ : b₀ ∈ Ioo 0 B) :
    Tendsto (fun N : ℕ => (√N : ℂ) * ∫ t in a N..b N, g N t * Complex.exp (N * φ t)) atTop
      (𝓝 (G * (2 * π / σ) ^ (1 / 2 : ℂ))) := by
  -- the window around the maximum
  obtain ⟨w, hw, hwa, hwb, hquad⟩ : ∃ w : ℝ, 0 < w ∧ a₀ < -w ∧ w < b₀ ∧
      ∀ t ∈ Icc (-w) w, (φ t).re ≤ -(σ.re / 4 * t ^ 2) := by
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1
      (isLittleO_iff.1 h2 (c := σ.re / 4) (by positivity))
    refine ⟨min (δ / 2) (min (-a₀ / 2) (b₀ / 2)), ?_, ?_, ?_, fun t ht => ?_⟩
    · exact lt_min (half_pos hδ) (lt_min (by linarith [ha₀.2]) (half_pos hb₀.1))
    · have := (min_le_right (δ / 2) (min (-a₀ / 2) (b₀ / 2))).trans (min_le_left _ _)
      linarith [ha₀.2]
    · have := (min_le_right (δ / 2) (min (-a₀ / 2) (b₀ / 2))).trans (min_le_right _ _)
      linarith [hb₀.1]
    · have h3 := (abs_le.2 ht).trans (min_le_left _ _)
      have h4 := hball t (by rw [mem_ball_zero_iff, Real.norm_eq_abs]; linarith)
      have h5 := (Complex.re_le_norm _).trans h4
      have h6 : (φ t + σ / 2 * (t : ℂ) ^ 2).re = (φ t).re + σ.re / 2 * t ^ 2 := by
        rw [Complex.add_re, ← Complex.ofReal_pow, Complex.re_mul_ofReal]
        simp
      rw [h6, Real.norm_of_nonneg (sq_nonneg t)] at h5
      linarith
  have hA : A < -w := ha₀.1.trans hwa
  have hB : w < B := hwb.trans hb₀.2
  have hsub : Icc (-w) w ⊆ Icc A B := Icc_subset_Icc hA.le hB.le
  have h0 : (0 : ℝ) ∈ Icc A B := ⟨by linarith, by linarith⟩
  -- away from the maximum
  obtain ⟨c, hc, haway⟩ : ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Icc A B, w ≤ |t| → (φ t).re ≤ -c := by
    have hK : IsCompact (Icc A B ∩ {t | w ≤ |t|}) :=
      isCompact_Icc.inter_right (isClosed_le continuous_const continuous_abs)
    obtain ⟨t, ht, hmax⟩ := hK.exists_isMaxOn
      ⟨A, ⟨le_rfl, by linarith⟩, by rw [mem_ofPred_eq, abs_of_neg (by linarith)]; linarith⟩
      ((Complex.continuous_re.comp_continuousOn hφ).mono inter_subset_left)
    refine ⟨-(φ t).re, neg_pos.2 (hneg t ht.1 fun h => ?_), fun s hs hws => ?_⟩
    · have := ht.2
      rw [mem_ofPred_eq, h, abs_zero] at this
      linarith
    · rw [neg_neg]
      exact hmax ⟨hs, hws⟩
  have hM0 : 0 ≤ M := by
    obtain ⟨N, hN⟩ := hM.exists
    exact (norm_nonneg _).trans (hN 0 h0)
  have hint : ∀ᶠ N : ℕ in atTop, ContinuousOn (fun t => g N t * Complex.exp (N * φ t)) (Icc A B) :=
    hg.mono fun N hN => hN.mul (continuousOn_const.mul hφ).cexp
  have hexp : ∀ (N : ℕ) (t x : ℝ), (φ t).re ≤ x → ‖Complex.exp (N * φ t)‖ ≤ Real.exp (N * x) :=
    fun N t x h => by
      rw [Complex.norm_exp, ← Complex.ofReal_natCast, Complex.re_ofReal_mul]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg N))
  -- the middle
  have hmid : Tendsto (fun N : ℕ => (√N : ℂ) * ∫ t in -w..w, g N t * Complex.exp (N * φ t)) atTop
      (𝓝 (G * (2 * π / σ) ^ (1 / 2 : ℂ))) := by
    have h := (SixJ.tendsto_laplace (G := fun N t => G⁻¹ * (g N t * Complex.exp (N * φ t))) hσ hw
      (C := ‖G⁻¹‖ * M) (c := σ.re / 4) (by positivity) (by positivity) ?_ ?_ ?_).const_mul G
    · refine h.congr fun N => ?_
      rw [intervalIntegral.integral_const_mul]
      field_simp
    · exact hint.mono fun N hN => continuousOn_const.mul (hN.mono hsub)
    · filter_upwards [hM] with N hN t ht
      rw [norm_mul, norm_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul (hN t (hsub ht)) ?_ (norm_nonneg _) hM0)
        (norm_nonneg _)
      refine (hexp N t _ (hquad t ht)).trans_eq ?_
      ring_nf
    · intro s
      have ht : Tendsto (fun N : ℕ => s / √N) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      have hsq : ∀ᶠ N : ℕ in atTop, (N : ℝ) * (s / √N) ^ 2 = s ^ 2 := by
        filter_upwards [eventually_gt_atTop 0] with N hN
        have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
        rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg N), mul_div_cancel₀ _ this]
      have h4 : Tendsto (fun N : ℕ => (N : ℂ) * (φ (s / √N) + σ / 2 * ((s / √N : ℝ) : ℂ) ^ 2))
          atTop (𝓝 0) := by
        refine IsLittleO.tendsto_zero_of_tendsto (v := fun N : ℕ => (N : ℝ) * (s / √N) ^ 2)
          (y := s ^ 2) ?_ (tendsto_const_nhds.congr' (hsq.mono fun N hN => hN.symm))
        refine IsBigO.mul_isLittleO (isBigO_of_le _ fun N => by simp) (h2.comp_tendsto ht)
      have h5 : Tendsto (fun N : ℕ => (N : ℂ) * φ (s / √N)) atTop (𝓝 (-(σ / 2) * s ^ 2)) := by
        have h6 := h4.add (tendsto_const_nhds (x := -(σ / 2) * (s : ℂ) ^ 2))
        rw [zero_add] at h6
        refine h6.congr' ?_
        filter_upwards [hsq] with N hN
        have : (N : ℂ) * ((s / √N : ℝ) : ℂ) ^ 2 = (s : ℂ) ^ 2 := by exact_mod_cast hN
        linear_combination σ / 2 * this
      have h6 := ((hlim _ ht).mul h5.cexp).const_mul G⁻¹
      rwa [inv_mul_cancel_left₀ hG] at h6
  -- the ends
  have hend : Tendsto (fun N : ℕ => (√N : ℂ) * ((∫ t in a N..-w, g N t * Complex.exp (N * φ t)) +
      ∫ t in w..b N, g N t * Complex.exp (N * φ t))) atTop (𝓝 0) := by
    have hzero : Tendsto (fun N : ℕ => √N * (M * Real.exp (N * -c) * (2 * (B - A)))) atTop
        (𝓝 0) := by
      have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / 2) c hc).comp
        tendsto_natCast_atTop_atTop).mul_const (M * (2 * (B - A)))
      rw [zero_mul] at h
      refine h.congr fun N => ?_
      simp only [Function.comp_apply, Real.sqrt_eq_rpow]
      ring_nf
    refine squeeze_zero_norm' ?_ hzero
    filter_upwards [hM, ha.eventually (Ioo_mem_nhds ha₀.1 hwa),
      hb.eventually (Ioo_mem_nhds hwb hb₀.2)] with N hN haN hbN
    have hle : ∀ x ∈ Icc A B, ∀ y ∈ Icc A B, x ≤ y → (∀ t ∈ Ioc x y, w ≤ |t|) →
        ‖∫ t in x..y, g N t * Complex.exp (N * φ t)‖ ≤ M * Real.exp (N * -c) * (B - A) := by
      intro x hx y hy hxy hw'
      refine (intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_).trans
        (mul_le_mul_of_nonneg_left ?_ (by positivity))
      · rw [uIoc_of_le hxy] at ht
        have htm : t ∈ Icc A B := ⟨hx.1.trans ht.1.le, ht.2.trans hy.2⟩
        rw [norm_mul]
        exact mul_le_mul (hN t htm) (hexp N t _ (haway t htm (hw' t ht))) (norm_nonneg _) hM0
      · rw [abs_of_nonneg (sub_nonneg.2 hxy)]
        linarith [hx.1, hy.2]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine mul_le_mul_of_nonneg_left ((norm_add_le_of_le
      (hle _ ⟨haN.1.le, by linarith [haN.2]⟩ _ (hsub ⟨le_rfl, by linarith⟩) haN.2.le fun t ht => ?_)
      (hle _ (hsub ⟨by linarith, le_rfl⟩) _ ⟨by linarith [hbN.1], hbN.2.le⟩ hbN.1.le
        fun t ht => ?_)).trans_eq (by ring)) (Real.sqrt_nonneg _)
    · rw [abs_of_neg (by linarith [ht.2])]
      linarith [ht.2]
    · exact ht.1.le.trans (le_abs_self t)
  have hsum := hmid.add hend
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [hint, ha.eventually (Ioo_mem_nhds ha₀.1 hwa),
    hb.eventually (Ioo_mem_nhds hwb hb₀.2)] with N hN haN hbN
  have hi : ∀ x ∈ Icc A B, ∀ y ∈ Icc A B, IntervalIntegrable
      (fun t => g N t * Complex.exp (N * φ t)) volume x y := fun x hx y hy =>
    (hN.mono (uIcc_subset_Icc hx hy)).intervalIntegrable
  have ma : a N ∈ Icc A B := ⟨haN.1.le, by linarith [haN.2]⟩
  have mb : b N ∈ Icc A B := ⟨by linarith [hbN.1], hbN.2.le⟩
  have mw : -w ∈ Icc A B := hsub ⟨le_rfl, by linarith⟩
  have mw' : w ∈ Icc A B := hsub ⟨by linarith, le_rfl⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi _ ma _ mw) (hi _ mw _ mb),
    ← intervalIntegral.integral_add_adjacent_intervals (hi _ mw _ mw') (hi _ mw' _ mb)]
  ring

end KashaevVolumeConjecture.TwistKnots

end
