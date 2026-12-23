/-
The asymptotics of Racah's sum at a Euclidean scaling.
-/
import Canon.Lemmas.SixJ.Integrand
import Canon.Lemmas.SixJ.Laplace

/-!
# The asymptotics of Racah's sum

The path of integration of the contour integral is moved onto the horizontal segment through the
saddle point and, beside it, close to the ridge, where the height is smaller.  Laplace's method on
the segment gives the asymptotics of Racah's sum.
-/

noncomputable section

open Complex Filter Topology Set MeasureTheory intervalIntegral
open scoped Real

namespace SixJ

variable {T : Fin 4 → ℕ} {Q : Fin 3 → ℕ}

/-- The face sums or pair sums as real numbers. -/
abbrev castR {n : ℕ} (f : Fin n → ℕ) : Fin n → ℝ := fun i => (f i : ℝ)

theorem differentiableOn_integrand (k : ℕ) :
    DifferentiableOn ℂ (integrand T Q k) {z | 0 ≤ z.re ∧ 0 < z.im} := by
  intro z hz
  rcases k.eq_zero_or_pos with rfl | hk
  · refine (differentiableWithinAt_const (c :=
        (0 : ℂ))).congr (fun w _ => ?_) ?_ <;> simp [integrand]
  have hs : Complex.sin (π * (k * z)) ≠ 0 :=
    sin_pi_mul_ne_zero_of_im_ne_zero (by simp [hk.ne', hz.2.ne'])
  have hm : -1 < ((k : ℂ) * z).re := by
    have : 0 ≤ (k : ℝ) * z.re := mul_nonneg k.cast_nonneg hz.1
    simp
    linarith
  have hF : DifferentiableAt ℂ (fun z => summand T Q k (k * z)) z :=
    ((differentiableOn_summand (T := T) (Q := Q) k).differentiableAt
      ((isOpen_lt continuous_const continuous_re).mem_nhds hm)).comp z (by fun_prop)
  exact (((hF.const_mul _).fun_div (by fun_prop) hs).const_mul _).differentiableWithinAt

theorem continuous_horizontal (y : ℝ) : Continuous fun x : ℝ => (x : ℂ) + y * I := by fun_prop

theorem continuous_vertical (x : ℝ) : Continuous fun y : ℝ => (x : ℂ) + y * I := by fun_prop

/-- Near the saddle point the height along the horizontal line is below a parabola. -/
theorem exists_height_le_quadratic {z₀ : ℂ} (hz : 0 < z₀.im) (h1 : slope₁ (castR T) (castR Q) z₀ =
    0)
    (h2 : (slope₂ (castR T) (castR Q) z₀).re < 0) :
    ∃ w c, 0 < w ∧ 0 < c ∧
      ∀ t : ℝ, t ∈ Icc (-w) w → height (castR T) (castR Q) (z₀ + t) ≤ height (castR T)
          (castR Q) z₀ - c * t ^ 2 := by
  have hcont : ContinuousAt (fun t : ℝ => (slope₂ (castR T) (castR Q) (z₀ + t)).re) 0 := by
    have hi : ∀ r : ℂ, r.im = 0 → z₀ - r ≠ 0 := fun r hr h => by
      have := congrArg im h
      simp [hr] at this
      linarith
    have : ContinuousAt (slope₂ (castR T) (castR Q)) z₀ := by
      unfold slope₂
      refine ((continuousAt_id.inv₀ (by simpa using hi 0 (by simp))).sub
        (tendsto_finsetSum _ fun a _ => ((continuousAt_id.sub continuousAt_const).inv₀
          (hi _ (by simp))))).sub
        (tendsto_finsetSum _ fun b _ => ((continuousAt_const.sub continuousAt_id).inv₀ ?_))
      exact fun h => hi _ (show (((Q b : ℕ) : ℝ) : ℂ).im = 0 by simp) (by
        rw [← neg_sub] at h; exact neg_eq_zero.1 h)
    exact continuous_re.continuousAt.comp
      (this.comp_of_eq (by fun_prop) (by simp))
  set c := -(slope₂ (castR T) (castR Q) z₀).re / 4 with hc
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1
    (hcont.eventually (Iio_mem_nhds (show (slope₂ (castR T) (castR Q) (z₀ + (0 : ℝ))).re < -(2 *
        c) by
      simp [hc]; linarith)))
  refine ⟨r / 2, c, half_pos hr, by simp [hc]; linarith, fun t ht => ?_⟩
  have him : ∀ s : ℝ, 0 < (z₀ + s).im := fun s => by simpa using hz
  have hline : ∀ s : ℝ, HasDerivAt (fun s : ℝ => z₀ + s) 1 s := fun s => by
    simpa using (ofRealCLM.hasDerivAt (x := s)).const_add z₀
  have hp : ∀ s : ℝ, HasDerivAt (fun s : ℝ => height (castR T) (castR Q) (z₀ + s) + c * s ^ 2)
      ((slope₁ (castR T) (castR Q) (z₀ + s)).re + 2 * c * s) s := fun s => by
    have := reCLM.hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_phase (T := (castR T)) (Q := (castR Q)) (him s)).scomp s (hline s))
    refine ((this.congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)).add
      (((hasDerivAt_pow 2 s).const_mul c))).congr_deriv (by simp; ring)
    simpa using height_eq_re_phase (T := (castR T)) (Q := (castR Q)) (him v)
  have hq : ∀ s : ℝ, HasDerivAt (fun s : ℝ => (slope₁ (castR T) (castR Q) (z₀ + s)).re + 2 * c * s)
      ((slope₂ (castR T) (castR Q) (z₀ + s)).re + 2 * c) s := fun s => by
    have := reCLM.hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_slope₁ (T := (castR T)) (Q := (castR Q)) (him s)).scomp s (hline s))
    refine (this.add ((hasDerivAt_id s).const_mul (2 * c))).congr_deriv (by simp)
  have hanti : AntitoneOn (fun s : ℝ => (slope₁ (castR T) (castR Q) (z₀ + s)).re + 2 * c * s)
      (Icc (-(r / 2)) (r / 2)) :=
    antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun s _ => (hq s).continuousAt.continuousWithinAt)
      (fun s _ => (hq s).differentiableAt.differentiableWithinAt) fun s hs => by
        rw [interior_Icc] at hs
        rw [(hq s).deriv]
        have := hball (y := s) (by simp [abs_lt]; constructor <;> linarith [hs.1, hs.2])
        simp at this ⊢
        linarith
  have h0 : (0 : ℝ) ∈ Icc (-(r / 2)) (r / 2) := by constructor <;> linarith
  have hle : height (castR T) (castR Q) (z₀ + t) + c * t ^ 2 ≤ height (castR T) (castR Q) z₀ := by
    have hg0 : (slope₁ (castR T) (castR Q) (z₀ + ((0 : ℝ) : ℂ))).re + 2 * c * 0 = 0 := by simp [h1]
    rcases le_total t 0 with h | h
    · have := monotoneOn_of_deriv_nonneg (convex_Icc t 0)
        (fun s _ => (hp s).continuousAt.continuousWithinAt)
        (fun s _ => (hp s).differentiableAt.differentiableWithinAt) (fun s hs => by
          rw [interior_Icc] at hs
          rw [(hp s).deriv, ← hg0]
          exact hanti ⟨ht.1.trans hs.1.le, by linarith [hs.2]⟩ h0 hs.2.le)
        (left_mem_Icc.2 h) (right_mem_Icc.2 h) h
      simpa using this
    · have := antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
        (fun s _ => (hp s).continuousAt.continuousWithinAt)
        (fun s _ => (hp s).differentiableAt.differentiableWithinAt) (fun s hs => by
          rw [interior_Icc] at hs
          rw [(hp s).deriv, ← hg0]
          exact hanti h0 ⟨by linarith [hs.1], hs.2.le.trans ht.2⟩ hs.1.le)
        (left_mem_Icc.2 h) (right_mem_Icc.2 h) h
      simpa using this
  linarith

/-- Second order expansion of the exponent at the saddle point. -/
theorem tendsto_phase_quadratic {z₀ : ℂ} (hz : 0 < z₀.im) (h1 : slope₁ (castR T) (castR Q) z₀ = 0)
    (s : ℝ) :
    Tendsto (fun k : ℕ => (k : ℂ) * (phase (castR T) (castR Q) (z₀ + (s / √k : ℝ)) - phase (castR T)
        (castR Q) z₀)) atTop
      (𝓝 (slope₂ (castR T) (castR Q) z₀ / 2 * s ^ 2)) := by
  set g := fun t : ℝ => phase (castR T) (castR Q) (z₀ + t) - slope₂ (castR T) (castR Q) z₀ / 2 *
      (t : ℂ) ^ 2 with hg
  have him : ∀ t : ℝ, 0 < (z₀ + t).im := fun t => by simpa using hz
  have hline : ∀ t : ℝ, HasDerivAt (fun t : ℝ => z₀ + t) 1 t := fun t => by
    simpa using (ofRealCLM.hasDerivAt (x := t)).const_add z₀
  have hder : ∀ t : ℝ, HasDerivAt g (slope₁ (castR T) (castR Q) (z₀ + t) - slope₂ (castR T)
      (castR Q) z₀ * t) t := fun t => by
    have h := (hasDerivAt_phase (T := (castR T)) (Q := (castR Q)) (him t)).scomp t (hline t)
    refine (h.sub ((((hasDerivAt_id t).ofReal_comp).pow 2).const_mul
      (slope₂ (castR T) (castR Q) z₀ / 2))).congr_deriv ?_
    simp
    ring
  have hsmall : (fun t => g t - g 0) =o[𝓝[univ] 0] fun t : ℝ => (t - 0) ^ (1 + 1) :=
    convex_univ.isLittleO_pow_succ_real (mem_univ _) (fun t _ => (hder t).hasDerivWithinAt) (by
      have hz' : 0 < (z₀ + ((0 : ℝ) : ℂ)).im := him 0
      have h := (hasDerivAt_iff_isLittleO.1
        ((hasDerivAt_slope₁ (T := (castR T)) (Q := (castR Q)) hz').scomp (0 : ℝ) (hline 0)))
      rw [nhdsWithin_univ]
      simpa [h1, mul_comm] using h)
  rw [nhdsWithin_univ] at hsmall
  simp only [sub_zero] at hsmall
  have ht : Tendsto (fun k : ℕ => s / √(k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h2 : Tendsto (fun k : ℕ => (k : ℝ) * ‖g (s / √(k : ℝ)) - g 0‖) atTop (𝓝 0) := by
    rcases eq_or_ne s 0 with rfl | hs
    · simp
    have h := ((hsmall.comp_tendsto ht).norm_left.tendsto_div_nhds_zero).const_mul (s ^ 2)
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
    simp only [Function.comp_apply, div_pow, Real.sq_sqrt hk'.le, show 1 + 1 = 2 from rfl]
    field_simp
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have e : (k : ℂ) * ((s / √(k : ℝ) : ℝ) : ℂ) ^ 2 = (s : ℂ) ^ 2 := by
    rw [← ofReal_pow, div_pow, Real.sq_sqrt hk'.le, ← ofReal_natCast, ← ofReal_mul,
      mul_div_cancel₀ _ hk'.ne', ofReal_pow]
  rw [show (k : ℝ) * ‖g (s / √(k : ℝ)) - g 0‖ = ‖(k : ℂ) * (g (s / √(k : ℝ)) - g 0)‖ by simp]
  congr 1
  simp only [hg, ofReal_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, sub_zero]
  linear_combination -(slope₂ (castR T) (castR Q) z₀ / 2) * e

theorem eventually_bound_isLittleO (C δ r : ℝ) (hδ : 0 < δ) :
    Tendsto (fun k : ℕ => Real.exp (C * (1 + Real.log k) - δ * k) / (k : ℝ) ^ r) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => C * (1 + Real.log x) - δ * x - r * Real.log x) atTop atBot := by
    have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    have h2 : Tendsto (fun x : ℝ => C / x + (C - r) * (Real.log x / x) - δ) atTop (𝓝 (-δ)) := by
      simpa using ((tendsto_const_nhds (x := C)).div_atTop tendsto_id).add (h1.const_mul (C - r))
        |>.sub_const δ
    refine (tendsto_id.atTop_mul_neg (neg_neg_of_pos hδ) h2).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    simp only [id_eq]
    field_simp
    ring
  refine ((Real.tendsto_exp_atBot.comp h).comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  simp [Real.exp_sub, Real.rpow_def_of_pos (Nat.cast_pos.2 hk : (0 : ℝ) < k), mul_comm r]

/-- The path above the axis may be replaced by the horizontal segment through the saddle point. -/
theorem exists_norm_upperPath_sub_le (hd : RacahData (castR T) (castR Q)) {z₀ : ℂ}
    (him : z₀.im = ridge (castR T) (castR Q) z₀.re) (hz : 0 < z₀.im)
    (hmax : ∀ t ∈ Icc (T 2 : ℝ) (Q 1), t ≠ z₀.re → ridgeHeight (castR T) (castR Q) t < ridgeHeight
        (castR T) (castR Q) z₀.re)
    {w c : ℝ} (hw : 0 < w) (hwl : (T 2 : ℝ) < z₀.re - w) (hwr : z₀.re + w < Q 1) (hc : 0 < c)
    (hquad : ∀ t : ℝ, t ∈ Icc (-w) w → height (castR T) (castR Q) (z₀ + t) ≤ height (castR T)
        (castR Q) z₀ - c * t ^ 2)
    (hridge : ∀ x ∈ Icc (z₀.re - w) (z₀.re + w), z₀.im / 2 < ridge (castR T) (castR Q) x) :
    ∃ η δ C, 0 < η ∧ 0 < δ ∧ ∀ᶠ k : ℕ in atTop,
      ‖upperPath T Q k η - ∫ t in -w..w, integrand T Q k (z₀ + t)‖ ≤
        Real.exp (C * (1 + Real.log k) + k * (height (castR T) (castR Q) z₀ - δ)) := by
  set H := height (castR T) (castR Q)
  set h₀ := H z₀
  set x₁ := z₀.re - w with hx₁
  set x₂ := z₀.re + w with hx₂
  have hTQ : (T 2 : ℝ) < Q 1 := hd.T_lt_Q 2 1
  have hzeq : ridgeHeight (castR T) (castR Q) z₀.re = h₀ := by rw [ridgeHeight, ← him]
  -- a gap outside the window
  set S := Icc (T 2 : ℝ) x₁ ∪ Icc x₂ (Q 1)
  have hS : S ⊆ Icc (T 2 : ℝ) (Q 1) := by
    rintro x (hx | hx) <;> constructor <;> linarith [hx.1, hx.2]
  obtain ⟨xm, hxm, hxmax⟩ := (isCompact_Icc.union isCompact_Icc).exists_isMaxOn
    (s := S) ⟨T 2, Or.inl ⟨le_rfl, hwl.le⟩⟩ (hd.continuousOn_ridgeHeight.mono hS)
  set δ := min ((h₀ - ridgeHeight (castR T) (castR Q) xm) / 3) (c * w ^ 2 / 2)
  have hδ : 0 < δ := by
    refine lt_min (div_pos (sub_pos.2 (hzeq ▸ hmax xm (hS hxm) ?_)) three_pos) (by positivity)
    rcases hxm with h | h <;> intro he <;> linarith [h.1, h.2]
  have hgap : ∀ x ∈ S, ridgeHeight (castR T) (castR Q) x ≤ h₀ - 3 * δ := fun x hx => by
    have h1 : ridgeHeight (castR T) (castR Q) x ≤ ridgeHeight (castR T) (castR Q) xm := hxmax hx
    linarith [min_le_left ((h₀ - ridgeHeight (castR T) (castR Q) xm) / 3) (c * w ^ 2 / 2)]
  have hδw : 2 * δ ≤ c * w ^ 2 := by
    linarith [min_le_right ((h₀ - ridgeHeight (castR T) (castR Q) xm) / 3) (c * w ^ 2 / 2)]
  -- the height of the path beside the window
  obtain ⟨Y, hY⟩ := isCompact_Icc.exists_bound_of_continuousOn hd.continuousOn_ridge
  have hY0 : 0 ≤ Y := (norm_nonneg _).trans (hY _ (left_mem_Icc.2 hTQ.le))
  set box := Icc ((T 2 : ℝ) / 2) (Q 1 + 1) ×ℂ Icc 0 (Y + z₀.im + 1)
  obtain ⟨ρ, hρ, hρu⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc.reProdIm isCompact_Icc).uniformContinuousOn_of_continuous
      ((continuousOn_height (T := (castR T)) (Q :=
          (castR Q))).mono fun z (hz : z ∈ box) => hz.2.1)) δ hδ
  have hT2 : (0 : ℝ) < T 2 := hd.T_pos 2
  set η := min (ρ / 3) (min (z₀.im / 3) (min ((T 2 : ℝ) / 2) 1))
  have hη : 0 < η := lt_min (by linarith) (lt_min (by linarith) (lt_min (by linarith) one_pos))
  have hηρ : η ≤ ρ / 3 := min_le_left _ _
  have hηz : η ≤ z₀.im / 3 := (min_le_right _ _).trans (min_le_left _ _)
  have hηT : η ≤ T 2 / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hη1 : η ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  set g := fun x => max (ridge (castR T) (castR Q) x) η
  have hgS : ∀ x ∈ S, H ⟨x, g x⟩ ≤ h₀ - 2 * δ := fun x hx => by
    have h0 := (hd.ridge_spec (hS hx)).1
    have hle := (le_abs_self _).trans (hY x (hS hx))
    have hb : ∀ y, 0 ≤ y → y ≤ Y + z₀.im + 1 → (⟨x, y⟩ : ℂ) ∈ box := fun y h h' =>
      ⟨⟨by linarith [(hS hx).1], by linarith [(hS hx).2]⟩, h, h'⟩
    have := hρu ⟨x, g x⟩ (hb _ (h0.trans (le_max_left _ _)) (max_le (by linarith) (by linarith)))
      ⟨x, ridge (castR T) (castR Q) x⟩ (hb _ h0 (by linarith)) (by
        rw [Complex.dist_of_re_eq (z := ⟨x, g x⟩) (w := ⟨x, ridge (castR T) (castR Q) x⟩) rfl,
            Real.dist_eq]
        exact abs_lt.2 ⟨by linarith [le_max_left (ridge (castR T) (castR Q) x) η],
          lt_of_le_of_lt (sub_le_iff_le_add'.2 (max_le (le_add_of_nonneg_right hη.le)
            (le_add_of_nonneg_left h0))) (by linarith)⟩)
    rw [Real.dist_eq, abs_lt] at this
    have := hgap x hx
    simp only [ridgeHeight] at this
    linarith
  have hend : ∀ e ∈ ({(T 2 : ℝ), (Q 1 : ℝ)} : Set ℝ), ∀ v : ℂ, |v.re - e| ≤ η → 0 ≤ v.im →
      v.im ≤ η → H v ≤ h₀ - 2 * δ := fun e he v h1 h2 h3 => by
    have heS : e ∈ S ∧ ridge (castR T) (castR Q) e = 0 := by
      rcases he with rfl | rfl
      · exact ⟨Or.inl ⟨le_rfl, hwl.le⟩, hd.ridge_left⟩
      · exact ⟨Or.inr ⟨hwr.le, le_rfl⟩, hd.ridge_right⟩
    obtain ⟨a1, a2⟩ := abs_le.1 h1
    have := hρu v ⟨⟨by linarith [(hS heS.1).1], by linarith [(hS heS.1).2]⟩, h2, by linarith⟩
      ⟨e, 0⟩ ⟨⟨by linarith [(hS heS.1).1], by linarith [(hS heS.1).2]⟩, le_rfl, by linarith⟩ (by
        rw [Complex.dist_eq]
        refine lt_of_le_of_lt (norm_le_abs_re_add_abs_im _) ?_
        simp [abs_of_nonneg h2]
        linarith)
    rw [Real.dist_eq, abs_lt] at this
    have := hgap e heS.1
    rw [ridgeHeight, heS.2] at this
    linarith
  set B := (Q 1 : ℝ) + Y + z₀.im + 2
  set U := {v : ℂ | 0 < v.im} ∩
    ({v : ℂ | η / 2 < v.im} ∩ Metric.ball 0 B ∩ {v : ℂ | 0 < v.im ∧ H v < h₀ - δ})
  have hU : IsOpen U := by
    refine (isOpen_lt continuous_const continuous_im).inter
      (((isOpen_lt continuous_const continuous_im).inter Metric.isOpen_ball).inter ?_)
    exact ((continuousOn_height (T := (castR T)) (Q := (castR Q))).mono
      (fun v (hv : 0 < v.im) => hv.le)).isOpen_inter_preimage
      (isOpen_lt continuous_const continuous_im) isOpen_Iio
  have hnorm : ∀ x y : ℝ, 0 ≤ x → x ≤ Q 1 + 1 → 0 ≤ y → y ≤ Y + z₀.im + 1 → ‖(⟨x,
      y⟩ : ℂ)‖ < B + 1 :=
    fun x y a b c d => by
      refine lt_of_le_of_lt (norm_le_abs_re_add_abs_im _) ?_
      simp [abs_of_nonneg a, abs_of_nonneg c]
      linarith
  have hgU : ∀ x ∈ S, (x : ℂ) + g x * I ∈ U := fun x hx => by
    have h0 := (hd.ridge_spec (hS hx)).1
    have hle := (le_abs_self _).trans (hY x (hS hx))
    have e : (x : ℂ) + g x * I = ⟨x, g x⟩ := by apply Complex.ext <;> simp
    have hg0 : 0 < g x := hη.trans_le (le_max_right _ _)
    refine e ▸ ⟨hg0, ⟨⟨show η / 2 < g x by linarith [le_max_right (ridge (castR T) (castR Q) x) η],
        ?_⟩, hg0,
      (hgS x hx).trans_lt (by linarith)⟩⟩
    rw [Metric.mem_ball, dist_zero_right]
    refine lt_of_le_of_lt (norm_le_abs_re_add_abs_im _) ?_
    simp only [abs_of_pos hg0, abs_of_pos (hT2.trans_le (hS hx).1)]
    linarith [max_le (show ridge (castR T) (castR Q) x ≤ Y + 1 by linarith) (show η ≤ Y +
        1 by linarith), (hS hx).2]
  obtain ⟨CL, hCL0, hCL⟩ := exists_norm_horizontal_le hwl.le hη (c := g)
    (ContinuousOn.sup (hd.continuousOn_ridge.mono fun x hx => hS (Or.inl hx)) continuousOn_const)
    (fun x _ => hη.trans_le (le_max_right _ _)) hU fun x hx => hgU x (Or.inl hx)
  obtain ⟨CR, hCR0, hCR⟩ := exists_norm_horizontal_le hwr.le hη (c := g)
    (ContinuousOn.sup (hd.continuousOn_ridge.mono fun x hx => hS (Or.inr hx)) continuousOn_const)
    (fun x _ => hη.trans_le (le_max_right _ _)) hU fun x hx => hgU x (Or.inr hx)
  obtain ⟨C, hC⟩ := exists_norm_integrand_le hd (B + 1)
  set K := CL + CR + 2 * (Y + z₀.im + 1) + 2 + 2 * η
  refine ⟨η, δ, C + |Real.log K|, hη, hδ, ?_⟩
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2 / η)] with k hk hkη
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  rw [div_le_iff₀ hη] at hkη
  have hhalf : 0 < 1 / (2 * (k : ℝ)) ∧ 1 / (2 * (k : ℝ)) ≤ η := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ (by positivity)]
    linarith
  set M := Real.exp (C * (1 + Real.log k) + k * (h₀ - δ))
  have hM : ∀ v : ℂ, 0 ≤ v.re → 0 ≤ v.im → ‖v‖ ≤ B + 1 →
      (η / 2 ≤ v.im ∨ Real.cos (π * (k * v.re)) = 0) → H v ≤ h₀ - δ →
      ‖integrand T Q k v‖ ≤ M := fun v a b c' d e =>
    (hC k hk v a b c' (d.imp_left fun h => le_trans (by linarith)
      (mul_le_mul_of_nonneg_left h hk0.le))).trans
      (Real.exp_le_exp.2 (add_le_add_right (mul_le_mul_of_nonneg_left e hk0.le) _))
  have hG : ∀ a b : ℝ, 0 ≤ a → DifferentiableOn ℂ (integrand T Q k) (Icc a b ×ℂ Ioi 0) :=
    fun a b ha => (differentiableOn_integrand k).mono fun v hv => ⟨ha.trans hv.1.1, hv.2⟩
  have hUM : ∀ a b : ℝ, 0 ≤ a → ∀ v ∈ U ∩ (Icc a b ×ℂ Ioi 0), ‖integrand T Q k v‖ ≤ M :=
    fun a b ha v hv => by
      obtain ⟨⟨h1, ⟨h2, h3⟩, -, h4⟩, h5⟩ := hv
      rw [Metric.mem_ball, dist_zero_right] at h3
      exact hM v (ha.trans h5.1.1) h1.le (by linarith) (Or.inl h2.le) h4.le
  have hx₁0 : 0 ≤ x₁ := by linarith
  have hL := hCL _ (hG _ _ hT2.le) M (hUM _ _ hT2.le)
  have hR := hCR _ (hG _ _ (by linarith)) M (hUM _ _ (by linarith))
  have hgT : g (T 2) = η := by
    show max (ridge (castR T) (castR Q) ((castR T) 2)) η = η
    rw [hd.ridge_left, max_eq_right hη.le]
  have hgQ : g (Q 1) = η := by
    show max (ridge (castR T) (castR Q) ((castR Q) 1)) η = η
    rw [hd.ridge_right, max_eq_right hη.le]
  rw [hgT, integral_same, mul_zero, sub_zero] at hL
  rw [hgQ, integral_same, mul_zero, add_zero] at hR
  have hint : ∀ y : ℝ, 0 < y → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      IntervalIntegrable (fun x : ℝ => integrand T Q k (x + y * I)) volume a b :=
          fun y hy a b ha hb =>
    ((differentiableOn_integrand k).continuousOn.comp (continuous_horizontal y).continuousOn
      fun x hx => ⟨by simpa using (le_min ha hb).trans hx.1, by simpa using hy⟩).intervalIntegrable
  have hintv : ∀ x : ℝ, 0 ≤ x → ∀ a b : ℝ, 0 < a → 0 < b →
      IntervalIntegrable (fun y : ℝ => integrand T Q k (x + y * I)) volume a b :=
          fun x hx a b ha hb =>
    ((differentiableOn_integrand k).continuousOn.comp (continuous_vertical x).continuousOn
      fun y hy => ⟨by simpa using hx,
          by simpa using (lt_min ha hb).trans_le hy.1⟩).intervalIntegrable
  -- the rectangle in the window
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn (integrand T Q k)
    ((x₁ : ℂ) + η * I) ((x₂ : ℂ) + z₀.im * I) ((differentiableOn_integrand k).mono fun v hv => by
      obtain ⟨h1, h2⟩ := hv
      simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, mul_one, sub_zero,
        add_zero, add_im, mul_im, zero_add, mem_preimage] at h1 h2
      exact ⟨(le_min hx₁0 (by linarith)).trans h1.1, (lt_min hη hz).trans_le h2.1⟩)
  simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, mul_one, sub_zero,
    add_zero, add_im, mul_im, zero_add, smul_eq_mul] at hrect
  have hmid : (∫ t in -w..w, integrand T Q k (z₀ + t)) =
      ∫ x in x₁..x₂, integrand T Q k (x + z₀.im * I) := by
    rw [show x₁ = -w + z₀.re by ring, show x₂ = w + z₀.re by ring,
      ← intervalIntegral.integral_comp_add_right]
    congr 1 with t
    congr 1
    apply Complex.ext <;> simp [add_comm]
  -- connectors in the window and pieces at the ends
  have hconn : ∀ x : ℝ, (x = x₁ ∨ x = x₂) →
      ‖∫ y in (g x)..z₀.im, integrand T Q k (x + y * I)‖ ≤ M * (Y + z₀.im + 1) := fun x hx => by
    have hxw : x ∈ Icc x₁ x₂ := by rcases hx with rfl | rfl <;> constructor <;> linarith
    have hxI : x ∈ Icc (T 2 : ℝ) (Q 1) := ⟨by linarith [hxw.1], by linarith [hxw.2]⟩
    have hr := hridge x hxw
    have hgx : g x = ridge (castR T) (castR Q) x := max_eq_left (by linarith)
    have hle := (le_abs_self _).trans (hY x hxI)
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M) fun y hy => ?_).trans ?_
    · rw [hgx] at hy
      have hy0 : η / 2 ≤ y := le_trans (le_min (by linarith) (by linarith)) hy.1.le
      have hH : H ((x : ℂ) + z₀.im * I) ≤ h₀ - δ := by
        have hq : H ((x : ℂ) + z₀.im * I) ≤ h₀ - c * w ^ 2 := by
          rcases hx with hx | hx
          · have := hquad (-w) ⟨le_rfl, by linarith⟩
            rw [neg_sq] at this
            rwa [show (x : ℂ) + z₀.im * I = z₀ + ((-w : ℝ) : ℂ) by
              rw [hx, hx₁]; apply Complex.ext <;> simp [sub_eq_add_neg]]
          · have := hquad w ⟨by linarith, le_rfl⟩
            rwa [show (x : ℂ) + z₀.im * I = z₀ + (w : ℂ) by
              rw [hx, hx₂]; apply Complex.ext <;> simp]
        linarith
      have e : ∀ y : ℝ, (x : ℂ) + y * I = ⟨x, y⟩ := fun y => by apply Complex.ext <;> simp
      simp only [e] at hH ⊢
      refine hM _ (hT2.le.trans hxI.1) (show 0 ≤ y by linarith) (hnorm x y (by linarith [hxI.1])
        (by linarith [hxI.2]) (by linarith) (hy.2.trans (max_le (by linarith) (by linarith)))).le
        (Or.inl hy0) ?_
      exact (hd.height_le_of_mem_uIcc hxI hz.le (uIoc_subset_uIcc hy)).trans hH
    · gcongr
      rw [hgx, abs_le]
      constructor <;> linarith [(hd.ridge_spec hxI).1]
  have hends : ∀ e ∈ ({(T 2 : ℝ), (Q 1 : ℝ)} : Set ℝ), ∀ l : ℝ, |l - e| = 1 / (2 * (k : ℝ)) →
      Real.cos (π * (k * l)) = 0 →
      ‖∫ x in l..e, integrand T Q k (x + η * I)‖ ≤ M ∧
        ‖∫ y in (0 : ℝ)..η, integrand T Q k (l + y * I)‖ ≤ M * η := fun e he l hl hcos => by
    have he' : (T 2 : ℝ) ≤ e ∧ e ≤ Q 1 := by rcases he with rfl | rfl <;> constructor <;> linarith
    have hle : ∀ x y : ℝ, |x - e| ≤ η → 0 ≤ y → y ≤ η →
        (η / 2 ≤ y ∨ Real.cos (π * (k * x)) = 0) → ‖integrand T Q k ((x : ℂ) + y * I)‖ ≤ M :=
      fun x y a b c' d => by
        obtain ⟨a1, a2⟩ := abs_le.1 a
        have e' : (x : ℂ) + y * I = ⟨x, y⟩ := by apply Complex.ext <;> simp
        rw [e']
        exact hM _ (show 0 ≤ x by linarith) b
          (hnorm x y (by linarith) (by linarith) b (by linarith)).le d
          ((hend e he ⟨x, y⟩ a b c').trans (by linarith))
    constructor
    · refine (intervalIntegral.norm_integral_le_of_norm_le_const (C :=
          M) fun x hx => hle x η ?_ hη.le
        le_rfl (Or.inl (by linarith))).trans ?_
      · rw [abs_sub_comm]
        exact (abs_sub_right_of_mem_uIcc (uIoc_subset_uIcc hx)).trans
          (by rw [abs_sub_comm, hl]; exact hhalf.2)
      · refine mul_le_of_le_one_right (Real.exp_pos _).le ?_
        rw [abs_sub_comm, hl]
        linarith [hhalf.2]
    · refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M) fun y hy => ?_).trans ?_
      · rw [uIoc_of_le hη.le] at hy
        exact hle l y (hl.le.trans hhalf.2) hy.1.le hy.2 (Or.inr hcos)
      · rw [sub_zero, abs_of_pos hη]
  have hcosn : ∀ n : ℤ, Real.cos (π * (n + 1 / 2)) = 0 := fun n => by
    rw [mul_add, mul_one_div, mul_comm, Real.cos_add_pi_div_two, Real.sin_int_mul_pi, neg_zero]
  have hl := hends (T 2) (Or.inl rfl) (T 2 - 1 / (2 * k)) (by simp [abs_of_pos hk0]) (by
    convert hcosn (((k * T 2 : ℕ) : ℤ) - 1) using 3; push_cast; field_simp; ring)
  have hr := hends (Q 1) (Or.inr rfl) (Q 1 + 1 / (2 * k)) (by simp [abs_of_pos hk0]) (by
    convert hcosn (((k * Q 1 : ℕ) : ℤ)) using 3; push_cast; field_simp)
  have hk2 : 0 ≤ (T 2 : ℝ) - 1 / (2 * k) ∧ 0 ≤ (Q 1 : ℝ) + 1 / (2 * k) := by
    constructor <;> linarith [hhalf.1, hhalf.2]
  have hsplit :
    (∫ x in ((T 2 : ℝ) - 1 / (2 * k))..(Q 1 + 1 / (2 * k)), integrand T Q k (x + η * I))
      = (∫ x in ((T 2 : ℝ) - 1 / (2 * k))..T 2, integrand T Q k (x + η * I)) +
        (∫ x in (T 2 : ℝ)..x₁, integrand T Q k (x + η * I)) +
        (∫ x in x₁..x₂, integrand T Q k (x + η * I)) +
        (∫ x in x₂..Q 1, integrand T Q k (x + η * I)) +
        ∫ x in (Q 1 : ℝ)..(Q 1 + 1 / (2 * k) : ℝ), integrand T Q k (x + η * I) := by
      have a0 := hk2.1
      have a4 := hk2.2
      have a1 : (0 : ℝ) ≤ T 2 := hT2.le
      have a2 : 0 ≤ x₂ := by linarith
      have a3 : (0 : ℝ) ≤ Q 1 := by linarith
      rw [integral_add_adjacent_intervals (hint η hη _ _ a0 a1) (hint η hη _ _ a1 hx₁0),
        integral_add_adjacent_intervals (hint η hη _ _ a0 hx₁0) (hint η hη _ _ hx₁0 a2),
        integral_add_adjacent_intervals (hint η hη _ _ a0 a2) (hint η hη _ _ a2 a3),
        integral_add_adjacent_intervals (hint η hη _ _ a0 a3) (hint η hη _ _ a3 a4)]
  have hg₁ : 0 < g x₁ := hη.trans_le (le_max_right _ _)
  have hg₂ : 0 < g x₂ := hη.trans_le (le_max_right _ _)
  have hv₁ := integral_add_adjacent_intervals (hintv x₁ hx₁0 _ _ hη hg₁) (hintv x₁ hx₁0 _ _ hg₁ hz)
  have hv₂ := integral_add_adjacent_intervals (hintv x₂ (by linarith) _ _ hη hg₂)
    (hintv x₂ (by linarith) _ _ hg₂ hz)
  have hdec : upperPath T Q k η - (∫ t in -w..w, integrand T Q k (z₀ + t)) =
      ((∫ x in (T 2 : ℝ)..x₁, integrand T Q k (x + η * I)) +
          I * ∫ y in η..g x₁, integrand T Q k (x₁ + y * I)) +
        ((∫ x in x₂..Q 1, integrand T Q k (x + η * I)) -
          I * ∫ y in η..g x₂, integrand T Q k (x₂ + y * I)) +
        I * (∫ y in (g x₁)..z₀.im, integrand T Q k (x₁ + y * I)) +
        -(I * ∫ y in (g x₂)..z₀.im, integrand T Q k (x₂ + y * I)) +
        (∫ x in ((T 2 : ℝ) - 1 / (2 * k))..T 2, integrand T Q k (x + η * I)) +
        -(∫ x in (Q 1 + 1 / (2 * k) : ℝ)..Q 1, integrand T Q k (x + η * I)) +
        -(I * ∫ y in (0 : ℝ)..η, integrand T Q k ((Q 1 + 1 / (2 * k) : ℝ) + y * I)) +
        I * ∫ y in (0 : ℝ)..η, integrand T Q k ((T 2 - 1 / (2 * k) : ℝ) + y * I) := by
    rw [upperPath, hsplit, hmid, integral_symm (Q 1 : ℝ) (Q 1 + 1 / (2 * k)), neg_neg]
    linear_combination hrect + I * hv₂ - I * hv₁
  have hMK : Real.exp (C * (1 + Real.log k) + k * (h₀ - δ)) * K ≤
      Real.exp ((C + |Real.log K|) * (1 + Real.log k) + k * (h₀ - δ)) := by
    have hK : 0 < K := by positivity
    rw [← Real.exp_log hK, ← Real.exp_add, Real.log_exp]
    refine Real.exp_le_exp.2 ?_
    have : 0 ≤ |Real.log K| * Real.log k :=
      mul_nonneg (abs_nonneg _) (Real.log_nonneg (by exact_mod_cast hk))
    linarith [le_abs_self (Real.log K)]
  refine le_trans ?_ hMK
  rw [hdec]
  have n1 := hconn x₁ (Or.inl rfl)
  have n2 := hconn x₂ (Or.inr rfl)
  refine (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le
    (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le hL hR) ?_) ?_) ?_) ?_) ?_) ?_).trans
      (le_of_eq (show CL * M + CR * M + M * (Y + z₀.im + 1) + M * (Y + z₀.im + 1) + M + M + M * η +
        M * η = M * K by ring))
  · rw [norm_mul, norm_I, one_mul]; exact n1
  · rw [norm_neg, norm_mul, norm_I, one_mul]; exact n2
  · exact hl.1
  · rw [norm_neg]; exact hr.1
  · rw [norm_neg, norm_mul, norm_I, one_mul]; exact hr.2
  · rw [norm_mul, norm_I, one_mul]; exact hl.2

theorem continuousAt_amp {z : ℂ} (hz : 0 < z.im) : ContinuousAt (amp (castR T) (castR Q)) z := by
  refine continuousAt_id.mul (continuous_exp.continuousAt.comp (ContinuousAt.div_const
    (((continuousAt_clog (mem_slitPlane_of_im_pos hz)).sub
      (tendsto_finsetSum _ fun a _ => (continuousAt_id.sub continuousAt_const).clog ?_)).sub
      (tendsto_finsetSum _ fun b _ => (continuousAt_const.sub continuousAt_id).clog ?_)) _))
  · simpa using (sub_ofReal_mem_slitPlane hz (T a)).1
  · simpa using (sub_ofReal_mem_slitPlane hz (Q b)).2

theorem amp_ne_zero {z : ℂ} (hz : 0 < z.im) : amp (castR T) (castR Q) z ≠ 0 :=
  mul_ne_zero (slitPlane_ne_zero (mem_slitPlane_of_im_pos hz)) (exp_ne_zero _)

/-- Laplace's method on the segment through the saddle point. -/
theorem tendsto_window (hd : RacahData (castR T) (castR Q)) {z₀ : ℂ} (hz : 0 < z₀.im)
    (h1 : slope₁ (castR T) (castR Q) z₀ = 0) (h2 : (slope₂ (castR T) (castR Q) z₀).re < 0) {w c : ℝ}
        (hw : 0 < w) (hc : 0 < c)
    (hwre : w ≤ z₀.re)
    (hquad : ∀ t : ℝ, t ∈ Icc (-w) w → height (castR T) (castR Q) (z₀ + t) ≤ height (castR T)
        (castR Q) z₀ - c * t ^ 2) :
    Tendsto (fun k : ℕ => (√k : ℂ) * ∫ t in -w..w, (k : ℂ) * exp (-(k * phase (castR T)
        (castR Q) z₀)) /
        (-I / (4 * (π : ℂ) ^ 2) * amp (castR T) (castR Q) z₀) * integrand T Q k (z₀ + t)) atTop
      (𝓝 ((2 * π / -slope₂ (castR T) (castR Q) z₀) ^ (1 / 2 : ℂ))) := by
  set a₀ := amp (castR T) (castR Q) z₀
  have ha₀ : a₀ ≠ 0 := amp_ne_zero hz
  have him : ∀ t : ℝ, (z₀ + t).im = z₀.im := fun t => by simp
  have hcont : ∀ t : ℝ, ContinuousAt (fun t : ℝ => amp (castR T) (castR Q) (z₀ + t)) t := fun t =>
    (continuousAt_amp (by rw [him]; exact hz)).comp (f := fun t : ℝ => z₀ + (t : ℂ)) (by fun_prop)
  obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-w) w)
    fun t _ => (hcont t).continuousWithinAt
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 ⟨by linarith, by linarith⟩)
  have heq : ∀ k : ℕ, 0 < k → ∀ t : ℝ, (k : ℂ) * exp (-(k * phase (castR T) (castR Q) z₀)) /
      (-I / (4 * (π : ℂ) ^ 2) * a₀) * integrand T Q k (z₀ + t) =
      amp (castR T) (castR Q) (z₀ + t) / a₀ * exp (k * (phase (castR T) (castR Q) (z₀ + t) - phase
          (castR T) (castR Q) z₀)) *
        correction T Q k (z₀ + t) := fun k hk t => by
    rw [integrand_eq hd hk (by rw [him]; exact hz), mul_sub, exp_sub, exp_neg]
    have : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
    have := Real.pi_ne_zero
    have hπ : (π : ℂ) ≠ 0 := by simp
    have hI := I_ne_zero
    field_simp
  refine tendsto_laplace (by simpa using h2) hw (C := 2 * A / ‖a₀‖) (c := c) (by positivity) hc
    ?_ ?_ fun s => ?_
  · refine Eventually.of_forall fun k => ContinuousOn.mul continuousOn_const ?_
    exact (differentiableOn_integrand (T := T) (Q := Q) k).continuousOn.comp (by fun_prop)
      fun t ht => ⟨by simp; linarith [ht.1], by rw [him]; exact hz⟩
  · filter_upwards [eventually_norm_correction_le (T := T) (Q := Q) hz (B := ‖z₀‖ + w),
      eventually_gt_atTop 0] with k hk hk0 t ht
    have hn : ‖exp (k * (phase (castR T) (castR Q) (z₀ + t) - phase (castR T) (castR Q) z₀))‖ ≤
        Real.exp (-(c * k * t ^ 2)) := by
      rw [norm_exp, Real.exp_le_exp, ← ofReal_natCast, re_ofReal_mul, sub_re,
        ← height_eq_re_phase hz, ← height_eq_re_phase (by rw [him]; exact hz)]
      have := mul_le_mul_of_nonneg_left (hquad t ht) (k.cast_nonneg (α := ℝ))
      linarith
    rw [heq k hk0, norm_mul, norm_mul, norm_div, mul_comm 2 A, mul_div_right_comm]
    have hcorr := hk (z₀ + t) (him t).ge
      ((norm_add_le _ _).trans (by simp [abs_le]; exact ⟨ht.1, ht.2⟩))
    have hA' := hA t ht
    calc _ ≤ A / ‖a₀‖ * Real.exp (-(c * k * t ^ 2)) * 2 := by gcongr
      _ = _ := by ring
  · have ht : Tendsto (fun k : ℕ => s / √(k : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have e1 : Tendsto (fun k : ℕ => amp (castR T) (castR Q) (z₀ + (s / √(k : ℝ) : ℝ)) / a₀) atTop
        (𝓝 1) := by
      have := ((hcont 0).tendsto.comp ht).div_const a₀
      simpa [ha₀, a₀] using this
    have e2 := (continuous_exp.tendsto _).comp (tendsto_phase_quadratic hz h1 s)
    have e3 : Tendsto (fun k : ℕ => correction T Q k (z₀ + (s / √(k : ℝ) : ℝ))) atTop (𝓝 1) := by
      refine tendsto_correction hz (B := ‖z₀‖ + 1) ?_
      filter_upwards [ht.eventually (Metric.closedBall_mem_nhds 0 one_pos)] with k hk
      exact ⟨(him _).ge, (norm_add_le _ _).trans (by simpa [Real.dist_eq] using hk)⟩
    have := (e1.mul e2).mul e3
    rw [one_mul, mul_one] at this
    rw [show exp (-(-slope₂ (castR T) (castR Q) z₀ / 2) * (s : ℂ) ^ 2) =
      exp (slope₂ (castR T) (castR Q) z₀ / 2 * (s : ℂ) ^ 2) by congr 1; ring]
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    simp only [Function.comp_apply]
    rw [heq k hk]

/-- **Asymptotics of Racah's sum.** -/
theorem racahSum_isLittleO (hd : RacahData (castR T) (castR Q)) {z₀ : ℂ} (hz : 0 < z₀.im)
    (hroot : saddlePoly (castR T) (castR Q) z₀ = 0) :
    slope₁ (castR T) (castR Q) z₀ = 0 ∧ (slope₂ (castR T) (castR Q) z₀).re < 0 ∧
      (fun k : ℕ => racahSum T Q k - (k : ℝ) ^ (-3 / 2 : ℝ) / (4 * π ^ 3) *
          (amp (castR T) (castR Q) z₀ * (2 * π / -slope₂ (castR T) (castR Q) z₀) ^ (1 / 2 : ℂ) *
            exp (k * phase (castR T) (castR Q) z₀)).re) =o[atTop]
        fun k : ℕ => (k : ℝ) ^ (-3 / 2 : ℝ) * Real.exp (k * (phase (castR T) (castR Q) z₀).re) := by
  obtain ⟨z₁, hz₁, hre, him, h1, h2, hmax⟩ := hd.exists_saddle
  obtain rfl : z₁ = z₀ :=
    hd.saddlePoly_roots_eq hz₁ hz (RacahData.saddlePoly_eq_zero_of_slope₁ hz₁ h1) hroot
  refine ⟨h1, h2, ?_⟩
  obtain ⟨w₀, c, hw₀, hc, hq⟩ := exists_height_le_quadratic hz h1 h2
  obtain ⟨e, he, hec⟩ := Metric.continuousOn_iff.1 hd.continuousOn_ridge _ (Ioo_subset_Icc_self hre)
    (z₁.im / 2) (half_pos hz)
  set w := min w₀ (min (e / 2) (min ((z₁.re - T 2) / 2) ((Q 1 - z₁.re) / 2)))
  have hw : 0 < w := lt_min hw₀ (lt_min (half_pos he) (lt_min (by linarith [hre.1])
    (by linarith [hre.2])))
  have hw1 : w ≤ e / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hw2 : w ≤ (z₁.re - T 2) / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hw3 : w ≤ (Q 1 - z₁.re) / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hquad : ∀ t : ℝ, t ∈ Icc (-w) w → height (castR T) (castR Q) (z₁ + t) ≤ height (castR T)
      (castR Q) z₁ - c * t ^ 2 :=
    fun t ht => hq t ⟨(neg_le_neg (min_le_left _ _)).trans ht.1, ht.2.trans (min_le_left _ _)⟩
  have hridge : ∀ x ∈ Icc (z₁.re - w) (z₁.re + w), z₁.im / 2 < ridge (castR T) (castR Q) x :=
      fun x hx => by
    have := hec x ⟨by linarith [hx.1], by linarith [hx.2]⟩ (by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2])
    rw [Real.dist_eq, ← him, abs_lt] at this
    linarith
  obtain ⟨η, δ, C, hη, hδ, hA⟩ := exists_norm_upperPath_sub_le hd him hz hmax hw
    (by linarith [hre.1]) (by linarith [hre.2]) hc hquad hridge
  have hL := tendsto_window hd hz h1 h2 hw hc (by linarith [hre.1, (T 2).cast_nonneg (α :=
      ℝ)]) hquad
  set L := (2 * π / -slope₂ (castR T) (castR Q) z₁) ^ (1 / 2 : ℂ)
  set a₀ := amp (castR T) (castR Q) z₁
  set g₀ := phase (castR T) (castR Q) z₁
  have hh₀ : height (castR T) (castR Q) z₁ = g₀.re := height_eq_re_phase hz
  rw [hh₀] at hA
  set Lk := fun k : ℕ => (√k : ℂ) * ∫ t in -w..w, (k : ℂ) * exp (-(k * g₀)) /
    (-I / (4 * (π : ℂ) ^ 2) * a₀) * integrand T Q k (z₁ + t)
  have hb := (eventually_bound_isLittleO C δ (-3 / 2) hδ).const_mul (1 / π)
  have hL' : Tendsto (fun k => ‖a₀‖ / (4 * π ^ 3) * ‖Lk k - L‖) atTop (𝓝 0) := by
    simpa using (hL.sub_const L).norm.const_mul (‖a₀‖ / (4 * π ^ 3))
  have hsum := hL'.add hb
  rw [mul_zero, add_zero] at hsum
  rw [Asymptotics.isLittleO_iff_tendsto' (by
    filter_upwards [eventually_gt_atTop 0] with k hk h
    have : (0 : ℝ) < (k : ℝ) ^ (-3 / 2 : ℝ) * Real.exp (k * g₀.re) := by positivity
    exact absurd h this.ne')]
  refine squeeze_zero_norm' ?_ hsum
  filter_upwards [hA, eventually_gt_atTop 0] with k hk hk0
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk0
  set r := (k : ℝ) ^ (-3 / 2 : ℝ) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos hk' _
  have hrk : r * (k * √k) = 1 := by
    rw [hr, Real.sqrt_eq_rpow, ← Real.rpow_one_add' hk'.le (by norm_num), ← Real.rpow_add hk']
    norm_num
  set M := ∫ t in -w..w, integrand T Q k (z₁ + t) with hM
  have hMk : M = -I / (4 * (π : ℂ) ^ 2) * a₀ * exp (k * g₀) * r * Lk k := by
    have ha : a₀ ≠ 0 := amp_ne_zero hz
    have hπ : (π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    simp only [Lk, intervalIntegral.integral_const_mul, ← hM, exp_neg]
    have := congrArg (fun x : ℝ => (x : ℂ)) hrk
    push_cast at this
    field_simp
    linear_combination (-M) * this
  rw [racahSum_eq hd hk0 hη, Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hr0 (Real.exp_pos _)),
    div_le_iff₀ (mul_pos hr0 (Real.exp_pos _))]
  have hsplit : -(upperPath T Q k η).im / π - r / (4 * π ^ 3) * (a₀ * L * exp (k * g₀)).re =
      r / (4 * π ^ 3) * (a₀ * (Lk k - L) * exp (k * g₀)).re - (upperPath T Q k η - M).im / π := by
    have him' : M.im = -(r / (4 * π ^ 2) * (a₀ * Lk k * exp (k * g₀)).re) := by
      rw [hMk, show -I / (4 * (π : ℂ) ^ 2) * a₀ * exp (k * g₀) * r * Lk k =
        ((-r / (4 * π ^ 2) : ℝ) : ℂ) * (I * (a₀ * Lk k * exp (k * g₀))) by push_cast; ring]
      rw [im_ofReal_mul, I_mul_im]
      ring
    rw [sub_im, him', mul_sub, sub_mul, sub_re]
    field_simp
    ring
  rw [hsplit]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_div, abs_div, abs_of_pos hr0, abs_of_pos (by positivity : (0 : ℝ) < 4 * π ^ 3),
    abs_of_pos Real.pi_pos, add_mul]
  refine add_le_add ?_ ?_
  · calc r / (4 * π ^ 3) * |(a₀ * (Lk k - L) * exp (k * g₀)).re|
        ≤ r / (4 * π ^ 3) * (‖a₀‖ * ‖Lk k - L‖ * Real.exp (k * g₀.re)) := by
          gcongr
          refine (abs_re_le_norm _).trans_eq ?_
          simp [norm_exp]
      _ = _ := by ring
  · calc |(upperPath T Q k η - M).im| / π
        ≤ Real.exp (C * (1 + Real.log k) + k * (g₀.re - δ)) / π := by
          gcongr
          exact (abs_im_le_norm _).trans hk
      _ = _ := by
          rw [show C * (1 + Real.log k) + k * (g₀.re - δ) =
            C * (1 + Real.log k) - δ * k + k * g₀.re by ring, Real.exp_add]
          field_simp

end SixJ
