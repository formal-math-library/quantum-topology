/-
The band along which an arc wound about a circle is a band sum.
-/
import Canon.Lemmas.Analysis.SmoothTransition
import Canon.Lemmas.Links5.Proofs.Cerf.WrapArc
import Canon.Lemmas.Manifold.RadialSqueeze

/-!
# The band of an arc wound about a circle

The arc `wrapArc` follows the line `y = -3` and the unit circle outside the vertical band between
them over `|x| ≤ 1/2`, and crosses the band twice.

## Main definitions

* `Links5.Cerf.wrapBand`: the band.

## Main results

* `Links5.Cerf.exists_wrapBand_eq`: the arc crosses the band.
* `Links5.Cerf.exists_wrapLine_eq`: it contains the line outside the band.
* `Links5.Cerf.exists_thick_band`: the band is thickened.
-/

open Set Function HandleCalculus.Cerf Metric
open scoped ContDiff Real

noncomputable section

namespace Links5.Cerf

/-- The vertical band between the line `y = -3` and the unit circle. -/
def wrapBand (s τ : ℝ) : ℂ := ⟨Real.sin (π * τ / 6), -3 + s * (3 - Real.cos (π * τ / 6))⟩

variable {x s s' τ τ' : ℝ}

/-- Points of the band have one height and one place on the edges only. -/
theorem wrapBand_injective (hτ : |τ| ≤ 1) (hτ' : |τ'| ≤ 1) (h : wrapBand s τ = wrapBand s' τ') :
    s = s' ∧ τ = τ' := by
  have hπ := Real.pi_pos
  have hI : ∀ {τ : ℝ}, |τ| ≤ 1 → π * τ / 6 ∈ Icc (-(π / 2)) (π / 2) := fun {τ} h => by
    obtain ⟨h1, h2⟩ := abs_le.1 h
    constructor <;> nlinarith
  have h1 : π * τ / 6 = π * τ' / 6 := Real.injOn_sin (hI hτ) (hI hτ')
    (show (wrapBand s τ).re = (wrapBand s' τ').re from congrArg Complex.re h)
  have h2 : τ = τ' := by
    have : π * τ = π * τ' := by linarith
    exact mul_left_cancel₀ hπ.ne' this
  subst h2
  have h3 := congrArg Complex.im h
  simp only [wrapBand] at h3
  have h4 : (0 : ℝ) < 3 - Real.cos (π * τ / 6) := by linarith [Real.cos_le_one (π * τ / 6)]
  exact ⟨mul_right_cancel₀ h4.ne' (by linarith), rfl⟩

/-- The band meets the line in one edge. -/
theorem wrapBand_im_eq_iff : (wrapBand s τ).im = -3 ↔ s = 0 := by
  have h : 3 - Real.cos (π * τ / 6) ≠ 0 := by linarith [Real.cos_le_one (π * τ / 6)]
  simp [wrapBand, h]

/-- The band meets the circle in the opposite edge only. -/
theorem eq_one_of_norm_wrapBand (hs : s ≤ 1) (hτ : |τ| ≤ 1) (h : ‖wrapBand s τ‖ = 1) : s = 1 := by
  have hπ := Real.pi_pos
  obtain ⟨h1, h2⟩ := abs_le.1 hτ
  have hc : 0 < Real.cos (π * τ / 6) := Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩
  have hc1 := Real.cos_le_one (π * τ / 6)
  have h3 := Complex.sq_norm_sub_sq_re (wrapBand s τ)
  have h4 := Real.sin_sq_add_cos_sq (π * τ / 6)
  rw [h] at h3
  simp only [wrapBand] at h3
  by_contra hne
  have h5 : 0 < (1 - s) * (3 - Real.cos (π * τ / 6)) :=
    mul_pos (sub_pos.2 (lt_of_le_of_ne hs hne)) (by linarith)
  nlinarith

/-- The arc follows the circle. -/
theorem wrapArc_of_le_five (hx : |x| ≤ 5) :
    wrapArc x = ⟨Real.sin (π * x / 6), Real.cos (π * x / 6)⟩ := by
  simp [wrapArc, wrapCutoff_eq_one hx]

/-- The arc follows the line. -/
theorem wrapArc_of_six_le (hx : 6 ≤ |x|) : wrapArc x = ⟨wrapLine x, -3⟩ := by
  simp [wrapArc, wrapCutoff_eq_zero hx]

/-- The arc is symmetric. -/
theorem wrapArc_neg (x : ℝ) : wrapArc (-x) = ⟨-(wrapArc x).re, (wrapArc x).im⟩ := by
  have h1 : wrapCutoff (-x) = wrapCutoff x := by simp [wrapCutoff]
  have h2 : wrapLine (-x) = -wrapLine x := by simp [wrapLine]
  have h3 : π * -x / 6 = -(π * x / 6) := by ring
  refine Complex.ext ?_ ?_
  · simp only [wrapArc, h1, h2, h3, Real.sin_neg]
    ring
  · simp only [wrapArc, h1, h3, Real.cos_neg]

/-- Between the circle and the line the arc crosses the band. -/
theorem exists_wrapBand_eq (h5 : 5 < |x|) (h6 : |x| < 6) :
    ∃ s ∈ Ioo (0 : ℝ) 1, ∃ τ, |τ| < 1 ∧ wrapArc x = wrapBand s τ := by
  wlog hx : 0 < x generalizing x
  · obtain ⟨s, hs, τ, hτ, h⟩ := this (x := -x) (by rwa [abs_neg]) (by rwa [abs_neg]) (by
      rcases lt_trichotomy x 0 with h | rfl | h
      · linarith
      · norm_num at h5
      · exact absurd h hx)
    refine ⟨s, hs, -τ, by rwa [abs_neg], ?_⟩
    have h' := wrapArc_neg (-x)
    rw [neg_neg, h] at h'
    rw [h', wrapBand, wrapBand, show π * -τ / 6 = -(π * τ / 6) by ring, Real.sin_neg, Real.cos_neg]
  rw [abs_of_pos hx] at h5 h6
  have hπ := Real.pi_pos
  set c := wrapCutoff x with hc
  have hc0 : 0 < c := wrapCutoff_pos (by rwa [abs_of_pos hx])
  have hc1 : c < 1 := by
    have h := Real.smoothTransition_lt_of_lt (x := (36 - x ^ 2) / 11) (y := 1) (by
      apply div_nonneg <;> nlinarith) le_rfl (by rw [div_lt_one (by norm_num)]; nlinarith)
    rwa [Real.smoothTransition.one] at h
  have hline : wrapLine x = x / 12 := by
    rw [wrapLine, Real.smoothTransition.zero_of_nonpos (by
      apply div_nonpos_of_nonpos_of_nonneg <;> nlinarith)]
    ring
  set α := π * x / 6
  have hsin : 0 < Real.sin α ∧ Real.sin α < 1 / 2 := by
    have e : Real.sin α = Real.sin (π - α) := (Real.sin_pi_sub α).symm
    rw [e]
    constructor
    · exact Real.sin_pos_of_pos_of_lt_pi (by simp only [α]; nlinarith) (by simp only [α]; nlinarith)
    · rw [← Real.sin_pi_div_six]
      exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by simp only [α]; nlinarith) (by linarith)
        (by simp only [α]; nlinarith)
  have hcos : Real.cos α < -(1 / 2) := by
    have h1 := Real.sin_sq_add_cos_sq α
    have h2 : Real.cos α ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le (by simp only [α]; nlinarith)
      (by simp only [α]; nlinarith)
    nlinarith [hsin.1, hsin.2]
  set X := c * Real.sin α + (1 - c) * (x / 12) with hX
  set Y := c * Real.cos α - 3 * (1 - c) with hY
  have hXY : wrapArc x = ⟨X, Y⟩ := by simp only [wrapArc, hline, ← hc]; rfl
  have hX0 : 0 < X ∧ X < 1 / 2 := by
    constructor
    · nlinarith [mul_pos hc0 hsin.1, mul_pos (sub_pos.2 hc1) hx]
    · nlinarith [mul_lt_mul_of_pos_left hsin.2 hc0, mul_lt_mul_of_pos_left h6 (sub_pos.2 hc1)]
  have hY0 : Y < 0 := by nlinarith [mul_pos hc0 (neg_pos.2 (hcos.trans (by norm_num)))]
  have hn : 1 < X ^ 2 + Y ^ 2 := by
    have h1 := Real.sin_sq_add_cos_sq α
    have e : X ^ 2 + Y ^ 2 = c ^ 2 + 2 * (c * (1 - c)) * (Real.sin α * (x / 12) - 3 * Real.cos α) +
        (1 - c) ^ 2 * ((x / 12) ^ 2 + 9) := by
      rw [hX, hY]
      linear_combination c ^ 2 * h1
    have h2 : 1 < Real.sin α * (x / 12) - 3 * Real.cos α := by
      nlinarith [mul_pos hsin.1 hx]
    have h3 := mul_lt_mul_of_pos_left h2 (mul_pos hc0 (sub_pos.2 hc1))
    have h4 : 0 < (1 - c) ^ 2 := by have := sub_pos.2 hc1; positivity
    rw [e]
    nlinarith [sq_nonneg (x / 12), mul_nonneg h4.le (sq_nonneg (x / 12))]
  have hr : Real.cos (Real.arcsin X) = √(1 - X ^ 2) := Real.cos_arcsin X
  have hr1 : √(1 - X ^ 2) < -Y := by
    rw [Real.sqrt_lt' (by linarith)]
    nlinarith
  have hr0 := Real.sqrt_nonneg (1 - X ^ 2)
  have hr2 : √(1 - X ^ 2) ≤ 1 := hr ▸ Real.cos_le_one _
  have hY3 : -3 < Y := by nlinarith [mul_pos hc0 (show 0 < Real.cos α + 3 by
    linarith [Real.neg_one_le_cos α])]
  have hd : 0 < 3 - √(1 - X ^ 2) := by linarith
  refine ⟨(Y + 3) / (3 - √(1 - X ^ 2)), ⟨div_pos (by linarith) hd, by
    rw [div_lt_one hd]; linarith⟩, 6 * Real.arcsin X / π, ?_, ?_⟩
  · have h1 : 0 ≤ Real.arcsin X := Real.arcsin_nonneg.2 hX0.1.le
    have h2 : Real.arcsin X < π / 6 := by
      rw [Real.arcsin_lt_iff_lt_sin ⟨by linarith [hX0.1], by linarith [hX0.2]⟩
        ⟨by linarith, by linarith⟩, Real.sin_pi_div_six]
      exact hX0.2
    rw [abs_of_nonneg (by positivity), div_lt_one hπ]
    linarith
  · have e : π * (6 * Real.arcsin X / π) / 6 = Real.arcsin X := by field_simp
    rw [hXY, wrapBand, e, Real.sin_arcsin (by linarith [hX0.1]) (by linarith [hX0.2]), hr,
      div_mul_cancel₀ _ hd.ne']
    exact Complex.ext rfl (by simp)

/-- The abscissa of the arc on the line. -/
theorem wrapLine_neg (x : ℝ) : wrapLine (-x) = -wrapLine x := by simp [wrapLine]

/-- The arc lies on the line only outside the band. -/
theorem half_le_abs_wrapLine (hx : 6 ≤ |x|) : 1 / 2 ≤ |wrapLine x| := by
  have h0 := Real.smoothTransition.nonneg ((x ^ 2 - 36) / 13)
  rw [wrapLine, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 / 12 + 11 / 12 * _)]
  nlinarith [abs_nonneg x]

/-- The arc contains the line outside the band. -/
theorem exists_wrapLine_eq {y : ℝ} (hy : 1 / 2 ≤ |y|) :
    ∃ x, 6 ≤ |x| ∧ |x| ≤ max 7 |y| ∧ wrapLine x = y := by
  wlog h0 : 0 < y generalizing y
  · obtain ⟨x, h1, h2, h3⟩ := this (y := -y) (by rwa [abs_neg]) (by
      rcases lt_trichotomy y 0 with h | rfl | h
      · linarith
      · norm_num at hy
      · exact absurd h h0)
    exact ⟨-x, by rwa [abs_neg], by rwa [abs_neg, ← abs_neg y], by rw [wrapLine_neg, h3, neg_neg]⟩
  rw [abs_of_pos h0] at hy ⊢
  rcases le_or_gt 7 y with h7 | h7
  · have h1 : |y| = y := abs_of_pos h0
    exact ⟨y, by linarith, h1.trans_le (le_max_right _ _),
      wrapLine_of_seven_le (h7.trans_eq h1.symm)⟩
  · have hc : ContinuousOn wrapLine (Icc 6 7) := by
      unfold wrapLine
      exact (continuous_id.mul (continuous_const.add (continuous_const.mul
        (Real.smoothTransition.continuous.comp (by fun_prop))))).continuousOn
    have h6 : wrapLine 6 = 1 / 2 := by norm_num [wrapLine]
    have h7' : wrapLine 7 = 7 := by norm_num [wrapLine]
    obtain ⟨x, hx, e⟩ := intermediate_value_Icc (by norm_num) hc
      (show y ∈ Icc (wrapLine 6) (wrapLine 7) from ⟨h6.trans_le hy, h7.le.trans_eq h7'.symm⟩)
    have hx0 : |x| = x := abs_of_nonneg (by linarith [hx.1])
    exact ⟨x, hx0.symm ▸ hx.1, hx0.symm ▸ hx.2.trans (le_max_left _ _), e⟩

/-- The open edge of the band on the line. -/
theorem exists_wrapBand_zero_eq (hx : |x| < 1 / 2) : ∃ τ, |τ| < 1 ∧ wrapBand 0 τ = ⟨x, -3⟩ := by
  have hπ := Real.pi_pos
  obtain ⟨h1, h2⟩ := abs_lt.1 hx
  have e : π * (6 * Real.arcsin x / π) / 6 = Real.arcsin x := by field_simp
  refine ⟨6 * Real.arcsin x / π, ?_, ?_⟩
  · rw [abs_div, abs_of_pos hπ, div_lt_one hπ, abs_lt]
    have h3 : Real.arcsin x < π / 6 := by
      rw [Real.arcsin_lt_iff_lt_sin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩,
        Real.sin_pi_div_six]
      exact h2
    have h4 : -(π / 6) < Real.arcsin x := by
      rw [Real.lt_arcsin_iff_sin_lt ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩,
        Real.sin_neg, Real.sin_pi_div_six]
      exact h1
    constructor <;> linarith
  · rw [wrapBand, e, Real.sin_arcsin (by linarith) (by linarith)]
    simp

/-- The height of the band at the circle. -/
theorem wrapBand_one (τ : ℝ) : wrapBand 1 τ = ⟨Real.sin (π * τ / 6), -Real.cos (π * τ / 6)⟩ :=
  Complex.ext rfl (by
    simp only [wrapBand]
    ring)

/-- The circle lies in the arc but for the open edge of the band. -/
theorem wrapArc_eq_or_wrapBand_eq (t : ℝ) : (∃ x, |x| ≤ 5 ∧ wrapArc x = Circle.exp t) ∨
    ∃ τ, |τ| < 1 ∧ wrapBand 1 τ = Circle.exp t := by
  have hπ := Real.pi_pos
  obtain ⟨s, n, hs, e⟩ := exists_eq_add_int (π / 2 - t)
  obtain rfl : t = π / 2 - s - n * (2 * π) := by linarith
  have hz : (Circle.exp (π / 2 - s - n * (2 * π)) : ℂ) = ⟨Real.sin s, Real.cos s⟩ := by
    rw [Circle.exp_sub, Circle.exp_int_mul_two_pi, div_one, Circle.coe_exp]
    refine Complex.ext ?_ ?_
    · rw [Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_two_sub]
    · rw [Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_two_sub]
  rw [hz]
  have e6 : π * (6 * s / π) / 6 = s := by field_simp
  rcases le_or_gt |6 * s / π| 5 with h | h
  · exact .inl ⟨6 * s / π, h, by rw [wrapArc_of_le_five h, e6]⟩
  · right
    rcases lt_abs.1 h with h | h
    · rw [lt_div_iff₀ hπ] at h
      refine ⟨6 - 6 * s / π, ?_, ?_⟩
      · have h1 : 5 < 6 * s / π := by rwa [lt_div_iff₀ hπ]
        have h2 : 6 * s / π ≤ 6 := by
          rw [div_le_iff₀ hπ]
          linarith [hs.2]
        rw [abs_lt]
        constructor <;> linarith
      · have e' : π * (6 - 6 * s / π) / 6 = π - s := by field_simp
        rw [wrapBand_one, e', Real.sin_pi_sub, Real.cos_pi_sub, neg_neg]
    · refine ⟨-6 - 6 * s / π, ?_, ?_⟩
      · have h2 : -6 < 6 * s / π := by
          rw [lt_div_iff₀ hπ]
          linarith [hs.1]
        rw [abs_lt]
        constructor <;> linarith
      · have e' : π * (-6 - 6 * s / π) / 6 = -(s + π) := by
          field_simp
          ring
        rw [wrapBand_one, e', Real.sin_neg, Real.cos_neg, Real.sin_add_pi, Real.cos_add_pi, neg_neg,
          neg_neg]

/-- The arc misses the open edge of the band on the line. -/
theorem wrapArc_ne_wrapBand_zero (hτ : |τ| < 1) : wrapArc x ≠ wrapBand 0 τ := fun h => by
  have hπ := Real.pi_pos
  have him : (wrapArc x).im = -3 := h ▸ wrapBand_im_eq_iff.2 rfl
  rcases le_or_gt |x| 5 with h5 | h5
  · rw [wrapArc_of_le_five h5] at him
    exact absurd him (by linarith [Real.neg_one_le_cos (π * x / 6)])
  rcases lt_or_ge |x| 6 with h6 | h6
  · obtain ⟨s, hs, τ', -, e⟩ := exists_wrapBand_eq h5 h6
    rw [e, wrapBand_im_eq_iff] at him
    exact hs.1.ne' him
  · rw [wrapArc_of_six_le h6] at h
    have h1 := half_le_abs_wrapLine h6
    have h2 : wrapLine x = Real.sin (π * τ / 6) := congrArg Complex.re h
    obtain ⟨h3, h4⟩ := abs_lt.1 hτ
    rw [h2] at h1
    have h5 : Real.sin (π * τ / 6) < Real.sin (π / 6) :=
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (by nlinarith) (by linarith) (by nlinarith)
    have h6 : Real.sin (-(π / 6)) < Real.sin (π * τ / 6) :=
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by nlinarith) (by nlinarith)
    rw [Real.sin_neg, Real.sin_pi_div_six] at h6
    rw [Real.sin_pi_div_six] at h5
    exact absurd (abs_lt.2 ⟨h6, h5⟩) (not_lt.2 h1)

/-- The arc misses the open edge of the band on the circle. -/
theorem wrapArc_ne_wrapBand_one (hτ : |τ| < 1) : wrapArc x ≠ wrapBand 1 τ := fun h => by
  have hπ := Real.pi_pos
  have him : (wrapArc x).im = -Real.cos (π * τ / 6) := by rw [h, wrapBand_one]
  rcases le_or_gt |x| 5 with h5 | h5
  · rw [wrapArc_of_le_five h5] at him
    have him : Real.cos (π * x / 6) = -Real.cos (π * τ / 6) := him
    have h1 : Real.cos (π / 6) < Real.cos (π * τ / 6) := by
      rw [← Real.cos_abs (π * τ / 6)]
      refine Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) ?_
      rw [abs_div, abs_mul, abs_of_pos hπ]
      norm_num
      nlinarith
    have h2 : Real.cos (π - π / 6) ≤ Real.cos (π * x / 6) := by
      rw [← Real.cos_abs (π * x / 6)]
      refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) ?_
      rw [abs_div, abs_mul, abs_of_pos hπ]
      norm_num
      nlinarith
    rw [Real.cos_pi_sub] at h2
    linarith
  rcases lt_or_ge |x| 6 with h6 | h6
  · obtain ⟨s, hs, τ', hτ', e⟩ := exists_wrapBand_eq h5 h6
    exact hs.2.ne (wrapBand_injective hτ'.le hτ.le (e.symm.trans h)).1
  · rw [wrapArc_of_six_le h6] at him
    have him : (-3 : ℝ) = -Real.cos (π * τ / 6) := him
    linarith [Real.cos_le_one (π * τ / 6)]

/-- The line is squeezed into a neighbourhood of the unit interval, which it keeps. -/
theorem exists_squeeze_line : ∃ q : ℝ → ℝ, ContDiff ℝ ∞ q ∧ (∀ x, deriv q x ≠ 0) ∧
    (∀ x, |q x - 1 / 2| < 9 / 16) ∧ ∀ x ∈ Icc (0 : ℝ) 1, q x = x := by
  obtain ⟨ψ, σ, hψ, hσ, hψb, hσψ, -, hψ1, -⟩ :=
    Manifold.exists_radialSqueeze (E := ℝ) (c := 1 / 2) (b := 9 / 16) (by norm_num) (by norm_num)
  have hd : ∀ x, deriv ψ x ≠ 0 := fun x h0 => by
    have h1 : HasDerivAt (σ ∘ ψ) (deriv σ (ψ x) * deriv ψ x) x :=
      ((hσ.contDiffAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (hψb x)))).differentiableAt
        (by simp)).hasDerivAt.comp x (hψ.differentiable (by simp) x).hasDerivAt
    rw [show σ ∘ ψ = id from funext hσψ, h0, mul_zero] at h1
    exact one_ne_zero ((hasDerivAt_id x).unique h1)
  refine ⟨fun x => 1 / 2 + ψ (x - 1 / 2), contDiff_const.add (hψ.comp (contDiff_id.sub
    contDiff_const)), fun x => ?_, fun x => ?_, fun x hx => ?_⟩
  · have h : HasDerivAt (fun x => 1 / 2 + ψ (x - 1 / 2)) (deriv ψ (x - 1 / 2)) x := by
      simpa using ((hψ.differentiable (by simp) (x - 1 / 2)).hasDerivAt.comp x
        ((hasDerivAt_id x).sub_const (1 / 2))).const_add (1 / 2)
    rw [h.deriv]
    exact hd _
  · rw [add_sub_cancel_left]
    exact hψb _
  · have h : ‖x - 1 / 2‖ ≤ 1 / 2 := by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hx.1, hx.2]
    show 1 / 2 + ψ (x - 1 / 2) = x
    rw [hψ1 _ h]
    ring

/-- The band is thickened to an embedded cube with smooth coordinates. -/
theorem exists_thick_band : ∃ G : ℝ × ℝ × ℝ → ℂ × ℝ, ContDiff ℝ ∞ G ∧ (∀ p, G p ∈ slideDomain) ∧
    (∀ p, Injective (fderiv ℝ G p)) ∧
    ∀ p ∈ Icc (0 : ℝ × ℝ × ℝ) 1, G p = (wrapBand p.2.1 (2 * p.2.2 - 1), p.1 / 64) := by
  obtain ⟨q, hq, hqd, hqb, hq1⟩ := exists_squeeze_line
  have hπ := Real.pi_pos
  set θ : ℝ → ℝ := fun t => π * (2 * q t - 1) / 6 with hθ
  have hθs : ContDiff ℝ ∞ θ :=
    (contDiff_const.mul ((contDiff_const.mul hq).sub contDiff_const)).div_const _
  have hθb : ∀ t, |θ t| < π / 4 := fun t => by
    have h := abs_lt.1 (hqb t)
    rw [hθ, abs_lt]
    constructor <;> nlinarith
  have hcos : ∀ t, 7 / 10 < Real.cos (θ t) := fun t => by
    have h1 : Real.cos (π / 4) < Real.cos (θ t) := by
      rw [← Real.cos_abs (θ t)]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) (hθb t)
    rw [Real.cos_pi_div_four] at h1
    have h2 : (7 / 5 : ℝ) < √2 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    linarith
  have hsin : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => Real.sin (θ p.2.2) :=
    Real.contDiff_sin.comp (hθs.comp contDiff_snd.snd)
  have him : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => -3 + q p.2.1 * (3 - Real.cos (θ p.2.2)) :=
    contDiff_const.add ((hq.comp contDiff_snd.fst).mul
      (contDiff_const.sub (Real.contDiff_cos.comp (hθs.comp contDiff_snd.snd))))
  have hh : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => q p.1 / 64 := (hq.comp contDiff_fst).div_const _
  refine ⟨fun p => (wrapBand (q p.2.1) (2 * q p.2.2 - 1), q p.1 / 64), ?_, fun p => ?_, fun p => ?_,
    fun p hp => ?_⟩
  · exact (Complex.equivRealProdCLM.symm.contDiff.comp (hsin.prodMk him)).prodMk hh
  · have h1 := abs_lt.1 (hqb p.1)
    have h2 := abs_lt.1 (hqb p.2.1)
    have h3 := hcos p.2.2
    have h4 := Real.cos_le_one (θ p.2.2)
    have h5 := Real.abs_sin_le_one (θ p.2.2)
    have e : (wrapBand (q p.2.1) (2 * q p.2.2 - 1)).im =
      -3 + q p.2.1 * (3 - Real.cos (θ p.2.2)) := rfl
    have h6 : (wrapBand (q p.2.1) (2 * q p.2.2 - 1)).im < -(1 / 2) := by
      rw [e]
      nlinarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine lt_of_lt_of_le ?_ (Complex.abs_im_le_norm _)
      rw [lt_abs]
      right
      linarith
    · exact lt_of_le_of_lt h5 (by norm_num)
    · rw [abs_lt]
      constructor
      · rw [e]
        nlinarith
      · linarith
    · rw [abs_lt]
      constructor <;> linarith
  · have hq' : ∀ x, HasDerivAt q (deriv q x) x := fun x =>
      (hq.differentiable (by simp) x).hasDerivAt
    have hθ' : HasDerivAt θ (π * (2 * deriv q p.2.2) / 6) p.2.2 :=
      ((((hq' p.2.2).const_mul 2).sub_const 1).const_mul π).div_const 6
    have h23 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.2.2)
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (.snd ℝ ℝ (ℝ × ℝ))) p := hasFDerivAt_snd.snd
    have h22 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.2.1)
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (.snd ℝ ℝ (ℝ × ℝ))) p := hasFDerivAt_snd.fst
    have h21 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.1) (.fst ℝ ℝ (ℝ × ℝ)) p := hasFDerivAt_fst
    have h0 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => θ p.2.2) _ p :=
      HasDerivAt.comp_hasFDerivAt (h₂ := θ) p hθ' h23
    have h1 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => Real.sin (θ p.2.2)) _ p := h0.sin
    have h2 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => q p.2.1) _ p :=
      HasDerivAt.comp_hasFDerivAt (h₂ := q) p (hq' p.2.1) h22
    have h3 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => q p.1) _ p :=
      HasDerivAt.comp_hasFDerivAt (h₂ := q) p (hq' p.1) h21
    have key := (Complex.equivRealProdCLM.symm.hasFDerivAt.comp p
      (h1.prodMk ((h2.mul (h0.cos.const_sub 3)).const_add (-3)))).prodMk (h3.mul_const (1 / 64))
    simp only [div_eq_mul_one_div (q _) (64 : ℝ)]
    refine (congrArg (fun L : ℝ × ℝ × ℝ →L[ℝ] ℂ × ℝ => Injective L) key.fderiv).mpr
      ((injective_iff_map_eq_zero _).2 fun v hv => ?_)
    have e1 := congrArg Prod.fst hv
    have e2 := congrArg Prod.snd hv
    simp at e1 e2
    have h5 : v.2.2 = 0 := (e1.1.resolve_left (by linarith [hcos p.2.2])).resolve_left (hqd _)
    rw [h5] at e1
    simp [hqd, (by linarith [Real.cos_le_one (θ p.2.2)] : 3 - Real.cos (θ p.2.2) ≠ 0)] at e1
    exact Prod.ext (e2.resolve_left (hqd _)) (Prod.ext e1 h5)
  · show (wrapBand (q p.2.1) (2 * q p.2.2 - 1), q p.1 / 64) = _
    rw [hq1 p.1 ⟨hp.1.1, hp.2.1⟩, hq1 p.2.1 ⟨hp.1.2.1, hp.2.2.1⟩, hq1 p.2.2 ⟨hp.1.2.2, hp.2.2.2⟩]

end Links5.Cerf
