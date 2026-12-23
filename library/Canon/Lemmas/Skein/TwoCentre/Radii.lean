/-
Circles and lines in two-centre coordinates.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Circles and lines in two-centre coordinates

For a real number `f` the map `W ↦ W ^ 2 - f ^ 2` of the complex plane sends a point to the
product of its differences from the two centres `f` and `-f`.  It sends the circle of radius
`P > |f|` about the origin to a circle round the origin, the two horizontal lines `|Im W| = τ`
to a parabola round the origin, and the two vertical lines `|Re W| = d`, `0 < d < f`, to a
parabola which the rays from the origin near the negative real axis cross twice.  This file
writes these curves in polar coordinates about the origin: the distance from the origin to
the curve along the ray of angle `α`, and the position of a point `W` with respect to the
circle or to the lines in terms of the polar coordinates `(r, α)` of `W ^ 2 - f ^ 2`.

## Main definitions and statements

* `Skein.TwoCentre.circleRadius f P α`, `Skein.TwoCentre.norm_le_iff_le_circleRadius`: the
  circle of radius `P`.
* `Skein.TwoCentre.horizRadius f τ α`, `Skein.TwoCentre.abs_im_le_iff_le_horizRadius`: the
  horizontal lines at the distance `τ` from the real axis; the radius is defined for
  `cos α < 1`.
* `Skein.TwoCentre.vertRadius f d α`, `Skein.TwoCentre.abs_re_le_iff_vertRadius_le`: the
  first crossing of the ray with the vertical lines at the distance `d` from the imaginary
  axis; the radius is defined for `cos α < 0` and `f |sin α| ≤ d`, and the comparison holds up
  to the radius `-2 f² cos α`, where the ray meets the circle of radius `f`.
* `Skein.TwoCentre.contDiffOn_circleRadius`, `Skein.TwoCentre.contDiffOn_horizRadius`,
  `Skein.TwoCentre.contDiffOn_vertRadius`: the radii are smooth functions of the parameter and
  of the angle.
* `Skein.TwoCentre.circleRadius_lt_circleRadius`, `Skein.TwoCentre.horizRadius_lt_horizRadius`,
  `Skein.TwoCentre.vertRadius_lt_vertRadius`: they are strictly monotone in the parameter.
-/

open scoped ContDiff

noncomputable section

namespace Skein.TwoCentre

variable {f P τ d r α : ℝ} {W : ℂ}

/-- The real and the imaginary part of the equation `W ^ 2 = r exp (iα) + f ^ 2`. -/
theorem re_sq_sub_im_sq_and_of_sq_eq
    (hW : W ^ 2 = (r : ℂ) * Complex.exp (α * Complex.I) + (f : ℂ) ^ 2) :
    W.re ^ 2 - W.im ^ 2 = r * Real.cos α + f ^ 2 ∧ 2 * W.re * W.im = r * Real.sin α := by
  have h1 := congrArg Complex.re hW
  have h2 := congrArg Complex.im hW
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at h1 h2
  simp only [sq, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
    sub_zero, zero_mul, add_zero, zero_add] at h1 h2
  constructor
  · rw [sq, sq]
    linarith
  · linarith

/-! ### The circle -/

/-- The distance from the origin, along the ray of angle `α`, to the image under
`W ↦ W ^ 2 - f ^ 2` of the circle of radius `P` about the origin. -/
def circleRadius (f P α : ℝ) : ℝ :=
  -(f ^ 2 * Real.cos α) + √(P ^ 4 - f ^ 4 * Real.sin α ^ 2)

/-- The radius of the image of the circle is periodic in the angle. -/
theorem circleRadius_add_two_pi (f P α : ℝ) :
    circleRadius f P (α + 2 * Real.pi) = circleRadius f P α := by
  rw [circleRadius, circleRadius, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Fourth powers: `f ^ 4 < P ^ 4` when `|f| < P`. -/
private theorem pow_four_lt (hfP : |f| < P) : f ^ 4 < P ^ 4 := by
  have h := pow_lt_pow_left₀ hfP (abs_nonneg f) (n := 4) (by norm_num)
  rwa [show |f| ^ 4 = f ^ 4 by rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sq_abs, ← pow_mul]]
    at h

/-- The square root in the radius of the image of the circle exceeds `f ^ 2 |cos α|`. -/
private theorem sq_mul_cos_lt (hfP : |f| < P) (α : ℝ) :
    (f ^ 2 * Real.cos α) ^ 2 < P ^ 4 - f ^ 4 * Real.sin α ^ 2 := by
  have h4 := pow_four_lt hfP
  have hcs := Real.sin_sq_add_cos_sq α
  have : (f ^ 2 * Real.cos α) ^ 2 + f ^ 4 * Real.sin α ^ 2 = f ^ 4 := by
    linear_combination f ^ 4 * hcs
  linarith

/-- The image of a circle round the two centres goes round the origin. -/
theorem circleRadius_pos (hfP : |f| < P) (α : ℝ) : 0 < circleRadius f P α := by
  have h := Real.lt_sqrt_of_sq_lt (sq_mul_cos_lt hfP α)
  rw [circleRadius]
  linarith

/-- The difference between the radius of the image of the circle and `r`, times a cofactor, is
`P ^ 4` minus the fourth power of the norm of a point with image `(r, α)`. -/
private theorem circleRadius_factor (hfP : |f| < P) (r α : ℝ) :
    (circleRadius f P α - r) *
        (r + f ^ 2 * Real.cos α + √(P ^ 4 - f ^ 4 * Real.sin α ^ 2)) =
      P ^ 4 - (r ^ 2 + 2 * r * f ^ 2 * Real.cos α + f ^ 4) := by
  have hS : √(P ^ 4 - f ^ 4 * Real.sin α ^ 2) ^ 2 = P ^ 4 - f ^ 4 * Real.sin α ^ 2 :=
    Real.sq_sqrt (le_trans (sq_nonneg _) (sq_mul_cos_lt hfP α).le)
  rw [circleRadius]
  linear_combination hS - f ^ 4 * Real.sin_sq_add_cos_sq α

/-- The cofactor in `circleRadius_factor` is positive for `r ≥ 0`. -/
private theorem circleRadius_cofactor_pos (hfP : |f| < P) (hr : 0 ≤ r) (α : ℝ) :
    0 < r + f ^ 2 * Real.cos α + √(P ^ 4 - f ^ 4 * Real.sin α ^ 2) := by
  have h := Real.lt_sqrt_of_sq_lt
    (show (-(f ^ 2 * Real.cos α)) ^ 2 < P ^ 4 - f ^ 4 * Real.sin α ^ 2 by
      rw [neg_sq]; exact sq_mul_cos_lt hfP α)
  linarith

/-- The fourth power of the norm of a point, in the polar coordinates `(r, α)` of its image
under `W ↦ W ^ 2 - f ^ 2`. -/
private theorem norm_pow_four_of_sq_eq
    (hW : W ^ 2 = (r : ℂ) * Complex.exp (α * Complex.I) + (f : ℂ) ^ 2) :
    ‖W‖ ^ 4 = r ^ 2 + 2 * r * f ^ 2 * Real.cos α + f ^ 4 := by
  obtain ⟨h1, h2⟩ := re_sq_sub_im_sq_and_of_sq_eq hW
  have hn : ‖W‖ ^ 2 = W.re ^ 2 + W.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hcs := Real.sin_sq_add_cos_sq α
  have e : ‖W‖ ^ 4 = (W.re ^ 2 - W.im ^ 2) ^ 2 + (2 * W.re * W.im) ^ 2 := by
    rw [show ‖W‖ ^ 4 = (‖W‖ ^ 2) ^ 2 by ring, hn]
    ring
  rw [e, h1, h2]
  linear_combination r ^ 2 * hcs

/-- A point lies in the closed disc of radius `P` about the origin if and only if its image
under `W ↦ W ^ 2 - f ^ 2`, of polar coordinates `(r, α)`, has `r` at most the radius of the
image of the circle. -/
theorem norm_le_iff_le_circleRadius (hfP : |f| < P) (hr : 0 ≤ r)
    (hW : W ^ 2 = (r : ℂ) * Complex.exp (α * Complex.I) + (f : ℂ) ^ 2) :
    ‖W‖ ≤ P ↔ r ≤ circleRadius f P α := by
  have hP : 0 ≤ P := (abs_nonneg f).trans hfP.le
  have h4 := norm_pow_four_of_sq_eq hW
  have hfac := circleRadius_factor hfP r α
  have hpos := circleRadius_cofactor_pos hfP hr α
  rw [← pow_le_pow_iff_left₀ (norm_nonneg W) hP (n := 4) (by norm_num), h4, ← sub_nonneg,
    ← hfac, mul_nonneg_iff_of_pos_right hpos, sub_nonneg]

/-- A point lies in the open disc of radius `P` about the origin if and only if its image
under `W ↦ W ^ 2 - f ^ 2`, of polar coordinates `(r, α)`, has `r` less than the radius of the
image of the circle. -/
theorem norm_lt_iff_lt_circleRadius (hfP : |f| < P) (hr : 0 ≤ r)
    (hW : W ^ 2 = (r : ℂ) * Complex.exp (α * Complex.I) + (f : ℂ) ^ 2) :
    ‖W‖ < P ↔ r < circleRadius f P α := by
  have hP : 0 ≤ P := (abs_nonneg f).trans hfP.le
  have h4 := norm_pow_four_of_sq_eq hW
  have hfac := circleRadius_factor hfP r α
  have hpos := circleRadius_cofactor_pos hfP hr α
  rw [← pow_lt_pow_iff_left₀ (norm_nonneg W) hP (n := 4) (by norm_num), h4, ← sub_pos,
    ← hfac, mul_pos_iff_of_pos_right hpos, sub_pos]

/-- The radius of the image of the circle of radius `P` increases with `P`. -/
theorem circleRadius_lt_circleRadius {P' : ℝ} (hfP : |f| < P) (hP : P < P') (α : ℝ) :
    circleRadius f P α < circleRadius f P' α := by
  have h0 : 0 ≤ P := (abs_nonneg f).trans hfP.le
  have h4 : P ^ 4 < P' ^ 4 := pow_lt_pow_left₀ hP h0 (by norm_num)
  have h := Real.sqrt_lt_sqrt (le_trans (sq_nonneg _) (sq_mul_cos_lt hfP α).le)
    (show P ^ 4 - f ^ 4 * Real.sin α ^ 2 < P' ^ 4 - f ^ 4 * Real.sin α ^ 2 by linarith)
  rw [circleRadius, circleRadius]
  linarith

/-- The radius of the image of the circle of radius `P` is a smooth function of `P > |f|` and
of the angle. -/
theorem contDiffOn_circleRadius (f : ℝ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => circleRadius f p.1 p.2) {p | |f| < p.1} := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => -(f ^ 2 * Real.cos p.2) :=
    (contDiff_const.mul (Real.contDiff_cos.comp contDiff_snd)).neg
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.1 ^ 4 - f ^ 4 * Real.sin p.2 ^ 2 :=
    (contDiff_fst.pow 4).sub (contDiff_const.mul ((Real.contDiff_sin.comp contDiff_snd).pow 2))
  exact h1.contDiffOn.add (h2.contDiffOn.sqrt fun p hp =>
    (lt_of_le_of_lt (sq_nonneg _) (sq_mul_cos_lt (show |f| < p.1 from hp) p.2)).ne')

/-! ### The horizontal lines -/

/-- The distance from the origin, along the ray of angle `α`, to the image under
`W ↦ W ^ 2 - f ^ 2` of the horizontal lines at the distance `τ` from the real axis: a
parabola round the origin, with the positive real axis as its axis. -/
def horizRadius (f τ α : ℝ) : ℝ :=
  2 * τ * (τ ^ 2 + f ^ 2) / (√(τ ^ 2 + f ^ 2 * Real.sin α ^ 2) - τ * Real.cos α)

/-- The radius of the image of the horizontal lines is periodic in the angle. -/
theorem horizRadius_add_two_pi (f τ α : ℝ) :
    horizRadius f τ (α + 2 * Real.pi) = horizRadius f τ α := by
  rw [horizRadius, horizRadius, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The square of the square root in the radius of the image of the horizontal lines. -/
private theorem sq_sqrt_horiz (f τ α : ℝ) :
    √(τ ^ 2 + f ^ 2 * Real.sin α ^ 2) ^ 2 = τ ^ 2 + f ^ 2 * Real.sin α ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- The denominator of the radius of the image of the horizontal lines is positive off the
positive real axis. -/
private theorem horiz_denom_pos (f : ℝ) (hτ : 0 < τ) (hα : Real.cos α < 1) :
    0 < √(τ ^ 2 + f ^ 2 * Real.sin α ^ 2) - τ * Real.cos α := by
  have h1 : |τ| ≤ √(τ ^ 2 + f ^ 2 * Real.sin α ^ 2) :=
    Real.abs_le_sqrt (le_add_of_nonneg_right (by positivity))
  rw [abs_of_pos hτ] at h1
  nlinarith

/-- The conjugate of the denominator of the radius of the image of the horizontal lines is not
negative. -/
private theorem horiz_cofactor_nonneg (f τ α : ℝ) :
    0 ≤ √(τ ^ 2 + f ^ 2 * Real.sin α ^ 2) + τ * Real.cos α := by
  have h1 : |τ * Real.cos α| ≤ √(τ ^ 2 + f ^ 2 * Real.sin α ^ 2) := by
    refine Real.abs_le_sqrt ?_
    have hcs := Real.sin_sq_add_cos_sq α
    nlinarith [sq_nonneg (τ * Real.sin α), sq_nonneg (f * Real.sin α)]
  linarith [neg_abs_le (τ * Real.cos α)]

/-- The image of the horizontal lines goes round the origin. -/
theorem horizRadius_pos (f : ℝ) (hτ : 0 < τ) (hα : Real.cos α < 1) : 0 < horizRadius f τ α :=
  div_pos (by positivity) (horiz_denom_pos f hτ hα)

/-- The numerator of the radius of the image of the horizontal lines minus its denominator
times `r`, times a conjugate factor, as a polynomial in `r`, `cos α` and `sin α`. -/
private theorem horiz_factor (f τ r α : ℝ) :
    (2 * τ * (τ ^ 2 + f ^ 2) - (√(τ ^ 2 + f ^ 2 * Real.sin α ^ 2) - τ * Real.cos α) * r) *
        ((√(τ ^ 2 + f ^ 2 * Real.sin α ^ 2) + τ * Real.cos α) * r + 2 * τ * (τ ^ 2 + f ^ 2)) =
      (τ ^ 2 + f ^ 2) *
        (4 * τ ^ 2 * (r * Real.cos α + f ^ 2 + τ ^ 2) - r ^ 2 * Real.sin α ^ 2) := by
  linear_combination (-r ^ 2) * sq_sqrt_horiz f τ α + τ ^ 2 * r ^ 2 * Real.sin_sq_add_cos_sq α

/-- The product of `horiz_factor` for a point `W` with image `(r, α)`: up to positive factors
it is `τ ^ 2 - (Im W) ^ 2`. -/
private theorem horiz_factor_point
    (hW : W ^ 2 = (r : ℂ) * Complex.exp (α * Complex.I) + (f : ℂ) ^ 2) (τ : ℝ) :
    (2 * τ * (τ ^ 2 + f ^ 2) - (√(τ ^ 2 + f ^ 2 * Real.sin α ^ 2) - τ * Real.cos α) * r) *
        ((√(τ ^ 2 + f ^ 2 * Real.sin α ^ 2) + τ * Real.cos α) * r + 2 * τ * (τ ^ 2 + f ^ 2)) =
      4 * (τ ^ 2 + f ^ 2) * (W.re ^ 2 + τ ^ 2) * (τ ^ 2 - W.im ^ 2) := by
  obtain ⟨h1, h2⟩ := re_sq_sub_im_sq_and_of_sq_eq hW
  rw [horiz_factor]
  linear_combination (τ ^ 2 + f ^ 2) * (r * Real.sin α + 2 * W.re * W.im) * h2 -
    4 * τ ^ 2 * (τ ^ 2 + f ^ 2) * h1

/-- A point lies in the closed strip between the two horizontal lines at the distance `τ` from
the real axis if and only if its image under `W ↦ W ^ 2 - f ^ 2`, of polar coordinates
`(r, α)`, has `r` at most the radius of the image of the lines. -/
theorem abs_im_le_iff_le_horizRadius (hτ : 0 < τ) (hα : Real.cos α < 1) (hr : 0 ≤ r)
    (hW : W ^ 2 = (r : ℂ) * Complex.exp (α * Complex.I) + (f : ℂ) ^ 2) :
    |W.im| ≤ τ ↔ r ≤ horizRadius f τ α := by
  have hD := horiz_denom_pos f hτ hα
  have hE : 0 < (√(τ ^ 2 + f ^ 2 * Real.sin α ^ 2) + τ * Real.cos α) * r +
      2 * τ * (τ ^ 2 + f ^ 2) :=
    add_pos_of_nonneg_of_pos (mul_nonneg (horiz_cofactor_nonneg f τ α) hr) (by positivity)
  have hk : 0 < 4 * (τ ^ 2 + f ^ 2) * (W.re ^ 2 + τ ^ 2) := by positivity
  rw [horizRadius, le_div_iff₀ hD, ← abs_of_pos hτ, ← sq_le_sq, abs_of_pos hτ, ← sub_nonneg,
    ← mul_nonneg_iff_of_pos_left hk, ← horiz_factor_point hW τ, mul_nonneg_iff_of_pos_right hE,
    sub_nonneg, mul_comm r]

/-- A point lies in the open strip between the two horizontal lines at the distance `τ` from
the real axis if and only if its image under `W ↦ W ^ 2 - f ^ 2`, of polar coordinates
`(r, α)`, has `r` less than the radius of the image of the lines. -/
theorem abs_im_lt_iff_lt_horizRadius (hτ : 0 < τ) (hα : Real.cos α < 1) (hr : 0 ≤ r)
    (hW : W ^ 2 = (r : ℂ) * Complex.exp (α * Complex.I) + (f : ℂ) ^ 2) :
    |W.im| < τ ↔ r < horizRadius f τ α := by
  have hD := horiz_denom_pos f hτ hα
  have hE : 0 < (√(τ ^ 2 + f ^ 2 * Real.sin α ^ 2) + τ * Real.cos α) * r +
      2 * τ * (τ ^ 2 + f ^ 2) :=
    add_pos_of_nonneg_of_pos (mul_nonneg (horiz_cofactor_nonneg f τ α) hr) (by positivity)
  have hk : 0 < 4 * (τ ^ 2 + f ^ 2) * (W.re ^ 2 + τ ^ 2) := by positivity
  rw [horizRadius, lt_div_iff₀ hD, ← abs_of_pos hτ, ← sq_lt_sq, abs_of_pos hτ, ← sub_pos,
    ← mul_pos_iff_of_pos_left hk, ← horiz_factor_point hW τ, mul_pos_iff_of_pos_right hE,
    sub_pos, mul_comm r]

/-- The radius of the image of the horizontal lines at the distance `τ` from the real axis
increases with `τ`. -/
theorem horizRadius_lt_horizRadius {τ' : ℝ} (f : ℝ) (hτ : 0 < τ) (hττ' : τ < τ')
    (hα : Real.cos α < 1) : horizRadius f τ α < horizRadius f τ' α := by
  have hτ' : 0 < τ' := hτ.trans hττ'
  set r := horizRadius f τ α with hr_def
  have hr : 0 < r := horizRadius_pos f hτ hα
  have hD := horiz_denom_pos f hτ hα
  have hD' := horiz_denom_pos f hτ' hα
  have h0 : 2 * τ * (τ ^ 2 + f ^ 2) -
      (√(τ ^ 2 + f ^ 2 * Real.sin α ^ 2) - τ * Real.cos α) * r = 0 := by
    rw [hr_def, horizRadius]
    field_simp
    ring
  have h1 := horiz_factor f τ r α
  rw [h0, zero_mul] at h1
  have h2 : 4 * τ ^ 2 * (r * Real.cos α + f ^ 2 + τ ^ 2) - r ^ 2 * Real.sin α ^ 2 = 0 := by
    rcases mul_eq_zero.1 h1.symm with h | h
    · have : 0 < τ ^ 2 + f ^ 2 := by positivity
      linarith
    · exact h
  have h3 : 0 ≤ r * Real.cos α + f ^ 2 + τ ^ 2 := by
    have : 0 ≤ 4 * τ ^ 2 * (r * Real.cos α + f ^ 2 + τ ^ 2) := by
      rw [sub_eq_zero.1 h2]
      positivity
    exact nonneg_of_mul_nonneg_right this (by positivity)
  have hE : 0 < (√(τ' ^ 2 + f ^ 2 * Real.sin α ^ 2) + τ' * Real.cos α) * r +
      2 * τ' * (τ' ^ 2 + f ^ 2) :=
    add_pos_of_nonneg_of_pos (mul_nonneg (horiz_cofactor_nonneg f τ' α) hr.le) (by positivity)
  have h4 : 0 < (τ' ^ 2 + f ^ 2) *
      (4 * τ' ^ 2 * (r * Real.cos α + f ^ 2 + τ' ^ 2) - r ^ 2 * Real.sin α ^ 2) := by
    refine mul_pos (by positivity) ?_
    have e : 4 * τ' ^ 2 * (r * Real.cos α + f ^ 2 + τ' ^ 2) - r ^ 2 * Real.sin α ^ 2 =
        4 * (τ' ^ 2 - τ ^ 2) * (r * Real.cos α + f ^ 2 + τ ^ 2 + τ' ^ 2) := by
      linear_combination h2
    rw [e]
    have : 0 < τ' ^ 2 - τ ^ 2 := by nlinarith
    positivity
  rw [← horiz_factor f τ' r α, mul_pos_iff_of_pos_right hE, sub_pos] at h4
  rw [horizRadius, lt_div_iff₀ hD', mul_comm r]
  exact h4

/-- The radius of the image of the horizontal lines at the distance `τ` from the real axis is
a smooth function of `τ > 0` and of the angle, off the positive real axis. -/
theorem contDiffOn_horizRadius (f : ℝ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => horizRadius f p.1 p.2)
      {p | 0 < p.1 ∧ Real.cos p.2 < 1} := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => 2 * p.1 * (p.1 ^ 2 + f ^ 2) :=
    (contDiff_const.mul contDiff_fst).mul ((contDiff_fst.pow 2).add contDiff_const)
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.1 ^ 2 + f ^ 2 * Real.sin p.2 ^ 2 :=
    (contDiff_fst.pow 2).add (contDiff_const.mul ((Real.contDiff_sin.comp contDiff_snd).pow 2))
  have h3 : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.1 * Real.cos p.2 :=
    contDiff_fst.mul (Real.contDiff_cos.comp contDiff_snd)
  refine h1.contDiffOn.div ((h2.contDiffOn.sqrt fun p hp => ?_).sub h3.contDiffOn)
    fun p hp => (horiz_denom_pos f hp.1 hp.2).ne'
  exact (add_pos_of_pos_of_nonneg (pow_pos hp.1 2) (by positivity)).ne'

/-- At the angles of the negative real axis the radius of the image of the horizontal lines is
`τ ^ 2 + f ^ 2`. -/
theorem horizRadius_of_cos_eq_neg_one (f : ℝ) (hτ : 0 < τ) (hα : Real.cos α = -1) :
    horizRadius f τ α = τ ^ 2 + f ^ 2 := by
  have hs : Real.sin α = 0 := by
    have h := Real.sin_sq_add_cos_sq α
    rw [hα] at h
    have h2 : Real.sin α ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff two_ne_zero |>.1 h2
  rw [horizRadius, hα, hs, show τ ^ 2 + f ^ 2 * 0 ^ 2 = τ ^ 2 by ring, Real.sqrt_sq hτ.le]
  field_simp
  ring

/-- **The radius of a point of the horizontal lines.**  A point of the horizontal lines at the
distance `τ` from the real axis, whose image under `W ↦ W ^ 2 - f ^ 2` has the polar
coordinates `(r, α)`, has the radius of the image of the lines. -/
theorem eq_horizRadius_of_abs_im_eq (hτ : 0 < τ) (hα : Real.cos α < 1) (hr : 0 ≤ r)
    (hW : W ^ 2 = (r : ℂ) * Complex.exp (α * Complex.I) + (f : ℂ) ^ 2) (him : |W.im| = τ) :
    r = horizRadius f τ α := by
  have h1 := (abs_im_le_iff_le_horizRadius hτ hα hr hW).1 him.le
  have h2 : ¬ r < horizRadius f τ α := fun h => by
    have h3 := (abs_im_lt_iff_lt_horizRadius hτ hα hr hW).2 h
    rw [him] at h3
    exact lt_irrefl _ h3
  exact le_antisymm h1 (not_lt.1 h2)

/-- **The radius of the image of the horizontal lines increases with their distance.**  The
derivative of `horizRadius f τ α` in `τ` is positive. -/
theorem exists_hasDerivAt_horizRadius_pos (f : ℝ) (hτ : 0 < τ) (hα : Real.cos α < 1) :
    ∃ v : ℝ, 0 < v ∧ HasDerivAt (fun τ' => horizRadius f τ' α) v τ := by
  have hS0 : 0 < τ ^ 2 + f ^ 2 * Real.sin α ^ 2 := by positivity
  have hSpos : 0 < √(τ ^ 2 + f ^ 2 * Real.sin α ^ 2) := Real.sqrt_pos.2 hS0
  have hD := horiz_denom_pos f hτ hα
  have hSsq := sq_sqrt_horiz f τ α
  have h1 : HasDerivAt (fun τ' : ℝ => 2 * τ' * (τ' ^ 2 + f ^ 2))
      (2 * (τ ^ 2 + f ^ 2) + 2 * τ * (2 * τ)) τ := by
    have ha : HasDerivAt (fun τ' : ℝ => 2 * τ') 2 τ := by
      simpa using (hasDerivAt_id τ).const_mul (2 : ℝ)
    have hb : HasDerivAt (fun τ' : ℝ => τ' ^ 2 + f ^ 2) (2 * τ) τ := by
      simpa using ((hasDerivAt_id τ).pow 2).add_const (f ^ 2)
    exact ha.mul hb
  have h2 : HasDerivAt (fun τ' : ℝ => √(τ' ^ 2 + f ^ 2 * Real.sin α ^ 2))
      (2 * τ / (2 * √(τ ^ 2 + f ^ 2 * Real.sin α ^ 2))) τ := by
    have hb : HasDerivAt (fun τ' : ℝ => τ' ^ 2 + f ^ 2 * Real.sin α ^ 2) (2 * τ) τ := by
      simpa using ((hasDerivAt_id τ).pow 2).add_const (f ^ 2 * Real.sin α ^ 2)
    exact hb.sqrt hS0.ne'
  have h3 : HasDerivAt (fun τ' : ℝ => √(τ' ^ 2 + f ^ 2 * Real.sin α ^ 2) - τ' * Real.cos α)
      (2 * τ / (2 * √(τ ^ 2 + f ^ 2 * Real.sin α ^ 2)) - Real.cos α) τ := by
    have hc : HasDerivAt (fun τ' : ℝ => τ' * Real.cos α) (Real.cos α) τ := by
      simpa using (hasDerivAt_id τ).mul_const (Real.cos α)
    exact h2.sub hc
  refine ⟨_, div_pos ?_ (pow_pos hD 2), h1.div h3 hD.ne'⟩
  have e : 2 * τ / (2 * √(τ ^ 2 + f ^ 2 * Real.sin α ^ 2)) *
      √(τ ^ 2 + f ^ 2 * Real.sin α ^ 2) = τ := by
    field_simp
  have key : ((2 * (τ ^ 2 + f ^ 2) + 2 * τ * (2 * τ)) *
      (√(τ ^ 2 + f ^ 2 * Real.sin α ^ 2) - τ * Real.cos α) -
        2 * τ * (τ ^ 2 + f ^ 2) *
          (2 * τ / (2 * √(τ ^ 2 + f ^ 2 * Real.sin α ^ 2)) - Real.cos α)) *
      √(τ ^ 2 + f ^ 2 * Real.sin α ^ 2) =
      2 * (Real.sin α ^ 2 * (τ ^ 2 + f ^ 2) ^ 2 +
        τ ^ 2 * (√(τ ^ 2 + f ^ 2 * Real.sin α ^ 2) - τ * Real.cos α) ^ 2) := by
    linear_combination (-(2 * τ * (τ ^ 2 + f ^ 2))) * e + (4 * τ ^ 2 + 2 * f ^ 2) * hSsq -
      2 * τ ^ 4 * Real.sin_sq_add_cos_sq α
  have hpos : 0 < 2 * (Real.sin α ^ 2 * (τ ^ 2 + f ^ 2) ^ 2 +
      τ ^ 2 * (√(τ ^ 2 + f ^ 2 * Real.sin α ^ 2) - τ * Real.cos α) ^ 2) := by
    have := mul_pos (pow_pos hτ 2) (pow_pos hD 2)
    positivity
  rw [← key] at hpos
  exact (mul_pos_iff_of_pos_right hSpos).1 hpos

/-! ### The vertical lines -/

/-- The distance from the origin, along the ray of angle `α`, to the first point of the image
under `W ↦ W ^ 2 - f ^ 2` of the vertical lines at the distance `d` from the imaginary axis:
a parabola with the negative real axis as its axis, which does not go round the origin when
`d < f`. -/
def vertRadius (f d α : ℝ) : ℝ :=
  2 * d * (f ^ 2 - d ^ 2) / (√(d ^ 2 - f ^ 2 * Real.sin α ^ 2) - d * Real.cos α)

/-- The radius of the first crossing with the image of the vertical lines is periodic in the
angle. -/
theorem vertRadius_add_two_pi (f d α : ℝ) :
    vertRadius f d (α + 2 * Real.pi) = vertRadius f d α := by
  rw [vertRadius, vertRadius, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The denominator of the radius of the first crossing with the image of the vertical lines
is positive on the rays of the left half-plane. -/
private theorem vert_denom_pos (f : ℝ) (hd : 0 < d) (hα : Real.cos α < 0) :
    0 < √(d ^ 2 - f ^ 2 * Real.sin α ^ 2) - d * Real.cos α := by
  have h1 := Real.sqrt_nonneg (d ^ 2 - f ^ 2 * Real.sin α ^ 2)
  nlinarith

/-- The first crossing of the ray with the image of the vertical lines is at a positive
distance. -/
theorem vertRadius_pos (hd : 0 < d) (hdf : d < f) (hα : Real.cos α < 0) :
    0 < vertRadius f d α := by
  have : 0 < f ^ 2 - d ^ 2 := by nlinarith
  exact div_pos (by positivity) (vert_denom_pos f hd hα)

/-- The denominator of the radius of the first crossing with the image of the vertical lines
times `r`, minus its numerator, times a conjugate factor, as a polynomial in `r`, `cos α` and
`sin α`. -/
private theorem vert_factor (hs : f ^ 2 * Real.sin α ^ 2 ≤ d ^ 2) (r : ℝ) :
    ((√(d ^ 2 - f ^ 2 * Real.sin α ^ 2) - d * Real.cos α) * r - 2 * d * (f ^ 2 - d ^ 2)) *
        ((√(d ^ 2 - f ^ 2 * Real.sin α ^ 2) + d * Real.cos α) * r + 2 * d * (f ^ 2 - d ^ 2)) =
      (f ^ 2 - d ^ 2) *
        (4 * d ^ 2 * (d ^ 2 - f ^ 2 - r * Real.cos α) - r ^ 2 * Real.sin α ^ 2) := by
  have hS : √(d ^ 2 - f ^ 2 * Real.sin α ^ 2) ^ 2 = d ^ 2 - f ^ 2 * Real.sin α ^ 2 :=
    Real.sq_sqrt (sub_nonneg.2 hs)
  linear_combination r ^ 2 * hS - d ^ 2 * r ^ 2 * Real.sin_sq_add_cos_sq α

/-- The product of `vert_factor` for a point `W` with image `(r, α)`: up to positive factors
it is `d ^ 2 - (Re W) ^ 2`. -/
private theorem vert_factor_point (hs : f ^ 2 * Real.sin α ^ 2 ≤ d ^ 2)
    (hW : W ^ 2 = (r : ℂ) * Complex.exp (α * Complex.I) + (f : ℂ) ^ 2) :
    ((√(d ^ 2 - f ^ 2 * Real.sin α ^ 2) - d * Real.cos α) * r - 2 * d * (f ^ 2 - d ^ 2)) *
        ((√(d ^ 2 - f ^ 2 * Real.sin α ^ 2) + d * Real.cos α) * r + 2 * d * (f ^ 2 - d ^ 2)) =
      4 * (f ^ 2 - d ^ 2) * (W.im ^ 2 + d ^ 2) * (d ^ 2 - W.re ^ 2) := by
  obtain ⟨h1, h2⟩ := re_sq_sub_im_sq_and_of_sq_eq hW
  rw [vert_factor hs]
  linear_combination (f ^ 2 - d ^ 2) * (r * Real.sin α + 2 * W.re * W.im) * h2 +
    4 * d ^ 2 * (f ^ 2 - d ^ 2) * h1

/-- The first crossing of the ray of angle `α` with the image of the vertical lines comes
before its crossing, at the radius `-2 f² cos α`, with the image of the circle of radius `f`
about the origin. -/
theorem vertRadius_le_neg_mul_cos (hd : 0 < d) (hα : Real.cos α < 0)
    (hs : f ^ 2 * Real.sin α ^ 2 ≤ d ^ 2) : vertRadius f d α ≤ -(2 * f ^ 2 * Real.cos α) := by
  have hS : √(d ^ 2 - f ^ 2 * Real.sin α ^ 2) ^ 2 = d ^ 2 - f ^ 2 * Real.sin α ^ 2 :=
    Real.sq_sqrt (sub_nonneg.2 hs)
  have h0 := Real.sqrt_nonneg (d ^ 2 - f ^ 2 * Real.sin α ^ 2)
  rw [vertRadius, div_le_iff₀ (vert_denom_pos f hd hα)]
  have e : -(2 * f ^ 2 * Real.cos α) * (√(d ^ 2 - f ^ 2 * Real.sin α ^ 2) - d * Real.cos α) -
      2 * d * (f ^ 2 - d ^ 2) =
      2 * f ^ 2 * (-Real.cos α) * √(d ^ 2 - f ^ 2 * Real.sin α ^ 2) +
        2 * d * √(d ^ 2 - f ^ 2 * Real.sin α ^ 2) ^ 2 := by
    linear_combination (-2 * d) * hS + 2 * d * f ^ 2 * Real.sin_sq_add_cos_sq α
  have : 0 ≤ 2 * f ^ 2 * (-Real.cos α) * √(d ^ 2 - f ^ 2 * Real.sin α ^ 2) +
      2 * d * √(d ^ 2 - f ^ 2 * Real.sin α ^ 2) ^ 2 := by
    have : 0 ≤ -Real.cos α := by linarith
    positivity
  linarith

/-- The conjugate factor of `vert_factor` is positive up to the radius `-2 f ^ 2 cos α`, where
the ray meets the image of the circle of radius `f`. -/
private theorem vert_cofactor_pos (hd : 0 < d) (hdf : d < f) (hα : Real.cos α < 0)
    (hs : f ^ 2 * Real.sin α ^ 2 < d ^ 2) (hr : 0 < r)
    (hr' : r ≤ -(2 * f ^ 2 * Real.cos α)) :
    0 < (√(d ^ 2 - f ^ 2 * Real.sin α ^ 2) + d * Real.cos α) * r + 2 * d * (f ^ 2 - d ^ 2) := by
  have hS : √(d ^ 2 - f ^ 2 * Real.sin α ^ 2) ^ 2 = d ^ 2 - f ^ 2 * Real.sin α ^ 2 :=
    Real.sq_sqrt (sub_nonneg.2 hs.le)
  have h0 : 0 < √(d ^ 2 - f ^ 2 * Real.sin α ^ 2) := Real.sqrt_pos.2 (sub_pos.2 hs)
  have hM : 0 < 2 * d * (f ^ 2 - d ^ 2) := by
    have : 0 < f ^ 2 - d ^ 2 := by nlinarith
    positivity
  rcases le_or_gt 0 (√(d ^ 2 - f ^ 2 * Real.sin α ^ 2) + d * Real.cos α) with h | h
  · exact add_pos_of_nonneg_of_pos (mul_nonneg h hr.le) hM
  · have hcs := Real.sin_sq_add_cos_sq α
    have h1 : (d * √(d ^ 2 - f ^ 2 * Real.sin α ^ 2)) ^ 2 < (f ^ 2 * (-Real.cos α)) ^ 2 := by
      have e : (f ^ 2 * (-Real.cos α)) ^ 2 - (d * √(d ^ 2 - f ^ 2 * Real.sin α ^ 2)) ^ 2 =
          (f ^ 2 - d ^ 2) * (f ^ 2 * Real.cos α ^ 2 + d ^ 2) := by
        linear_combination (-d ^ 2) * hS + d ^ 2 * f ^ 2 * hcs
      have : 0 < (f ^ 2 - d ^ 2) * (f ^ 2 * Real.cos α ^ 2 + d ^ 2) := by
        have : 0 < f ^ 2 - d ^ 2 := by nlinarith
        positivity
      linarith
    have h2 : d * √(d ^ 2 - f ^ 2 * Real.sin α ^ 2) < f ^ 2 * (-Real.cos α) :=
      lt_of_pow_lt_pow_left₀ 2 (mul_nonneg (sq_nonneg f) (by linarith)) h1
    have e : (√(d ^ 2 - f ^ 2 * Real.sin α ^ 2) + d * Real.cos α) *
        (-(2 * f ^ 2 * Real.cos α)) + 2 * d * (f ^ 2 - d ^ 2) =
        2 * √(d ^ 2 - f ^ 2 * Real.sin α ^ 2) *
          (f ^ 2 * (-Real.cos α) - d * √(d ^ 2 - f ^ 2 * Real.sin α ^ 2)) := by
      linear_combination (2 * d) * hS - 2 * d * f ^ 2 * hcs
    have h3 : 0 < 2 * √(d ^ 2 - f ^ 2 * Real.sin α ^ 2) *
        (f ^ 2 * (-Real.cos α) - d * √(d ^ 2 - f ^ 2 * Real.sin α ^ 2)) :=
      mul_pos (by positivity) (sub_pos.2 h2)
    have h4 : (√(d ^ 2 - f ^ 2 * Real.sin α ^ 2) + d * Real.cos α) *
        (-(2 * f ^ 2 * Real.cos α)) ≤
        (√(d ^ 2 - f ^ 2 * Real.sin α ^ 2) + d * Real.cos α) * r :=
      mul_le_mul_of_nonpos_left hr' h.le
    linarith

/-- Up to the radius `-2 f² cos α`, a point lies in the closed strip between the two vertical
lines at the distance `d` from the imaginary axis if and only if its image under
`W ↦ W ^ 2 - f ^ 2`, of polar coordinates `(r, α)`, has `r` at least the radius of the first
crossing with the image of the lines. -/
theorem abs_re_le_iff_vertRadius_le (hd : 0 < d) (hdf : d < f) (hα : Real.cos α < 0)
    (hs : f ^ 2 * Real.sin α ^ 2 < d ^ 2) (hr : 0 < r) (hr' : r ≤ -(2 * f ^ 2 * Real.cos α))
    (hW : W ^ 2 = (r : ℂ) * Complex.exp (α * Complex.I) + (f : ℂ) ^ 2) :
    |W.re| ≤ d ↔ vertRadius f d α ≤ r := by
  have hD := vert_denom_pos f hd hα
  have hE := vert_cofactor_pos hd hdf hα hs hr hr'
  have hk : 0 < 4 * (f ^ 2 - d ^ 2) * (W.im ^ 2 + d ^ 2) := by
    have : 0 < f ^ 2 - d ^ 2 := by nlinarith
    positivity
  rw [vertRadius, div_le_iff₀ hD, ← abs_of_pos hd, ← sq_le_sq, abs_of_pos hd, ← sub_nonneg,
    ← mul_nonneg_iff_of_pos_left hk, ← vert_factor_point hs.le hW,
    mul_nonneg_iff_of_pos_right hE, sub_nonneg, mul_comm r]

/-- Up to the radius `-2 f² cos α`, a point lies in the open strip between the two vertical
lines at the distance `d` from the imaginary axis if and only if its image under
`W ↦ W ^ 2 - f ^ 2`, of polar coordinates `(r, α)`, has `r` greater than the radius of the
first crossing with the image of the lines. -/
theorem abs_re_lt_iff_vertRadius_lt (hd : 0 < d) (hdf : d < f) (hα : Real.cos α < 0)
    (hs : f ^ 2 * Real.sin α ^ 2 < d ^ 2) (hr : 0 < r) (hr' : r ≤ -(2 * f ^ 2 * Real.cos α))
    (hW : W ^ 2 = (r : ℂ) * Complex.exp (α * Complex.I) + (f : ℂ) ^ 2) :
    |W.re| < d ↔ vertRadius f d α < r := by
  have hD := vert_denom_pos f hd hα
  have hE := vert_cofactor_pos hd hdf hα hs hr hr'
  have hk : 0 < 4 * (f ^ 2 - d ^ 2) * (W.im ^ 2 + d ^ 2) := by
    have : 0 < f ^ 2 - d ^ 2 := by nlinarith
    positivity
  rw [vertRadius, div_lt_iff₀ hD, ← abs_of_pos hd, ← sq_lt_sq, abs_of_pos hd, ← sub_pos,
    ← mul_pos_iff_of_pos_left hk, ← vert_factor_point hs.le hW,
    mul_pos_iff_of_pos_right hE, sub_pos, mul_comm r]

/-- A point whose image under `W ↦ W ^ 2 - f ^ 2`, of polar coordinates `(r, α)`, comes
before the first crossing of the ray with the image of the vertical lines lies outside the
open strip between the lines. -/
theorem le_abs_re_of_le_vertRadius (hd : 0 < d) (hdf : d < f) (hα : Real.cos α < 0)
    (hs : f ^ 2 * Real.sin α ^ 2 < d ^ 2) (hr : 0 < r) (hr' : r ≤ vertRadius f d α)
    (hW : W ^ 2 = (r : ℂ) * Complex.exp (α * Complex.I) + (f : ℂ) ^ 2) : d ≤ |W.re| :=
  not_lt.1 fun h => not_lt.2 hr' ((abs_re_lt_iff_vertRadius_lt hd hdf hα hs hr
    (hr'.trans (vertRadius_le_neg_mul_cos hd hα hs.le)) hW).1 h)

/-- The radius of the first crossing with the image of the vertical lines at the distance `d`
from the imaginary axis decreases as `d` increases. -/
theorem vertRadius_lt_vertRadius {d' : ℝ} (hd : 0 < d) (hdd' : d < d') (hd'f : d' < f)
    (hα : Real.cos α < 0) (hs : f ^ 2 * Real.sin α ^ 2 ≤ d ^ 2) :
    vertRadius f d' α < vertRadius f d α := by
  have hd' : 0 < d' := hd.trans hdd'
  have hdf : d < f := hdd'.trans hd'f
  have hs' : f ^ 2 * Real.sin α ^ 2 < d' ^ 2 := by nlinarith
  set r := vertRadius f d α with hr_def
  have hr : 0 < r := vertRadius_pos hd hdf hα
  have hr' : r ≤ -(2 * f ^ 2 * Real.cos α) := vertRadius_le_neg_mul_cos hd hα hs
  have hD := vert_denom_pos f hd hα
  have hD' := vert_denom_pos f hd' hα
  have h0 : (√(d ^ 2 - f ^ 2 * Real.sin α ^ 2) - d * Real.cos α) * r -
      2 * d * (f ^ 2 - d ^ 2) = 0 := by
    rw [hr_def, vertRadius]
    field_simp
    ring
  have h1 := vert_factor hs r
  rw [h0, zero_mul] at h1
  have hfd : 0 < f ^ 2 - d ^ 2 := by nlinarith
  have hfd' : 0 < f ^ 2 - d' ^ 2 := by nlinarith
  have h2 : 4 * d ^ 2 * (d ^ 2 - f ^ 2 - r * Real.cos α) - r ^ 2 * Real.sin α ^ 2 = 0 := by
    rcases mul_eq_zero.1 h1.symm with h | h
    · linarith
    · exact h
  have h3 : 0 ≤ d ^ 2 - f ^ 2 - r * Real.cos α := by
    have : 0 ≤ 4 * d ^ 2 * (d ^ 2 - f ^ 2 - r * Real.cos α) := by
      rw [sub_eq_zero.1 h2]
      positivity
    exact nonneg_of_mul_nonneg_right this (by positivity)
  have hE := vert_cofactor_pos hd' hd'f hα hs' hr hr'
  have h4 : 0 < (f ^ 2 - d' ^ 2) *
      (4 * d' ^ 2 * (d' ^ 2 - f ^ 2 - r * Real.cos α) - r ^ 2 * Real.sin α ^ 2) := by
    refine mul_pos hfd' ?_
    have e : 4 * d' ^ 2 * (d' ^ 2 - f ^ 2 - r * Real.cos α) - r ^ 2 * Real.sin α ^ 2 =
        4 * (d' ^ 2 - d ^ 2) * (d ^ 2 - f ^ 2 - r * Real.cos α + d' ^ 2) := by
      linear_combination h2
    rw [e]
    have : 0 < d' ^ 2 - d ^ 2 := by nlinarith
    positivity
  rw [← vert_factor hs'.le r, mul_pos_iff_of_pos_right hE, sub_pos] at h4
  rw [vertRadius, div_lt_iff₀ hD', mul_comm r]
  exact h4

/-- The radius of the first crossing with the image of the vertical lines at the distance `d`
from the imaginary axis is a smooth function of `d` and of the angle, where the ray crosses
the image transversally. -/
theorem contDiffOn_vertRadius (f : ℝ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => vertRadius f p.1 p.2)
      {p | 0 < p.1 ∧ Real.cos p.2 < 0 ∧ f ^ 2 * Real.sin p.2 ^ 2 < p.1 ^ 2} := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => 2 * p.1 * (f ^ 2 - p.1 ^ 2) :=
    (contDiff_const.mul contDiff_fst).mul (contDiff_const.sub (contDiff_fst.pow 2))
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.1 ^ 2 - f ^ 2 * Real.sin p.2 ^ 2 :=
    (contDiff_fst.pow 2).sub (contDiff_const.mul ((Real.contDiff_sin.comp contDiff_snd).pow 2))
  have h3 : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.1 * Real.cos p.2 :=
    contDiff_fst.mul (Real.contDiff_cos.comp contDiff_snd)
  exact h1.contDiffOn.div
    ((h2.contDiffOn.sqrt fun p hp => (sub_pos.2 hp.2.2).ne').sub h3.contDiffOn)
    fun p hp => (vert_denom_pos f hp.1 hp.2.1).ne'

end Skein.TwoCentre
