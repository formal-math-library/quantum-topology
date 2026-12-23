/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.RelKauffman.Gated
import Canon.Lemmas.Analysis.PlanePartials

/-!
# The outer strips exist

For increasing angles with pairwise disjoint arcs there are planar strips outside the cylinder
which join the framed points `2l` and `2l + 1` and are radial collars near the cylinder.

## The construction

Write `a = θ (2l)`, `b = θ (2l + 1)` and `s = (b - a) / 2 - w t`, which is positive for
`|t| ≤ 1`.  In the polar coordinates `(r, φ)` of the plane `z = 1/2` the `l`-th strip is a
straight band carried by a frame that makes a half turn about the point `(5/4, (a + b) / 2)`:

`r = 5/4 + (x - 1/2) cos β + s sin β`,  `φ = (a + b) / 2 + (x - 1/2) sin β - s cos β`,

where the angle `β = β x` of the frame is smooth and nondecreasing, `0` for `x ≤ 1/2 - δ` and
`π` for `x ≥ 1/2 + δ`.  Before the turn this is the collar `r = 3/4 + x`, `φ = a + w t`, after
the turn the collar `r = 7/4 - x`, `φ = b - w t`.

* The map `(x, t) ↦ (r, φ)` is injective: if two points have the same image and `x ≤ x'`, then
  `(x' - 1/2, s')` is `(x - 1/2, s)` turned by the angle `Δ = β x' - β x` of `[0, π]`, and
  `(1 - cos Δ) (s + s') = sin Δ (x - x') ≤ 0` forces `Δ = 0`.
* It is an immersion: its Jacobian is `w (1 + s β')`, and that of the strip is `r` times this.
* During the turn `|x - 1/2| ≤ δ`, so the band leaves the sector `a - w ≤ φ ≤ b + w` by at most
  `δ`, and `r ≥ 5/4 - δ`.  For `δ` small the enlarged sectors of the strips are pairwise
  disjoint and lie in an interval shorter than `2π`, on which polar coordinates are injective.

## Main definitions

* `Skein.RelKauffmanCylinder.turnProfile`: the angle `β` of the frame.
* `Skein.RelKauffmanCylinder.outerStrip`: the strip from the angle `a` to the angle `b`.

## Main results

* `Skein.RelKauffmanCylinder.exists_isOuterStrips`: the outer strips exist.
-/

open scoped Manifold ContDiff

open Set

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

open KauffmanSphere (E3)

/-! ### The angle of the turning frame -/

/-- The angle of the turning frame: a smooth nondecreasing function of `x` which is `0` for
`x ≤ 1/2 - δ` and `π` for `x ≥ 1/2 + δ`. -/
def turnProfile (δ x : ℝ) : ℝ := Real.pi * Real.smoothTransition ((x - (1 / 2 - δ)) / (2 * δ))

/-- The angle of the turning frame is smooth. -/
theorem contDiff_turnProfile (δ : ℝ) : ContDiff ℝ ∞ (turnProfile δ) := by
  unfold turnProfile
  have h : ContDiff ℝ ∞ fun x : ℝ => (x - (1 / 2 - δ)) / (2 * δ) := by fun_prop
  exact contDiff_const.mul (Real.smoothTransition.contDiff.comp h)

/-- The angle of the turning frame is nondecreasing. -/
theorem monotone_turnProfile {δ : ℝ} (hδ : 0 < δ) : Monotone (turnProfile δ) := by
  intro x y hxy
  unfold turnProfile
  have h : (x - (1 / 2 - δ)) / (2 * δ) ≤ (y - (1 / 2 - δ)) / (2 * δ) := by
    gcongr
  exact mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone h) Real.pi_pos.le

/-- The angle of the turning frame is nonnegative. -/
theorem turnProfile_nonneg (δ x : ℝ) : 0 ≤ turnProfile δ x :=
  mul_nonneg Real.pi_pos.le (Real.smoothTransition.nonneg _)

/-- The angle of the turning frame is at most `π`. -/
theorem turnProfile_le_pi (δ x : ℝ) : turnProfile δ x ≤ Real.pi := by
  unfold turnProfile
  exact mul_le_of_le_one_right Real.pi_pos.le (Real.smoothTransition.le_one _)

/-- Before the turn the angle of the frame is `0`. -/
theorem turnProfile_of_le {δ x : ℝ} (hδ : 0 < δ) (hx : x ≤ 1 / 2 - δ) : turnProfile δ x = 0 := by
  unfold turnProfile
  rw [Real.smoothTransition.zero_of_nonpos, mul_zero]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)

/-- After the turn the angle of the frame is `π`. -/
theorem turnProfile_of_ge {δ x : ℝ} (hδ : 0 < δ) (hx : 1 / 2 + δ ≤ x) :
    turnProfile δ x = Real.pi := by
  unfold turnProfile
  rw [Real.smoothTransition.one_of_one_le, mul_one]
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- The sine of the angle of the turning frame is nonnegative. -/
theorem sin_turnProfile_nonneg (δ x : ℝ) : 0 ≤ Real.sin (turnProfile δ x) :=
  Real.sin_nonneg_of_nonneg_of_le_pi (turnProfile_nonneg δ x) (turnProfile_le_pi δ x)

/-- The frame turns only while `|x - 1/2| ≤ δ`: elsewhere the sine of its angle vanishes. -/
theorem abs_mul_sin_turnProfile_le {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    |x - 1 / 2| * Real.sin (turnProfile δ x) ≤ δ := by
  rcases le_or_gt x (1 / 2 - δ) with h | h
  · rw [turnProfile_of_le hδ h, Real.sin_zero, mul_zero]
    exact hδ.le
  rcases le_or_gt (1 / 2 + δ) x with h' | h'
  · rw [turnProfile_of_ge hδ h', Real.sin_pi, mul_zero]
    exact hδ.le
  have h1 : |x - 1 / 2| ≤ δ := abs_le.2 ⟨by linarith, by linarith⟩
  calc |x - 1 / 2| * Real.sin (turnProfile δ x) ≤ |x - 1 / 2| * 1 :=
        mul_le_mul_of_nonneg_left (Real.sin_le_one _) (abs_nonneg _)
    _ ≤ δ := by rw [mul_one]; exact h1

/-- The angular speed of the turning frame is nonnegative. -/
theorem deriv_turnProfile_nonneg {δ : ℝ} (hδ : 0 < δ) (x : ℝ) : 0 ≤ deriv (turnProfile δ) x :=
  (monotone_turnProfile hδ).deriv_nonneg

/-! ### Two injectivity lemmas in the plane -/

/-- Polar coordinates are injective on positive radii and angles which differ by less than a
full turn. -/
theorem polar_inj {r r' φ φ' : ℝ} (hr : 0 < r) (hr' : 0 < r') (hφ : |φ - φ'| < 2 * Real.pi)
    (h0 : r * Real.cos φ = r' * Real.cos φ') (h1 : r * Real.sin φ = r' * Real.sin φ') :
    r = r' ∧ φ = φ' := by
  have hrr : r = r' := by
    have h2 : r ^ 2 = r' ^ 2 := by
      have e1 := Real.cos_sq_add_sin_sq φ
      have e2 := Real.cos_sq_add_sin_sq φ'
      calc r ^ 2 = (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2 := by
            linear_combination (-(r ^ 2)) * e1
        _ = (r' * Real.cos φ') ^ 2 + (r' * Real.sin φ') ^ 2 := by rw [h0, h1]
        _ = r' ^ 2 := by linear_combination (r' ^ 2) * e2
    exact (sq_eq_sq₀ hr.le hr'.le).1 h2
  refine ⟨hrr, ?_⟩
  subst hrr
  have hc : Real.cos φ = Real.cos φ' := mul_left_cancel₀ hr.ne' h0
  have hs : Real.sin φ = Real.sin φ' := mul_left_cancel₀ hr.ne' h1
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs)
  have hk0 : k = 0 := by
    by_contra hne
    have h3 : (1 : ℝ) ≤ |(k : ℝ)| := by
      have : (1 : ℤ) ≤ |k| := Int.one_le_abs hne
      exact_mod_cast this
    rw [hk, abs_mul, abs_of_pos Real.two_pi_pos] at hφ
    nlinarith [Real.two_pi_pos]
  rw [hk0, Int.cast_zero, mul_zero] at hk
  linarith

/-- A straight band carried by a frame that turns monotonically by at most a half turn is
embedded: the point of abscissa `x - 1/2` at the depth `s > 0` below the centre, turned by the
angle `β x`, determines `x` and `s`.  If `x ≤ x'` have the same image, then `(x' - 1/2, s')` is
`(x - 1/2, s)` turned by the angle `Δ = β x' - β x`, and
`(1 - cos Δ) (s + s') = sin Δ (x - x') ≤ 0`, so that `Δ = 0`. -/
theorem turningFrame_inj {β : ℝ → ℝ} (hβ : Monotone β) (h0 : ∀ x, 0 ≤ β x)
    (hπ : ∀ x, β x ≤ Real.pi) {x x' s s' : ℝ} (hs : 0 < s) (hs' : 0 < s')
    (h1 : (x - 1 / 2) * Real.cos (β x) + s * Real.sin (β x) =
      (x' - 1 / 2) * Real.cos (β x') + s' * Real.sin (β x'))
    (h2 : (x - 1 / 2) * Real.sin (β x) - s * Real.cos (β x) =
      (x' - 1 / 2) * Real.sin (β x') - s' * Real.cos (β x')) :
    x = x' ∧ s = s' := by
  wlog hxx : x ≤ x' generalizing x x' s s'
  · obtain ⟨e1, e2⟩ := this hs' hs h1.symm h2.symm (le_of_not_ge hxx)
    exact ⟨e1.symm, e2.symm⟩
  have hd : 0 ≤ Real.sin (β x' - β x) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.2 (hβ hxx)) (by linarith [h0 x, hπ x'])
  have hcs := Real.cos_sq_add_sin_sq (β x')
  have hcd := Real.cos_sq_add_sin_sq (β x' - β x)
  have e1 : x' - 1 / 2 = (x - 1 / 2) * Real.cos (β x' - β x) - s * Real.sin (β x' - β x) := by
    rw [Real.cos_sub, Real.sin_sub]
    linear_combination (-Real.cos (β x')) * h1 - Real.sin (β x') * h2 - (x' - 1 / 2) * hcs
  have e2 : s' = s * Real.cos (β x' - β x) + (x - 1 / 2) * Real.sin (β x' - β x) := by
    rw [Real.cos_sub, Real.sin_sub]
    linear_combination (-Real.sin (β x')) * h1 + Real.cos (β x') * h2 - s' * hcs
  have key : (1 - Real.cos (β x' - β x)) * (s + s') = Real.sin (β x' - β x) * (x - x') := by
    linear_combination (1 - Real.cos (β x' - β x)) * e2 + Real.sin (β x' - β x) * e1 - s * hcd
  have hc : Real.cos (β x' - β x) = 1 := by
    refine le_antisymm (Real.cos_le_one _) ?_
    by_contra hlt
    have h3 : 0 < (1 - Real.cos (β x' - β x)) * (s + s') :=
      mul_pos (by linarith [not_le.1 hlt]) (by linarith)
    have h4 : Real.sin (β x' - β x) * (x - x') ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hd (by linarith)
    linarith
  have hd0 : Real.sin (β x' - β x) = 0 := by
    have h3 : Real.sin (β x' - β x) ^ 2 = 0 := by rw [hc] at hcd; linarith
    exact pow_eq_zero_iff (by norm_num) |>.1 h3
  rw [hc, hd0] at e1 e2
  constructor <;> linarith

/-! ### The strip from the angle `a` to the angle `b` -/

/-- The radius, in the plane `z = 1/2`, of the point of parameters `z = (x, t)` of the strip
from the angle `a` to the angle `b`: the first coordinate of the point of abscissa `x - 1/2` at
the depth `(b - a) / 2 - w t` in the frame turned by `turnProfile δ x` about the point
`(5/4, (a + b) / 2)`. -/
def stripRadius (a b w δ : ℝ) (z : ℝ × ℝ) : ℝ :=
  5 / 4 + (z.1 - 1 / 2) * Real.cos (turnProfile δ z.1) +
    ((b - a) / 2 - w * z.2) * Real.sin (turnProfile δ z.1)

/-- The angle, in the plane `z = 1/2`, of the point of parameters `z = (x, t)` of the strip
from the angle `a` to the angle `b`: the second coordinate of the point of abscissa `x - 1/2` at
the depth `(b - a) / 2 - w t` in the frame turned by `turnProfile δ x` about the point
`(5/4, (a + b) / 2)`. -/
def stripAngle (a b w δ : ℝ) (z : ℝ × ℝ) : ℝ :=
  (a + b) / 2 + (z.1 - 1 / 2) * Real.sin (turnProfile δ z.1) -
    ((b - a) / 2 - w * z.2) * Real.cos (turnProfile δ z.1)

/-- The strip from the angle `a` to the angle `b`, of angular half-width `w` at its ends: the
point of the plane `z = 1/2` with the polar coordinates `stripRadius` and `stripAngle`. -/
def outerStrip (a b w δ : ℝ) (z : ℝ × ℝ) : E3 :=
  !₂[stripRadius a b w δ z * Real.cos (stripAngle a b w δ z),
    stripRadius a b w δ z * Real.sin (stripAngle a b w δ z), 1 / 2]

/-- The radius of the strip is a smooth function. -/
theorem contDiff_stripRadius (a b w δ : ℝ) : ContDiff ℝ ∞ (stripRadius a b w δ) := by
  have h : ContDiff ℝ ∞ fun z : ℝ × ℝ => turnProfile δ z.1 :=
    (contDiff_turnProfile δ).comp contDiff_fst
  unfold stripRadius
  fun_prop

/-- The angle of the strip is a smooth function. -/
theorem contDiff_stripAngle (a b w δ : ℝ) : ContDiff ℝ ∞ (stripAngle a b w δ) := by
  have h : ContDiff ℝ ∞ fun z : ℝ × ℝ => turnProfile δ z.1 :=
    (contDiff_turnProfile δ).comp contDiff_fst
  unfold stripAngle
  fun_prop

/-- The strip is a smooth map. -/
theorem contDiff_outerStrip (a b w δ : ℝ) : ContDiff ℝ ∞ (outerStrip a b w δ) := by
  have hR := contDiff_stripRadius a b w δ
  have hΦ := contDiff_stripAngle a b w δ
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · simpa [outerStrip] using hR.mul (Real.contDiff_cos.comp hΦ)
  · simpa [outerStrip] using hR.mul (Real.contDiff_sin.comp hΦ)
  · simpa [outerStrip] using (contDiff_const : ContDiff ℝ ∞ fun _ : ℝ × ℝ => (1 / 2 : ℝ))

/-- The strip lies in the plane at mid-height. -/
theorem outerStrip_apply_two (a b w δ : ℝ) (z : ℝ × ℝ) : outerStrip a b w δ z 2 = 1 / 2 := by
  simp [outerStrip]

/-- Before the turn the strip is the radial collar of the angle `a`. -/
theorem outerStrip_of_le {a b w δ x : ℝ} (hδ : 0 < δ) (hx : x ≤ 1 / 2 - δ) (t : ℝ) :
    outerStrip a b w δ (x, t) = collar a w (3 / 4 + x) t := by
  have h1 : stripRadius a b w δ (x, t) = 3 / 4 + x := by
    simp only [stripRadius, turnProfile_of_le hδ hx, Real.cos_zero, Real.sin_zero]
    ring
  have h2 : stripAngle a b w δ (x, t) = a + w * t := by
    simp only [stripAngle, turnProfile_of_le hδ hx, Real.cos_zero, Real.sin_zero]
    ring
  rw [outerStrip, h1, h2, collar]

/-- After the turn the strip is the radial collar of the angle `b`, run through backwards. -/
theorem outerStrip_of_ge {a b w δ x : ℝ} (hδ : 0 < δ) (hx : 1 / 2 + δ ≤ x) (t : ℝ) :
    outerStrip a b w δ (x, t) = collar b w (7 / 4 - x) (-t) := by
  have h1 : stripRadius a b w δ (x, t) = 7 / 4 - x := by
    simp only [stripRadius, turnProfile_of_ge hδ hx, Real.cos_pi, Real.sin_pi]
    ring
  have h2 : stripAngle a b w δ (x, t) = b + w * -t := by
    simp only [stripAngle, turnProfile_of_ge hδ hx, Real.cos_pi, Real.sin_pi]
    ring
  rw [outerStrip, h1, h2, collar]

/-- On the rectangle of parameters the radius of the strip is at least `3/4`. -/
theorem stripRadius_ge {a b w δ x t : ℝ} (hw : 0 < w) (hab : a + 2 * w < b) (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) (ht : |t| ≤ 1) : 3 / 4 ≤ stripRadius a b w δ (x, t) := by
  have hs : 0 ≤ (b - a) / 2 - w * t := by nlinarith [(abs_le.1 ht).2]
  have h1 : -(1 / 2) ≤ (x - 1 / 2) * Real.cos (turnProfile δ x) := by
    have h2 : |(x - 1 / 2) * Real.cos (turnProfile δ x)| ≤ 1 / 2 * 1 := by
      rw [abs_mul]
      exact mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩) (Real.abs_cos_le_one _)
        (abs_nonneg _) (by norm_num)
    linarith [(abs_le.1 h2).1]
  have h3 := mul_nonneg hs (sin_turnProfile_nonneg δ x)
  simp only [stripRadius]
  linarith

/-- Between the two collars the strip is outside the unit disc. -/
theorem one_lt_stripRadius {a b w δ x t : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 8) (hw : 0 < w)
    (hab : a + 2 * w < b) (hx0 : 1 / 4 < x) (hx1 : x < 3 / 4) (ht : |t| ≤ 1) :
    1 < stripRadius a b w δ (x, t) := by
  rcases le_or_gt x (1 / 2 - δ) with h | h
  · simp only [stripRadius, turnProfile_of_le hδ h, Real.cos_zero, Real.sin_zero]
    linarith
  rcases le_or_gt (1 / 2 + δ) x with h' | h'
  · simp only [stripRadius, turnProfile_of_ge hδ h', Real.cos_pi, Real.sin_pi]
    linarith
  have hs : 0 ≤ (b - a) / 2 - w * t := by nlinarith [(abs_le.1 ht).2]
  have h1 : -(1 / 8) ≤ (x - 1 / 2) * Real.cos (turnProfile δ x) := by
    have h2 : |(x - 1 / 2) * Real.cos (turnProfile δ x)| ≤ 1 / 8 * 1 := by
      rw [abs_mul]
      exact mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩) (Real.abs_cos_le_one _)
        (abs_nonneg _) (by norm_num)
    linarith [(abs_le.1 h2).1]
  have h3 := mul_nonneg hs (sin_turnProfile_nonneg δ x)
  simp only [stripRadius]
  linarith

/-- The strip leaves the sector between the angles `a - w` and `b + w` by at most `δ`. -/
theorem stripAngle_mem {a b w δ x t : ℝ} (hδ : 0 < δ) (hw : 0 < w) (hab : a + 2 * w < b)
    (ht : |t| ≤ 1) :
    a - w - δ ≤ stripAngle a b w δ (x, t) ∧ stripAngle a b w δ (x, t) ≤ b + w + δ := by
  have hs : 0 ≤ (b - a) / 2 - w * t := by nlinarith [(abs_le.1 ht).2]
  have hs' : (b - a) / 2 - w * t ≤ (b - a) / 2 + w := by nlinarith [(abs_le.1 ht).1]
  have h1 : |(x - 1 / 2) * Real.sin (turnProfile δ x)| ≤ δ := by
    rw [abs_mul, abs_of_nonneg (sin_turnProfile_nonneg δ x)]
    exact abs_mul_sin_turnProfile_le hδ x
  have h2 : |((b - a) / 2 - w * t) * Real.cos (turnProfile δ x)| ≤ ((b - a) / 2 + w) * 1 := by
    rw [abs_mul, abs_of_nonneg hs]
    exact mul_le_mul hs' (Real.abs_cos_le_one _) (abs_nonneg _) (by linarith)
  have h1' := abs_le.1 h1
  have h2' := abs_le.1 h2
  simp only [stripAngle]
  constructor <;> linarith [h1'.1, h1'.2, h2'.1, h2'.2]

/-- The polar coordinates of a point of the strip determine its parameters. -/
theorem stripRadius_stripAngle_inj {a b w δ x x' t t' : ℝ} (hδ : 0 < δ) (hw : 0 < w)
    (hab : a + 2 * w < b) (ht : |t| ≤ 1) (ht' : |t'| ≤ 1)
    (hR : stripRadius a b w δ (x, t) = stripRadius a b w δ (x', t'))
    (hΦ : stripAngle a b w δ (x, t) = stripAngle a b w δ (x', t')) : x = x' ∧ t = t' := by
  have hs : 0 < (b - a) / 2 - w * t := by nlinarith [(abs_le.1 ht).2]
  have hs' : 0 < (b - a) / 2 - w * t' := by nlinarith [(abs_le.1 ht').2]
  simp only [stripRadius] at hR
  simp only [stripAngle] at hΦ
  obtain ⟨e1, e2⟩ := turningFrame_inj (monotone_turnProfile hδ) (turnProfile_nonneg δ)
    (turnProfile_le_pi δ) (x := x) (x' := x') hs hs' (by linarith) (by linarith)
  refine ⟨e1, ?_⟩
  have h3 : w * t = w * t' := by linarith
  exact mul_left_cancel₀ hw.ne' h3

/-! ### The strip is immersed -/

/-- The derivative of the radius of the strip along the strip. -/
theorem hasDerivAt_stripRadius_fst (a b w δ x t : ℝ) :
    HasDerivAt (fun y => stripRadius a b w δ (y, t))
      ((1 + ((b - a) / 2 - w * t) * deriv (turnProfile δ) x) * Real.cos (turnProfile δ x) -
        (x - 1 / 2) * deriv (turnProfile δ) x * Real.sin (turnProfile δ x)) x := by
  have hβ : HasDerivAt (turnProfile δ) (deriv (turnProfile δ) x) x :=
    ((contDiff_turnProfile δ).differentiable (by simp) x).hasDerivAt
  have hp : HasDerivAt (fun y : ℝ => y - 1 / 2) 1 x := (hasDerivAt_id x).sub_const _
  have h := ((hp.mul hβ.cos).const_add (5 / 4)).add
    (hβ.sin.const_mul ((b - a) / 2 - w * t))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
  · ring
  · simp only [stripRadius, Pi.add_apply, Pi.mul_apply]

/-- The derivative of the angle of the strip along the strip. -/
theorem hasDerivAt_stripAngle_fst (a b w δ x t : ℝ) :
    HasDerivAt (fun y => stripAngle a b w δ (y, t))
      ((1 + ((b - a) / 2 - w * t) * deriv (turnProfile δ) x) * Real.sin (turnProfile δ x) +
        (x - 1 / 2) * deriv (turnProfile δ) x * Real.cos (turnProfile δ x)) x := by
  have hβ : HasDerivAt (turnProfile δ) (deriv (turnProfile δ) x) x :=
    ((contDiff_turnProfile δ).differentiable (by simp) x).hasDerivAt
  have hp : HasDerivAt (fun y : ℝ => y - 1 / 2) 1 x := (hasDerivAt_id x).sub_const _
  have h := ((hp.mul hβ.sin).const_add ((a + b) / 2)).sub
    (hβ.cos.const_mul ((b - a) / 2 - w * t))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
  · ring
  · simp only [stripAngle, Pi.mul_apply, Pi.sub_apply]

/-- The derivative of the radius of the strip across the strip. -/
theorem hasDerivAt_stripRadius_snd (a b w δ x t : ℝ) :
    HasDerivAt (fun y => stripRadius a b w δ (x, y)) (-(w * Real.sin (turnProfile δ x))) t := by
  have h := ((((hasDerivAt_id' t).const_mul w).const_sub ((b - a) / 2)).mul_const
    (Real.sin (turnProfile δ x))).const_add (5 / 4 + (x - 1 / 2) * Real.cos (turnProfile δ x))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
  · ring
  · simp only [stripRadius]

/-- The derivative of the angle of the strip across the strip. -/
theorem hasDerivAt_stripAngle_snd (a b w δ x t : ℝ) :
    HasDerivAt (fun y => stripAngle a b w δ (x, y)) (w * Real.cos (turnProfile δ x)) t := by
  have h := ((((hasDerivAt_id' t).const_mul w).const_sub ((b - a) / 2)).mul_const
    (Real.cos (turnProfile δ x))).const_sub
      ((a + b) / 2 + (x - 1 / 2) * Real.sin (turnProfile δ x))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
  · ring
  · simp only [stripAngle]

/-- The strip is immersed at the points of positive radius with `|t| ≤ 1`: the Jacobian of its
first two coordinates is `r w (1 + s β')`, where `r` is the radius, `s = (b - a) / 2 - w t > 0`
and `β' ≥ 0` is the angular speed of the frame. -/
theorem injective_fderiv_outerStrip {a b w δ x t : ℝ} (hδ : 0 < δ) (hw : 0 < w)
    (hab : a + 2 * w < b) (hR : 0 < stripRadius a b w δ (x, t)) (ht : |t| ≤ 1) :
    Function.Injective (fderiv ℝ (outerStrip a b w δ) (x, t)) := by
  have hσ : DifferentiableAt ℝ (outerStrip a b w δ) (x, t) :=
    (contDiff_outerStrip a b w δ).differentiable (by simp) _
  let L : E3 →L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).prod (EuclideanSpace.proj (1 : Fin 3))
  refine injective_fderiv_of_comp (P := L) L.differentiableAt hσ ?_
  have hL : (L ∘ outerStrip a b w δ) = fun z =>
      (stripRadius a b w δ z * Real.cos (stripAngle a b w δ z),
        stripRadius a b w δ z * Real.sin (stripAngle a b w δ z)) := by
    funext z
    simp [L, outerStrip]
  have hF : DifferentiableAt ℝ (L ∘ outerStrip a b w δ) (x, t) :=
    L.differentiableAt.comp _ hσ
  rw [hL] at hF ⊢
  have hRx := hasDerivAt_stripRadius_fst a b w δ x t
  have hΦx := hasDerivAt_stripAngle_fst a b w δ x t
  have hRt := hasDerivAt_stripRadius_snd a b w δ x t
  have hΦt := hasDerivAt_stripAngle_snd a b w δ x t
  refine injective_fderiv_of_partials hF ((hRx.mul hΦx.cos).prodMk (hRx.mul hΦx.sin))
    ((hRt.mul hΦt.cos).prodMk (hRt.mul hΦt.sin)) ?_
  have hs : 0 < (b - a) / 2 - w * t := by nlinarith [(abs_le.1 ht).2]
  have hβ' := deriv_turnProfile_nonneg hδ x
  have hc := Real.cos_sq_add_sin_sq (stripAngle a b w δ (x, t))
  have hb := Real.cos_sq_add_sin_sq (turnProfile δ x)
  have hpos : 0 < stripRadius a b w δ (x, t) * w *
      (1 + ((b - a) / 2 - w * t) * deriv (turnProfile δ) x) :=
    mul_pos (mul_pos hR hw) (by nlinarith [mul_nonneg hs.le hβ'])
  refine ne_of_gt (lt_of_lt_of_eq hpos ?_)
  simp only
  linear_combination (-(stripRadius a b w δ (x, t) * w *
      (1 + ((b - a) / 2 - w * t) * deriv (turnProfile δ) x))) * hb -
    stripRadius a b w δ (x, t) * w *
      (1 + ((b - a) / 2 - w * t) * deriv (turnProfile δ) x) *
      (Real.cos (turnProfile δ x) ^ 2 + Real.sin (turnProfile δ x) ^ 2) * hc

/-! ### The room between the arcs -/

/-- Finitely many positive numbers have a common positive strict lower bound. -/
theorem exists_pos_forall_lt_of_finite {ι : Type*} [Finite ι] (d : ι → ℝ) (hd : ∀ k, 0 < d k) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ k, ε < d k := by
  cases isEmpty_or_nonempty ι
  · exact ⟨1, one_pos, fun k => isEmptyElim k⟩
  · obtain ⟨k₀, hk₀⟩ := Finite.exists_min d
    exact ⟨d k₀ / 2, half_pos (hd k₀), fun k => lt_of_lt_of_le (half_lt_self (hd k₀)) (hk₀ k)⟩

/-- The arcs of standard angles stay pairwise disjoint, and disjoint around the circle, when
their half-width is increased by some `δ > 0`, which may be taken at most `1/8`. -/
theorem IsStdAngles.exists_room {n : ℕ} {θ : Fin (2 * n) → ℝ} {w : ℝ} (hθ : IsStdAngles θ w) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 8 ∧ (∀ i j, i < j → θ i + 2 * w + 2 * δ < θ j) ∧
      ∀ i j, θ j + 2 * w + 2 * δ < θ i + 2 * Real.pi := by
  obtain ⟨ε₁, hε₁, h₁⟩ := exists_pos_forall_lt_of_finite
    (fun p : {p : Fin (2 * n) × Fin (2 * n) // p.1 < p.2} => θ p.1.2 - (θ p.1.1 + 2 * w))
    (fun p => sub_pos.2 (hθ.gap _ _ p.2))
  obtain ⟨ε₂, hε₂, h₂⟩ := exists_pos_forall_lt_of_finite
    (fun p : Fin (2 * n) × Fin (2 * n) => θ p.1 + 2 * Real.pi - (θ p.2 + 2 * w))
    (fun p => sub_pos.2 (hθ.wrap _ _))
  have h3 : min (min ε₁ ε₂ / 2) (1 / 8) ≤ min ε₁ ε₂ / 2 := min_le_left _ _
  have h4 : min ε₁ ε₂ ≤ ε₁ := min_le_left _ _
  have h5 : min ε₁ ε₂ ≤ ε₂ := min_le_right _ _
  refine ⟨min (min ε₁ ε₂ / 2) (1 / 8), lt_min (half_pos (lt_min hε₁ hε₂)) (by norm_num),
    min_le_right _ _, fun i j hij => ?_, fun i j => ?_⟩
  · have h := h₁ ⟨(i, j), hij⟩
    simp only at h
    linarith
  · have h := h₂ (i, j)
    simp only at h
    linarith

/-! ### The outer strips -/

/-- **The outer strips exist.**

Route: with `δ > 0` so small that the arcs stay disjoint when their half-width is increased by
`δ` (`IsStdAngles.exists_room`), the `l`-th strip is `outerStrip (θ (2l)) (θ (2l + 1)) w δ`: in
polar coordinates of the plane `z = 1/2`, a straight band carried by a frame which makes a half
turn about the point `(5/4, (θ (2l) + θ (2l + 1)) / 2)` while `|x - 1/2| ≤ δ`.  Outside the turn
it is exactly the radial collar of its two framed points (`outerStrip_of_le`,
`outerStrip_of_ge`); it is immersed (`injective_fderiv_outerStrip`); its radius is positive, and
greater than `1` between the collars (`stripRadius_ge`, `one_lt_stripRadius`); its angle stays
within `δ` of the sector of its two arcs (`stripAngle_mem`), so that the angles of different
strips are different and all of them lie in an interval shorter than `2π`, where polar
coordinates are injective (`polar_inj`); and the polar coordinates of a point of a strip
determine its parameters (`stripRadius_stripAngle_inj`). -/
theorem exists_isOuterStrips {n : ℕ} {θ : Fin (2 * n) → ℝ} {w : ℝ} (hθ : IsStdAngles θ w) :
    ∃ σ : Fin n → ℝ × ℝ → E3, IsOuterStrips θ w σ := by
  obtain ⟨δ, hδ, hδ', hgap, hwrap⟩ := hθ.exists_room
  have hw := hθ.pos
  have hAB : ∀ l : Fin n, θ (gateA l) + 2 * w < θ (gateB l) := fun l =>
    hθ.gap _ _ (by rw [Fin.lt_def]; simp [gateA, gateB])
  refine ⟨fun l => outerStrip (θ (gateA l)) (θ (gateB l)) w δ, ?_⟩
  refine ⟨fun l => contDiff_outerStrip _ _ _ _, ?_, ?_, fun l x t => outerStrip_apply_two _ _ _ _ _,
    fun l x t hx => outerStrip_of_le hδ (by linarith) t,
    fun l x t hx => outerStrip_of_ge hδ (by linarith) t, ?_⟩
  · intro l x t hx0 hx1 ht
    exact injective_fderiv_outerStrip hδ hw (hAB l)
      (lt_of_lt_of_le (by norm_num) (stripRadius_ge hw (hAB l) hx0 hx1 ht)) ht
  · intro l l' x x' t t' hx0 hx1 hx0' hx1' ht ht' h
    have hR : 0 < stripRadius (θ (gateA l)) (θ (gateB l)) w δ (x, t) :=
      lt_of_lt_of_le (by norm_num) (stripRadius_ge hw (hAB l) hx0 hx1 ht)
    have hR' : 0 < stripRadius (θ (gateA l')) (θ (gateB l')) w δ (x', t') :=
      lt_of_lt_of_le (by norm_num) (stripRadius_ge hw (hAB l') hx0' hx1' ht')
    have hΦ := stripAngle_mem (x := x) hδ hw (hAB l) ht
    have hΦ' := stripAngle_mem (x := x') hδ hw (hAB l') ht'
    have e0 := congrArg (fun p : E3 => p 0) h
    have e1 := congrArg (fun p : E3 => p 1) h
    simp only [outerStrip, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at e0 e1
    have hlt : |stripAngle (θ (gateA l)) (θ (gateB l)) w δ (x, t) -
        stripAngle (θ (gateA l')) (θ (gateB l')) w δ (x', t')| < 2 * Real.pi :=
      abs_lt.2 ⟨by linarith [hwrap (gateA l) (gateB l')], by linarith [hwrap (gateA l') (gateB l)]⟩
    obtain ⟨eR, eΦ⟩ := polar_inj hR hR' hlt e0 e1
    have hll : l = l' := by
      rcases lt_trichotomy l l' with h1 | h1 | h1
      · exfalso
        have h2 : gateB l < gateA l' := by
          have h1' : (l : ℕ) < l' := h1
          rw [Fin.lt_def]
          simp only [gateA, gateB]
          omega
        have h3 := hgap _ _ h2
        linarith [hΦ.2, hΦ'.1]
      · exact h1
      · exfalso
        have h2 : gateB l' < gateA l := by
          have h1' : (l' : ℕ) < l := h1
          rw [Fin.lt_def]
          simp only [gateA, gateB]
          omega
        have h3 := hgap _ _ h2
        linarith [hΦ.1, hΦ'.2]
    subst hll
    obtain ⟨ex, et⟩ := stripRadius_stripAngle_inj hδ hw (hAB l) ht ht' eR eΦ
    exact ⟨rfl, ex, et⟩
  · intro l x t hx0 hx1 ht
    have h := one_lt_stripRadius hδ hδ' hw (hAB l) hx0 hx1 ht
    have hc := Real.cos_sq_add_sin_sq (stripAngle (θ (gateA l)) (θ (gateB l)) w δ (x, t))
    have h2 : 1 < stripRadius (θ (gateA l)) (θ (gateB l)) w δ (x, t) ^ 2 := by nlinarith
    have h3 : (stripRadius (θ (gateA l)) (θ (gateB l)) w δ (x, t) *
          Real.cos (stripAngle (θ (gateA l)) (θ (gateB l)) w δ (x, t))) ^ 2 +
        (stripRadius (θ (gateA l)) (θ (gateB l)) w δ (x, t) *
          Real.sin (stripAngle (θ (gateA l)) (θ (gateB l)) w δ (x, t))) ^ 2 =
        stripRadius (θ (gateA l)) (θ (gateB l)) w δ (x, t) ^ 2 := by
      linear_combination stripRadius (θ (gateA l)) (θ (gateB l)) w δ (x, t) ^ 2 * hc
    simp only [outerStrip, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [h3]
    exact h2

end RelKauffmanCylinder

end Skein
