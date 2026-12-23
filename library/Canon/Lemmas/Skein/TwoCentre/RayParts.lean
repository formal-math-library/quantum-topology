/-
The squared coordinates of a point along a ray of two-centre coordinates.
-/
import Canon.Lemmas.Skein.TwoCentre.Radii
import Canon.Lemmas.Skein.SmoothAbsSlope

/-!
# The squared coordinates along a ray of two-centre coordinates

Let `f > 0`.  The points `W` of the plane with `W ^ 2 - f ^ 2 = R * exp (α * I)` are described by
the two-centre coordinates `(R, α)`: `R` is the product of the distances of `W` from the two
centres `f` and `-f`.  Along the ray of a fixed angle `α`, the squares of the norm, of the real
part and of the imaginary part of `W` are explicit functions of `R` and of `c = cos α`:

* `Skein.TwoCentre.sqNorm f c R = √(R ^ 2 + 2 * R * f ^ 2 * c + f ^ 4)`,
* `Skein.TwoCentre.sqRe f c R = (sqNorm f c R + R * c + f ^ 2) / 2`,
* `Skein.TwoCentre.sqIm f c R = (sqNorm f c R - R * c - f ^ 2) / 2`

(`Skein.TwoCentre.re_sq_eq_sqRe`).  This file proves their monotonicity in `R`
(`sqIm_le_sqIm`, `sqIm_lt_sqIm`: the imaginary part grows; `sqRe_le_sqRe`: the real part
decreases inside the disc of radius `f`; `sqNorm_lt_iff`: the ray leaves this disc at
`R = - 2 * f ^ 2 * c`) and their derivatives (`hasDerivAt_sqNorm`, `hasDerivAt_sqIm`,
`hasDerivAt_sqRe`).

The second part expresses the rounded absolute value `μ * smoothAbs (x / μ)` as a function
`Skein.TwoCentre.sqAbs μ (x ^ 2)` of the square, with its bounds and its derivative.
-/


open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace Skein.TwoCentre

variable {f c μ R R₁ R₂ r α : ℝ} {W : ℂ}

/-! ### The squares of the coordinates along a ray -/

/-- The squared norm of the points `W` with `W ^ 2 - f ^ 2` of polar coordinates `(R, α)`, as a
function of `c = cos α` and `R`. -/
def sqNorm (f c R : ℝ) : ℝ :=
  √(R ^ 2 + 2 * R * f ^ 2 * c + f ^ 4)

/-- The square of the real part of the points `W` with `W ^ 2 - f ^ 2` of polar coordinates
`(R, α)`, as a function of `c = cos α` and `R`. -/
def sqRe (f c R : ℝ) : ℝ :=
  (sqNorm f c R + R * c + f ^ 2) / 2

/-- The square of the imaginary part of the points `W` with `W ^ 2 - f ^ 2` of polar coordinates
`(R, α)`, as a function of `c = cos α` and `R`. -/
def sqIm (f c R : ℝ) : ℝ :=
  (sqNorm f c R - R * c - f ^ 2) / 2

/-- The squared norm along a ray is nonnegative. -/
theorem sqNorm_nonneg (f c R : ℝ) : 0 ≤ sqNorm f c R :=
  Real.sqrt_nonneg _

/-- The square of the squared norm along a ray, for `c` a cosine. -/
theorem sqNorm_sq (hc : |c| ≤ 1) (f R : ℝ) :
    sqNorm f c R ^ 2 = R ^ 2 + 2 * R * f ^ 2 * c + f ^ 4 := by
  have h1 : c ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg c) hc
  refine Real.sq_sqrt ?_
  nlinarith [sq_nonneg (R + c * f ^ 2), mul_nonneg (sq_nonneg (f ^ 2)) (sub_nonneg.2 h1)]

/-- The real part of `W ^ 2` is at most the squared norm of `W` in absolute value. -/
theorem abs_le_sqNorm (hc : |c| ≤ 1) (f R : ℝ) : |R * c + f ^ 2| ≤ sqNorm f c R := by
  have h1 : c ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg c) hc
  refine Real.abs_le_sqrt ?_
  nlinarith [mul_nonneg (sq_nonneg R) (sub_nonneg.2 h1)]

/-- The square of the real part along a ray is nonnegative. -/
theorem sqRe_nonneg (hc : |c| ≤ 1) (f R : ℝ) : 0 ≤ sqRe f c R := by
  have h := (abs_le.1 (abs_le_sqNorm hc f R)).1
  unfold sqRe
  linarith

/-- The square of the imaginary part along a ray is nonnegative. -/
theorem sqIm_nonneg (hc : |c| ≤ 1) (f R : ℝ) : 0 ≤ sqIm f c R := by
  have h := (abs_le.1 (abs_le_sqNorm hc f R)).2
  unfold sqIm
  linarith

/-- The squares of the real and of the imaginary part add up to the squared norm. -/
theorem sqRe_add_sqIm (f c R : ℝ) : sqRe f c R + sqIm f c R = sqNorm f c R := by
  unfold sqRe sqIm
  ring

/-- The difference of the squares of the real and of the imaginary part is the real part of
`W ^ 2`. -/
theorem sqRe_sub_sqIm (f c R : ℝ) : sqRe f c R - sqIm f c R = R * c + f ^ 2 := by
  unfold sqRe sqIm
  ring

/-- The square of the real part of a point, from the polar coordinates of its image. -/
theorem re_sq_eq_sqRe (hW : W ^ 2 = (r : ℂ) * Complex.exp (α * Complex.I) + (f : ℂ) ^ 2) :
    W.re ^ 2 = sqRe f (Real.cos α) r ∧ W.im ^ 2 = sqIm f (Real.cos α) r := by
  obtain ⟨h1, h2⟩ := re_sq_sub_im_sq_and_of_sq_eq hW
  have hcs := Real.sin_sq_add_cos_sq α
  have hN : sqNorm f (Real.cos α) r = W.re ^ 2 + W.im ^ 2 := by
    unfold sqNorm
    rw [show r ^ 2 + 2 * r * f ^ 2 * Real.cos α + f ^ 4 = (W.re ^ 2 + W.im ^ 2) ^ 2 by
      have e : (W.re ^ 2 + W.im ^ 2) ^ 2 = (W.re ^ 2 - W.im ^ 2) ^ 2 + (2 * W.re * W.im) ^ 2 := by
        ring
      rw [e, h1, h2]
      linear_combination -(r ^ 2) * hcs]
    exact Real.sqrt_sq (by positivity)
  unfold sqRe sqIm
  rw [hN]
  constructor <;> linarith

/-- The identity behind the growth of the imaginary part along a ray. -/
theorem mul_add_sub_eq (hc : |c| ≤ 1) (f R : ℝ) :
    R * (R + c * f ^ 2 - c * sqNorm f c R) = 2 * sqIm f c R * (sqNorm f c R + f ^ 2) := by
  unfold sqIm
  linear_combination -(sqNorm_sq hc f R)

/-- The identity behind the decay of the real part along a ray inside the circle through the
two centres. -/
theorem mul_add_add_eq (hc : |c| ≤ 1) (f R : ℝ) :
    R * (R + c * f ^ 2 + c * sqNorm f c R) = 2 * sqRe f c R * (sqNorm f c R - f ^ 2) := by
  unfold sqRe
  linear_combination -(sqNorm_sq hc f R)

/-- The squared norm vanishes only at `R = - c * f ^ 2`. -/
theorem sqNorm_eq_zero (hc : |c| ≤ 1) (h : sqNorm f c R = 0) : R = -(c * f ^ 2) := by
  have h1 : c ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg c) hc
  have h2 := sqNorm_sq hc f R
  rw [h] at h2
  have h3 : (R + c * f ^ 2) ^ 2 = 0 := by
    nlinarith [sq_nonneg (R + c * f ^ 2), mul_nonneg (sq_nonneg (f ^ 2)) (sub_nonneg.2 h1)]
  have h4 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h3
  linarith

/-- The square of the imaginary part does not decrease along a ray. -/
theorem sqIm_le_sqIm (hc : |c| ≤ 1) (f : ℝ) (h1 : 0 < R₁) (h12 : R₁ ≤ R₂) :
    sqIm f c R₁ ≤ sqIm f c R₂ := by
  have k1 := mul_add_sub_eq hc f R₁
  have k2 := mul_add_sub_eq hc f R₂
  have n1 := sqNorm_nonneg f c R₁
  have n2 := sqNorm_nonneg f c R₂
  have v1 := sqIm_nonneg hc f R₁
  have v2 := sqIm_nonneg hc f R₂
  have t1 : 0 ≤ R₁ + c * f ^ 2 - c * sqNorm f c R₁ := by
    by_contra hcon
    nlinarith [mul_nonneg v1 (add_nonneg n1 (sq_nonneg f))]
  have t2 : 0 ≤ R₂ + c * f ^ 2 - c * sqNorm f c R₂ := by
    by_contra hcon
    nlinarith [mul_nonneg v2 (add_nonneg n2 (sq_nonneg f))]
  have s1 := sqNorm_sq hc f R₁
  have s2 := sqNorm_sq hc f R₂
  have key : 0 ≤ (sqNorm f c R₂ - sqNorm f c R₁ - c * (R₂ - R₁)) *
      (sqNorm f c R₁ + sqNorm f c R₂) := by
    have e : (sqNorm f c R₂ - sqNorm f c R₁ - c * (R₂ - R₁)) *
        (sqNorm f c R₁ + sqNorm f c R₂) =
        (R₂ - R₁) * ((R₁ + c * f ^ 2 - c * sqNorm f c R₁) +
          (R₂ + c * f ^ 2 - c * sqNorm f c R₂)) := by
      linear_combination s2 - s1
    rw [e]
    exact mul_nonneg (by linarith) (by linarith)
  unfold sqIm
  by_contra hcon
  have hneg : sqNorm f c R₂ - sqNorm f c R₁ - c * (R₂ - R₁) < 0 := by linarith
  have hsum : sqNorm f c R₁ + sqNorm f c R₂ = 0 := by
    by_contra hne
    have hpos : 0 < sqNorm f c R₁ + sqNorm f c R₂ := lt_of_le_of_ne (by linarith) (Ne.symm hne)
    nlinarith
  have z1 : sqNorm f c R₁ = 0 := by linarith
  have z2 : sqNorm f c R₂ = 0 := by linarith
  have e1 := sqNorm_eq_zero hc z1
  have e2 := sqNorm_eq_zero hc z2
  rw [z1, z2, e1, e2] at hneg
  linarith

/-- The square of the imaginary part increases along a ray, once it is positive. -/
theorem sqIm_lt_sqIm (hc : |c| ≤ 1) (f : ℝ) (h1 : 0 < R₁) (h12 : R₁ < R₂)
    (hV : 0 < sqIm f c R₁) : sqIm f c R₁ < sqIm f c R₂ := by
  have k1 := mul_add_sub_eq hc f R₁
  have k2 := mul_add_sub_eq hc f R₂
  have n1 := sqNorm_nonneg f c R₁
  have n2 := sqNorm_nonneg f c R₂
  have v2 := sqIm_nonneg hc f R₂
  have u1 := sqRe_nonneg hc f R₁
  have hN1 : 0 < sqNorm f c R₁ := by
    have := sqRe_add_sqIm f c R₁
    linarith
  have t1 : 0 < R₁ + c * f ^ 2 - c * sqNorm f c R₁ := by
    by_contra hcon
    nlinarith [mul_pos hV (add_pos_of_pos_of_nonneg hN1 (sq_nonneg f))]
  have t2 : 0 ≤ R₂ + c * f ^ 2 - c * sqNorm f c R₂ := by
    by_contra hcon
    nlinarith [mul_nonneg v2 (add_nonneg n2 (sq_nonneg f))]
  have s1 := sqNorm_sq hc f R₁
  have s2 := sqNorm_sq hc f R₂
  have key : 0 < (sqNorm f c R₂ - sqNorm f c R₁ - c * (R₂ - R₁)) *
      (sqNorm f c R₁ + sqNorm f c R₂) := by
    have e : (sqNorm f c R₂ - sqNorm f c R₁ - c * (R₂ - R₁)) *
        (sqNorm f c R₁ + sqNorm f c R₂) =
        (R₂ - R₁) * ((R₁ + c * f ^ 2 - c * sqNorm f c R₁) +
          (R₂ + c * f ^ 2 - c * sqNorm f c R₂)) := by
      linear_combination s2 - s1
    rw [e]
    exact mul_pos (by linarith) (by linarith)
  have hpos : 0 < sqNorm f c R₂ - sqNorm f c R₁ - c * (R₂ - R₁) := by
    by_contra hcon
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hcon)
      (by linarith : 0 ≤ sqNorm f c R₁ + sqNorm f c R₂)
    linarith
  unfold sqIm
  linarith

/-- The square of the real part does not increase along a ray inside the circle through the
two centres. -/
theorem sqRe_le_sqRe (hc : |c| ≤ 1) (h1 : 0 < R₁) (h12 : R₁ ≤ R₂)
    (hN1 : sqNorm f c R₁ ≤ f ^ 2) (hN2 : sqNorm f c R₂ ≤ f ^ 2) :
    sqRe f c R₂ ≤ sqRe f c R₁ := by
  have k1 := mul_add_add_eq hc f R₁
  have k2 := mul_add_add_eq hc f R₂
  have n1 := sqNorm_nonneg f c R₁
  have n2 := sqNorm_nonneg f c R₂
  have v1 := sqRe_nonneg hc f R₁
  have v2 := sqRe_nonneg hc f R₂
  have t1 : R₁ + c * f ^ 2 + c * sqNorm f c R₁ ≤ 0 := by
    by_contra hcon
    nlinarith [mul_nonneg v1 (sub_nonneg.2 hN1)]
  have t2 : R₂ + c * f ^ 2 + c * sqNorm f c R₂ ≤ 0 := by
    by_contra hcon
    nlinarith [mul_nonneg v2 (sub_nonneg.2 hN2)]
  have s1 := sqNorm_sq hc f R₁
  have s2 := sqNorm_sq hc f R₂
  have key : 0 ≤ (sqNorm f c R₁ - sqNorm f c R₂ - c * (R₂ - R₁)) *
      (sqNorm f c R₁ + sqNorm f c R₂) := by
    have e : (sqNorm f c R₁ - sqNorm f c R₂ - c * (R₂ - R₁)) *
        (sqNorm f c R₁ + sqNorm f c R₂) =
        -((R₂ - R₁) * ((R₁ + c * f ^ 2 + c * sqNorm f c R₁) +
          (R₂ + c * f ^ 2 + c * sqNorm f c R₂))) := by
      linear_combination s1 - s2
    rw [e]
    exact neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
  unfold sqRe
  by_contra hcon
  have hneg : sqNorm f c R₁ - sqNorm f c R₂ - c * (R₂ - R₁) < 0 := by linarith
  have hsum : sqNorm f c R₁ + sqNorm f c R₂ = 0 := by
    by_contra hne
    have hpos : 0 < sqNorm f c R₁ + sqNorm f c R₂ := lt_of_le_of_ne (by linarith) (Ne.symm hne)
    nlinarith
  have z1 : sqNorm f c R₁ = 0 := by linarith
  have z2 : sqNorm f c R₂ = 0 := by linarith
  have e1 := sqNorm_eq_zero hc z1
  have e2 := sqNorm_eq_zero hc z2
  rw [z1, z2, e1, e2] at hneg
  linarith

/-- A point of a ray lies inside the circle through the two centres up to the radius
`-2 f² c`. -/
theorem sqNorm_lt_iff (hc : |c| ≤ 1) (hf : 0 < f) (hR : 0 < R) :
    sqNorm f c R < f ^ 2 ↔ R < -(2 * f ^ 2 * c) := by
  have s := sqNorm_sq hc f R
  have n := sqNorm_nonneg f c R
  have hf2 : 0 < f ^ 2 := by positivity
  constructor
  · intro h
    have : sqNorm f c R ^ 2 < (f ^ 2) ^ 2 := by nlinarith
    nlinarith
  · intro h
    have : sqNorm f c R ^ 2 < (f ^ 2) ^ 2 := by nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 hf2.le this

/-! ### Derivatives along a ray -/

/-- Where the imaginary part does not vanish, the norm does not vanish. -/
theorem sqNorm_pos_of_sqIm_pos (hc : |c| ≤ 1) (hV : 0 < sqIm f c R) : 0 < sqNorm f c R := by
  have h1 := sqRe_add_sqIm f c R
  have h2 := sqRe_nonneg hc f R
  linarith

/-- The derivative of the squared norm along a ray. -/
theorem hasDerivAt_sqNorm (hN : 0 < sqNorm f c R) :
    HasDerivAt (sqNorm f c) ((R + c * f ^ 2) / sqNorm f c R) R := by
  have ha : HasDerivAt (fun R : ℝ => R ^ 2) (2 * R) R := by
    simpa using hasDerivAt_pow 2 R
  have hb : HasDerivAt (fun R : ℝ => 2 * R * f ^ 2 * c) (2 * f ^ 2 * c) R := by
    have h := (((hasDerivAt_id R).const_mul (2 : ℝ)).mul_const (f ^ 2)).mul_const c
    simpa using h
  have h1 : HasDerivAt (fun R : ℝ => R ^ 2 + 2 * R * f ^ 2 * c + f ^ 4)
      (2 * R + 2 * f ^ 2 * c) R := (ha.add hb).add_const _
  have hne : R ^ 2 + 2 * R * f ^ 2 * c + f ^ 4 ≠ 0 := fun h0 => by
    unfold sqNorm at hN
    rw [h0, Real.sqrt_zero] at hN
    exact lt_irrefl _ hN
  have h2 := h1.sqrt hne
  have e : (2 * R + 2 * f ^ 2 * c) / (2 * √(R ^ 2 + 2 * R * f ^ 2 * c + f ^ 4)) =
      (R + c * f ^ 2) / sqNorm f c R := by
    unfold sqNorm
    rw [show 2 * R + 2 * f ^ 2 * c = 2 * (R + c * f ^ 2) by ring, mul_div_mul_left _ _ two_ne_zero]
  rw [e] at h2
  exact h2

/-- The derivative of the square of the imaginary part along a ray. -/
theorem hasDerivAt_sqIm (hc : |c| ≤ 1) (hR : 0 < R) (hN : 0 < sqNorm f c R) :
    HasDerivAt (sqIm f c) (sqIm f c R * (sqNorm f c R + f ^ 2) / (R * sqNorm f c R)) R := by
  have h := (((hasDerivAt_sqNorm hN).sub ((hasDerivAt_id R).mul_const c)).sub_const
    (f ^ 2)).div_const 2
  have key := mul_add_sub_eq hc f R
  have e : ((R + c * f ^ 2) / sqNorm f c R - 1 * c) / 2 =
      sqIm f c R * (sqNorm f c R + f ^ 2) / (R * sqNorm f c R) := by
    rw [div_eq_div_iff two_ne_zero (mul_pos hR hN).ne', div_sub' hN.ne', div_mul_eq_mul_div,
      div_eq_iff hN.ne']
    linear_combination sqNorm f c R * key
  rw [e] at h
  exact h

/-- The derivative of the square of the real part along a ray. -/
theorem hasDerivAt_sqRe (hc : |c| ≤ 1) (hR : 0 < R) (hN : 0 < sqNorm f c R) :
    HasDerivAt (sqRe f c) (sqRe f c R * (sqNorm f c R - f ^ 2) / (R * sqNorm f c R)) R := by
  have h := (((hasDerivAt_sqNorm hN).add ((hasDerivAt_id R).mul_const c)).add_const
    (f ^ 2)).div_const 2
  have key := mul_add_add_eq hc f R
  have e : ((R + c * f ^ 2) / sqNorm f c R + 1 * c) / 2 =
      sqRe f c R * (sqNorm f c R - f ^ 2) / (R * sqNorm f c R) := by
    rw [div_eq_div_iff two_ne_zero (mul_pos hR hN).ne', div_add' _ _ _ hN.ne',
      div_mul_eq_mul_div, div_eq_iff hN.ne']
    linear_combination sqNorm f c R * key
  rw [e] at h
  exact h


/-! ### The rounded absolute value as a function of the square -/

/-- The rounded absolute value at the scale `μ`, as a function of the square: the value at
`x ^ 2` is `μ * smoothAbs (x / μ)`. -/
def sqAbs (μ U : ℝ) : ℝ :=
  √(U + μ ^ 2 * Real.smoothTransition (2 - U / μ ^ 2))

/-- The rounded absolute value at the scale `μ` is `sqAbs μ` of the square. -/
theorem mul_smoothAbs_div_eq (hμ : 0 < μ) (x : ℝ) : μ * smoothAbs (x / μ) = sqAbs μ (x ^ 2) := by
  have e : x / μ * (x / μ) = x ^ 2 / μ ^ 2 := by
    field_simp
  unfold smoothAbs sqAbs
  rw [e]
  have h1 : μ * √(x ^ 2 / μ ^ 2 + Real.smoothTransition (2 - x ^ 2 / μ ^ 2)) =
      √(μ ^ 2 * (x ^ 2 / μ ^ 2 + Real.smoothTransition (2 - x ^ 2 / μ ^ 2))) := by
    rw [Real.sqrt_mul (sq_nonneg μ), Real.sqrt_sq hμ.le]
  rw [h1]
  congr 1
  field_simp

/-- The radicand of `sqAbs μ U` is at least `μ ^ 2`. -/
theorem sq_le_sqAbs_radicand (hμ : 0 < μ) {U : ℝ} (hU : 0 ≤ U) :
    μ ^ 2 ≤ U + μ ^ 2 * Real.smoothTransition (2 - U / μ ^ 2) := by
  have hμ2 : 0 < μ ^ 2 := by positivity
  rcases le_total U (μ ^ 2) with h | h
  · have h1 : U / μ ^ 2 ≤ 1 := (div_le_one hμ2).2 h
    rw [Real.smoothTransition.one_of_one_le (by linarith)]
    linarith
  · nlinarith [Real.smoothTransition.nonneg (2 - U / μ ^ 2)]

/-- The rounded absolute value at the scale `μ` is at least `μ`. -/
theorem le_sqAbs (hμ : 0 < μ) {U : ℝ} (hU : 0 ≤ U) : μ ≤ sqAbs μ U := by
  calc μ = √(μ ^ 2) := (Real.sqrt_sq hμ.le).symm
    _ ≤ sqAbs μ U := Real.sqrt_le_sqrt (sq_le_sqAbs_radicand hμ hU)

/-- The rounded absolute value is at least the absolute value. -/
theorem sqrt_le_sqAbs (μ : ℝ) {U : ℝ} : √U ≤ sqAbs μ U :=
  Real.sqrt_le_sqrt (by nlinarith [sq_nonneg μ, Real.smoothTransition.nonneg (2 - U / μ ^ 2)])

/-- The rounded absolute value is the absolute value away from the origin. -/
theorem sqAbs_of_le (hμ : 0 < μ) {U : ℝ} (hU : 2 * μ ^ 2 ≤ U) : sqAbs μ U = √U := by
  have hμ2 : 0 < μ ^ 2 := by positivity
  have h1 : 2 ≤ U / μ ^ 2 := (le_div_iff₀ hμ2).2 hU
  unfold sqAbs
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, add_zero]

/-- The rounded absolute value exceeds the absolute value by at most `μ`. -/
theorem sqAbs_le (hμ : 0 < μ) {U : ℝ} (hU : 0 ≤ U) : sqAbs μ U ≤ √U + μ := by
  unfold sqAbs
  rw [Real.sqrt_le_left (by positivity)]
  have h1 := Real.smoothTransition.le_one (2 - U / μ ^ 2)
  have h2 := Real.sq_sqrt hU
  nlinarith [Real.sqrt_nonneg U, sq_nonneg μ]

/-- The derivative of the rounded absolute value as a function of the square. -/
theorem hasDerivAt_sqAbs (hμ : 0 < μ) {U : ℝ} (hU : 0 ≤ U) :
    HasDerivAt (sqAbs μ)
      ((1 - deriv Real.smoothTransition (2 - U / μ ^ 2)) / (2 * sqAbs μ U)) U := by
  have hμ2 : 0 < μ ^ 2 := by positivity
  have h1 : HasDerivAt (fun U : ℝ => 2 - U / μ ^ 2) (-(1 / μ ^ 2)) U :=
    ((hasDerivAt_id U).div_const _).const_sub 2
  have h2 : HasDerivAt (fun U : ℝ => Real.smoothTransition (2 - U / μ ^ 2))
      (deriv Real.smoothTransition (2 - U / μ ^ 2) * -(1 / μ ^ 2)) U :=
    (Real.hasDerivAt_smoothTransition _).comp U h1
  have h3 : HasDerivAt (fun U : ℝ => U + μ ^ 2 * Real.smoothTransition (2 - U / μ ^ 2))
      (1 + μ ^ 2 * (deriv Real.smoothTransition (2 - U / μ ^ 2) * -(1 / μ ^ 2))) U :=
    (hasDerivAt_id U).add (h2.const_mul _)
  have hne : U + μ ^ 2 * Real.smoothTransition (2 - U / μ ^ 2) ≠ 0 := by
    have := sq_le_sqAbs_radicand hμ hU
    exact (lt_of_lt_of_le hμ2 this).ne'
  have h4 := h3.sqrt hne
  have e : (1 + μ ^ 2 * (deriv Real.smoothTransition (2 - U / μ ^ 2) * -(1 / μ ^ 2))) /
      (2 * √(U + μ ^ 2 * Real.smoothTransition (2 - U / μ ^ 2))) =
      (1 - deriv Real.smoothTransition (2 - U / μ ^ 2)) / (2 * sqAbs μ U) := by
    unfold sqAbs
    congr 1
    field_simp
    ring
  rw [e] at h4
  exact h4

/-- The slope of the rounded absolute value, weighted by the square, is at least `-3 μ / 2`. -/
theorem neg_le_slope_sqAbs (hμ : 0 < μ) {U : ℝ} (hU : 0 ≤ U) :
    -(3 / 2 * μ) ≤
      (1 - deriv Real.smoothTransition (2 - U / μ ^ 2)) * U / sqAbs μ U := by
  have hμ2 : 0 < μ ^ 2 := by positivity
  have hS : 0 < sqAbs μ U := lt_of_lt_of_le hμ (le_sqAbs hμ hU)
  rcases le_total (2 * μ ^ 2) U with h | h
  · have h1 : 2 ≤ U / μ ^ 2 := (le_div_iff₀ hμ2).2 h
    rw [Real.deriv_smoothTransition_of_nonpos (by linarith)]
    have : 0 ≤ (1 - 0) * U / sqAbs μ U := by positivity
    linarith
  · have hT0 := Real.deriv_smoothTransition_nonneg (2 - U / μ ^ 2)
    have hT2 := Real.deriv_smoothTransition_le_two (2 - U / μ ^ 2)
    have hsq := Real.sq_sqrt hU
    have hr := Real.sqrt_nonneg U
    have hUS : U / sqAbs μ U ≤ √U := by
      rw [div_le_iff₀ hS]
      nlinarith [sqrt_le_sqAbs μ (U := U)]
    have hr2 : √U ≤ 3 / 2 * μ := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      nlinarith
    have hq : 0 ≤ U / sqAbs μ U := by positivity
    rw [mul_div_assoc]
    nlinarith

/-- Away from the corner the slope of the rounded absolute value, weighted by the square, is
the absolute value. -/
theorem slope_sqAbs_of_le (hμ : 0 < μ) {U : ℝ} (hU : 2 * μ ^ 2 ≤ U) :
    (1 - deriv Real.smoothTransition (2 - U / μ ^ 2)) * U / sqAbs μ U = √U := by
  have hμ2 : 0 < μ ^ 2 := by positivity
  have h1 : 2 ≤ U / μ ^ 2 := (le_div_iff₀ hμ2).2 hU
  have hU0 : 0 < U := by nlinarith
  rw [Real.deriv_smoothTransition_of_nonpos (by linarith), sqAbs_of_le hμ hU, sub_zero, one_mul]
  exact Real.div_sqrt

end Skein.TwoCentre
