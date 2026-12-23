/-
The arc round a vertex of an ideal triangle, and the curve of the upper half-plane made of its
translates.
-/
import Canon.Lemmas.Teichmuller.GraphLift
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The arc round a vertex of an ideal triangle and its lift

In the plane of the barycentric coordinates of a triangle, the arc
`u ↦ (α u, β u, 1 - α u - β u)` with the weights `α u = sin (π (1 - u) / 3) / √3` and
`β u = sin (π u / 3) / √3`, for `0 ≤ u ≤ 1`, joins the midpoints of the two sides at the vertex
`2`.  The weights satisfy `α ^ 2 + α * β + β ^ 2 = 1 / 4`, the equation of the circle of radius
`1 / 2` about this vertex when the triangle is equilateral with sides of length `1`, and the
relations `α (u + 1) = -β u` and `β (u + 1) = α u + β u`, by which the arcs of two triangles
glued along a side are given by one formula in the coordinates around this side.

In the upper half-plane the arc becomes the arc `Teichmuller.cuspArc`, with the abscissa
`β / (α + β)` and the height `√(α + β - 1 / 4) / (α + β)`, from `i` to `1 + i`; its velocity
points to the right, and it is horizontal and the same at the two ends.  The translates of the
arc by the integers make up the curve `Teichmuller.cuspCurve`, run at the speed of two arcs in
unit time.

## Main statements

* `Teichmuller.cuspAl`, `Teichmuller.cuspBe`, `Teichmuller.cuspAl_sq_add`: the weights and the
  relation between them.
* `Teichmuller.cuspArc`, `Teichmuller.hasDerivAt_cuspArc`: the arc of the upper half-plane and
  its velocity.
* `Teichmuller.cuspCurve`, `Teichmuller.contDiff_cuspCurve`, `Teichmuller.cuspCurve_add_one`:
  the curve is continuously differentiable, and the translation by `2` moves it along itself.
* `Teichmuller.isTangentLift_cuspCurve`: following the direction of the curve for one period
  gives the matrix of the translation by `2`.
* `Teichmuller.strictMono_re_cuspCurve`, `Teichmuller.half_lt_im_cuspCurve`: the abscissa of the
  curve increases, and its height stays above `1 / 2`.
-/

open Topology Set Real UpperHalfPlane
open scoped MatrixGroups

namespace Teichmuller

/-- The first weight of the arc round the vertex `2` of a triangle, its barycentric coordinate
at the vertex `0`: `sin (π (1 - u) / 3) / √3`. -/
noncomputable def cuspAl (u : ℝ) : ℝ := sin (π * (1 - u) / 3) / √3

/-- The second weight of the arc round the vertex `2` of a triangle, its barycentric coordinate
at the vertex `1`: `sin (π u / 3) / √3`. -/
noncomputable def cuspBe (u : ℝ) : ℝ := sin (π * u / 3) / √3

/-- The square of `√3` is `3`. -/
theorem sqrt_three_mul_self : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)

/-- The number `√3` is positive. -/
theorem sqrt_three_pos : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)

/-- The first weight in terms of the angle `π u / 3` of the second. -/
theorem cuspAl_eq (u : ℝ) :
    cuspAl u = cos (π * u / 3) / 2 - sin (π * u / 3) / (2 * √3) := by
  have e : π * (1 - u) / 3 = π / 3 - π * u / 3 := by ring
  have h3 := sqrt_three_mul_self
  have hp := sqrt_three_pos
  rw [cuspAl, e, Real.sin_sub, Real.sin_pi_div_three, Real.cos_pi_div_three]
  field_simp

/-- One unit later the first weight is the opposite of the second. -/
theorem cuspAl_add_one (u : ℝ) : cuspAl (u + 1) = -cuspBe u := by
  have e : π * (1 - (u + 1)) / 3 = -(π * u / 3) := by ring
  rw [cuspAl, cuspBe, e, Real.sin_neg, neg_div]

/-- One unit later the second weight is the sum of the two weights. -/
theorem cuspBe_add_one (u : ℝ) : cuspBe (u + 1) = cuspAl u + cuspBe u := by
  have e : π * (u + 1) / 3 = π * u / 3 + π / 3 := by ring
  have h3 := sqrt_three_mul_self
  have hp := sqrt_three_pos
  rw [cuspAl_eq, cuspBe, cuspBe, e, Real.sin_add, Real.sin_pi_div_three, Real.cos_pi_div_three]
  field_simp
  ring

/-- The arc lies on a conic of the plane of barycentric coordinates: the circle of radius
`1 / 2` about the vertex `2` when the triangle is equilateral with sides of length `1`. -/
theorem cuspAl_sq_add (u : ℝ) :
    cuspAl u ^ 2 + cuspAl u * cuspBe u + cuspBe u ^ 2 = 1 / 4 := by
  have h3 := sqrt_three_mul_self
  have hp := sqrt_three_pos
  have hs := Real.sin_sq_add_cos_sq (π * u / 3)
  rw [cuspAl_eq, cuspBe]
  field_simp
  nlinarith [h3, hs]

/-- On the unit interval the second weight is not negative. -/
theorem cuspBe_nonneg {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : 0 ≤ cuspBe u := by
  have hp := sqrt_three_pos
  have : 0 ≤ sin (π * u / 3) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
  exact div_nonneg this hp.le

/-- The second weight is positive after the start of the arc. -/
theorem cuspBe_pos {u : ℝ} (h0 : 0 < u) (h1 : u ≤ 1) : 0 < cuspBe u := by
  have hp := sqrt_three_pos
  have : 0 < sin (π * u / 3) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  exact div_pos this hp

/-- The first weight is the second one with the arc run backwards. -/
theorem cuspAl_eq_cuspBe (u : ℝ) : cuspAl u = cuspBe (1 - u) := rfl

/-- On the unit interval the first weight is not negative. -/
theorem cuspAl_nonneg {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : 0 ≤ cuspAl u :=
  cuspBe_nonneg (u := 1 - u) (by linarith) (by linarith)

/-- The first weight is positive before the end of the arc. -/
theorem cuspAl_pos {u : ℝ} (h0 : 0 ≤ u) (h1 : u < 1) : 0 < cuspAl u :=
  cuspBe_pos (u := 1 - u) (by linarith) (by linarith)

/-- In the first half of the arc the first weight is the larger one. -/
theorem cuspBe_lt_cuspAl {u : ℝ} (h0 : 0 ≤ u) (h1 : u < 1 / 2) : cuspBe u < cuspAl u := by
  have hp := sqrt_three_pos
  rw [cuspAl, cuspBe]
  refine div_lt_div_of_pos_right ?_ hp
  refine Real.sin_lt_sin_of_lt_of_le_pi_div_two ?_ ?_ ?_ <;> nlinarith [Real.pi_pos]

/-- In the second half of the arc the second weight is the larger one. -/
theorem cuspAl_lt_cuspBe {u : ℝ} (h0 : 1 / 2 < u) (h1 : u ≤ 1) : cuspAl u < cuspBe u := by
  have h := cuspBe_lt_cuspAl (u := 1 - u) (by linarith) (by linarith)
  rw [cuspAl_eq_cuspBe] at h ⊢
  simpa using h

/-- On the unit interval the sum of the two weights is at least `1 / 2`. -/
theorem half_le_cuspAl_add {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : 1 / 2 ≤ cuspAl u + cuspBe u := by
  have ha := cuspAl_nonneg h0 h1
  have hb := cuspBe_nonneg h0 h1
  have hq := cuspAl_sq_add u
  nlinarith [mul_nonneg ha hb]

/-- The sum of the two weights is less than `1`. -/
theorem cuspAl_add_lt_one (u : ℝ) : cuspAl u + cuspBe u < 1 := by
  have hq := cuspAl_sq_add u
  nlinarith [sq_nonneg (cuspAl u - cuspBe u), sq_nonneg (cuspAl u + cuspBe u)]

/-- On the conic of the weights, the larger weight plus twice the smaller one is less than `1`: the
third barycentric coordinate is larger than the smaller weight. -/
theorem cuspAl_add_two_mul_lt_one {a b : ℝ} (hq : a ^ 2 + a * b + b ^ 2 = 1 / 4) (hb : 0 ≤ b)
    (hab : b ≤ a) : a + 2 * b < 1 := by
  nlinarith [mul_nonneg hb (sub_nonneg.2 hab), mul_nonneg (sub_nonneg.2 hab) (hb.trans hab),
    sq_nonneg (a + 2 * b - 1), sq_nonneg a, sq_nonneg b]

/-- The first weight at the start of the arc. -/
theorem cuspAl_zero : cuspAl 0 = 1 / 2 := by
  have hp := sqrt_three_pos
  rw [cuspAl, show π * (1 - 0) / 3 = π / 3 by ring, Real.sin_pi_div_three]
  field_simp

/-- The second weight at the start of the arc. -/
theorem cuspBe_zero : cuspBe 0 = 0 := by
  rw [cuspBe]
  simp

/-- The first weight at the end of the arc. -/
theorem cuspAl_one : cuspAl 1 = 0 := by
  rw [cuspAl]
  simp

/-- The second weight at the end of the arc. -/
theorem cuspBe_one : cuspBe 1 = 1 / 2 := by
  have hp := sqrt_three_pos
  rw [cuspBe, show π * 1 / 3 = π / 3 by ring, Real.sin_pi_div_three]
  field_simp

/-- The derivative of the first weight. -/
noncomputable def cuspAlD (u : ℝ) : ℝ := -(π / 3 * cos (π * (1 - u) / 3) / √3)

/-- The derivative of the second weight. -/
noncomputable def cuspBeD (u : ℝ) : ℝ := π / 3 * cos (π * u / 3) / √3

/-- The derivative of the second weight. -/
theorem hasDerivAt_cuspBe (u : ℝ) : HasDerivAt cuspBe (cuspBeD u) u := by
  have h1 : HasDerivAt (fun u : ℝ => π * u / 3) (π / 3) u := by
    simpa using ((hasDerivAt_id u).const_mul π).div_const 3
  have h3 := ((Real.hasDerivAt_sin (π * u / 3)).comp u h1).div_const √3
  have e : cos (π * u / 3) * (π / 3) / √3 = cuspBeD u := by
    unfold cuspBeD
    ring
  rw [← e]
  exact h3

/-- The derivative of the first weight. -/
theorem hasDerivAt_cuspAl (u : ℝ) : HasDerivAt cuspAl (cuspAlD u) u := by
  have h1 : HasDerivAt (fun u : ℝ => π * (1 - u) / 3) (-(π / 3)) u := by
    have := (((hasDerivAt_id u).const_sub 1).const_mul π).div_const 3
    have e : π * -1 / 3 = -(π / 3) := by ring
    rw [← e]
    exact this
  have h3 := ((Real.hasDerivAt_sin (π * (1 - u) / 3)).comp u h1).div_const √3
  have e : cos (π * (1 - u) / 3) * -(π / 3) / √3 = cuspAlD u := by
    unfold cuspAlD
    ring
  rw [← e]
  exact h3

/-- The first weight is continuous. -/
theorem continuous_cuspAl : Continuous cuspAl := by
  unfold cuspAl
  fun_prop

/-- The second weight is continuous. -/
theorem continuous_cuspBe : Continuous cuspBe := by
  unfold cuspBe
  fun_prop

/-- The derivative of the first weight is continuous. -/
theorem continuous_cuspAlD : Continuous cuspAlD := by
  unfold cuspAlD
  fun_prop

/-- The derivative of the second weight is continuous. -/
theorem continuous_cuspBeD : Continuous cuspBeD := by
  unfold cuspBeD
  fun_prop

/-- The arc turns about the vertex at a constant rate: the determinant of the weights and their
derivatives is constant. -/
theorem cuspBeD_mul_sub (u : ℝ) :
    cuspBeD u * cuspAl u - cuspBe u * cuspAlD u = π * √3 / 18 := by
  have hp := sqrt_three_pos
  have h3 := sqrt_three_mul_self
  have hs := Real.sin_add (π * (1 - u) / 3) (π * u / 3)
  rw [show π * (1 - u) / 3 + π * u / 3 = π / 3 by ring, Real.sin_pi_div_three] at hs
  rw [cuspBeD, cuspAl, cuspBe, cuspAlD]
  field_simp
  nlinarith [hs, h3]

/-! ### The arc above one tile -/

/-- The abscissa of the arc of the upper half-plane: the ratio of the second weight to the sum
of the two weights. -/
noncomputable def cuspX (u : ℝ) : ℝ := cuspBe u / (cuspAl u + cuspBe u)

/-- The height of the arc of the upper half-plane. -/
noncomputable def cuspY (u : ℝ) : ℝ := √(cuspAl u + cuspBe u - 1 / 4) / (cuspAl u + cuspBe u)

/-- The arc of the upper half-plane over the arc round the vertex `2` of the triangle, as a
complex number: it goes from `i` to `1 + i`. -/
noncomputable def cuspArc (u : ℝ) : ℂ := (cuspX u : ℂ) + (cuspY u : ℂ) * Complex.I

/-- The velocity of the arc of the upper half-plane. -/
noncomputable def cuspArcD (u : ℝ) : ℂ :=
  ((π * √3 / 18 / (cuspAl u + cuspBe u) ^ 2 : ℝ) : ℂ) +
    ((((cuspAlD u + cuspBeD u) / (2 * √(cuspAl u + cuspBe u - 1 / 4)) * (cuspAl u + cuspBe u) -
      √(cuspAl u + cuspBe u - 1 / 4) * (cuspAlD u + cuspBeD u)) / (cuspAl u + cuspBe u) ^ 2 : ℝ) :
        ℂ) * Complex.I

/-- The derivative of the abscissa of the arc. -/
theorem hasDerivAt_cuspX {u : ℝ} (h : cuspAl u + cuspBe u ≠ 0) :
    HasDerivAt cuspX (π * √3 / 18 / (cuspAl u + cuspBe u) ^ 2) u := by
  have h1 := (hasDerivAt_cuspBe u).div ((hasDerivAt_cuspAl u).add (hasDerivAt_cuspBe u)) h
  have e : (cuspBeD u * (cuspAl u + cuspBe u) - cuspBe u * (cuspAlD u + cuspBeD u)) /
      (cuspAl u + cuspBe u) ^ 2 = π * √3 / 18 / (cuspAl u + cuspBe u) ^ 2 := by
    rw [← cuspBeD_mul_sub u]
    ring
  rw [← e]
  exact h1

/-- The derivative of the height of the arc. -/
theorem hasDerivAt_cuspY {u : ℝ} (h : 1 / 4 < cuspAl u + cuspBe u) :
    HasDerivAt cuspY
      (((cuspAlD u + cuspBeD u) / (2 * √(cuspAl u + cuspBe u - 1 / 4)) * (cuspAl u + cuspBe u) -
        √(cuspAl u + cuspBe u - 1 / 4) * (cuspAlD u + cuspBeD u)) /
          (cuspAl u + cuspBe u) ^ 2) u := by
  have hs : HasDerivAt (fun u => cuspAl u + cuspBe u) (cuspAlD u + cuspBeD u) u :=
    (hasDerivAt_cuspAl u).add (hasDerivAt_cuspBe u)
  have h1 : HasDerivAt (fun u => cuspAl u + cuspBe u - 1 / 4) (cuspAlD u + cuspBeD u) u :=
    hs.sub_const _
  have h2 := h1.sqrt (by linarith : cuspAl u + cuspBe u - 1 / 4 ≠ 0)
  exact h2.div hs (by linarith)

/-- The arc has the velocity `cuspArcD` where the sum of the weights is larger than `1 / 4`. -/
theorem hasDerivAt_cuspArc {u : ℝ} (h : 1 / 4 < cuspAl u + cuspBe u) :
    HasDerivAt cuspArc (cuspArcD u) u :=
  (hasDerivAt_cuspX (by linarith)).ofReal_comp.add
    ((hasDerivAt_cuspY h).ofReal_comp.mul_const Complex.I)

/-- The horizontal part of the velocity of the arc. -/
theorem re_cuspArcD (u : ℝ) : (cuspArcD u).re = π * √3 / 18 / (cuspAl u + cuspBe u) ^ 2 := by
  simp only [cuspArcD, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
    neg_zero, add_zero]

/-- The velocity of the arc points to the right. -/
theorem re_cuspArcD_pos {u : ℝ} (h : cuspAl u + cuspBe u ≠ 0) : 0 < (cuspArcD u).re := by
  rw [re_cuspArcD]
  have := sqrt_three_pos
  have := Real.pi_pos
  positivity

/-- The height of the arc. -/
theorem im_cuspArc (u : ℝ) : (cuspArc u).im = cuspY u := by
  simp [cuspArc]

/-- The height of the arc is positive where the sum of the weights is larger than `1 / 4`. -/
theorem cuspY_pos {u : ℝ} (h : 1 / 4 < cuspAl u + cuspBe u) : 0 < cuspY u := by
  rw [cuspY]
  have : 0 < √(cuspAl u + cuspBe u - 1 / 4) := Real.sqrt_pos.2 (by linarith)
  have h2 : 0 < cuspAl u + cuspBe u := by linarith
  positivity

/-- The square root of `1 / 2 - 1 / 4` is `1 / 2`. -/
theorem sqrt_quarter : √(1 / 2 - 1 / 4 : ℝ) = 1 / 2 := by
  rw [show (1 / 2 - 1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- The arc starts at the point `i`. -/
theorem cuspArc_zero : cuspArc 0 = Complex.I := by
  rw [cuspArc, cuspX, cuspY, cuspAl_zero, cuspBe_zero, add_zero, sqrt_quarter]
  norm_num

/-- The arc ends at the translate by `1` of its starting point. -/
theorem cuspArc_one : cuspArc 1 = cuspArc 0 + 1 := by
  rw [cuspArc_zero, cuspArc, cuspX, cuspY, cuspAl_one, cuspBe_one, zero_add, sqrt_quarter]
  norm_num
  ring

/-- When the sum of the weights is `1 / 2`, as at the two ends of the arc, the velocity is
horizontal. -/
theorem cuspArcD_of_half {u : ℝ} (h : cuspAl u + cuspBe u = 1 / 2) :
    cuspArcD u = ((π * √3 / 18 / (1 / 2) ^ 2 : ℝ) : ℂ) := by
  rw [cuspArcD, h, sqrt_quarter]
  have e : ((cuspAlD u + cuspBeD u) / (2 * (1 / 2)) * (1 / 2) -
      1 / 2 * (cuspAlD u + cuspBeD u)) / (1 / 2 : ℝ) ^ 2 = 0 := by ring
  rw [e]
  simp

/-- The arc has the same velocity at its two ends. -/
theorem cuspArcD_one : cuspArcD 1 = cuspArcD 0 := by
  rw [cuspArcD_of_half (u := 1) (by rw [cuspAl_one, cuspBe_one]; norm_num),
    cuspArcD_of_half (u := 0) (by rw [cuspAl_zero, cuspBe_zero]; norm_num)]

/-- The velocity of the arc is continuous on the unit interval. -/
theorem continuousOn_cuspArcD : ContinuousOn cuspArcD (Icc 0 1) := by
  intro u hu
  have hs := half_le_cuspAl_add hu.1 hu.2
  have h1 : cuspAl u + cuspBe u ≠ 0 := by linarith
  have h2 : √(cuspAl u + cuspBe u - 1 / 4) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
  have ca := continuous_cuspAl
  have cb := continuous_cuspBe
  have cad := continuous_cuspAlD
  have cbd := continuous_cuspBeD
  refine ContinuousAt.continuousWithinAt ?_
  unfold cuspArcD
  have k1 : ContinuousAt (fun u => π * √3 / 18 / (cuspAl u + cuspBe u) ^ 2) u :=
    continuousAt_const.div ((ca.add cb).pow 2).continuousAt (pow_ne_zero 2 h1)
  have k2 : ContinuousAt (fun u => √(cuspAl u + cuspBe u - 1 / 4)) u :=
    (((ca.add cb).sub continuous_const).sqrt).continuousAt
  have k3 : ContinuousAt (fun u => ((cuspAlD u + cuspBeD u) /
      (2 * √(cuspAl u + cuspBe u - 1 / 4)) * (cuspAl u + cuspBe u) -
        √(cuspAl u + cuspBe u - 1 / 4) * (cuspAlD u + cuspBeD u)) /
          (cuspAl u + cuspBe u) ^ 2) u := by
    refine ContinuousAt.div ?_ ((ca.add cb).pow 2).continuousAt (pow_ne_zero 2 h1)
    refine ContinuousAt.sub ?_ (k2.mul (cad.add cbd).continuousAt)
    refine ContinuousAt.mul ?_ (ca.add cb).continuousAt
    exact (cad.add cbd).continuousAt.div (continuousAt_const.mul k2) (mul_ne_zero two_ne_zero h2)
  exact (Complex.continuous_ofReal.continuousAt.comp k1).add
    ((Complex.continuous_ofReal.continuousAt.comp k3).mul continuousAt_const)

/-! ### The curve of the upper half-plane -/

/-- The arc has the velocity `cuspArcD` on the closed unit interval. -/
theorem hasDerivAt_cuspArc_of_mem {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    HasDerivAt cuspArc (cuspArcD u) u :=
  hasDerivAt_cuspArc (by linarith [half_le_cuspAl_add hu.1 hu.2])

/-- The curve of the upper half-plane, as a complex number: in unit time it runs twice through
the arc, moved by `1` the second time. -/
noncomputable def cuspPath (t : ℝ) : ℂ := stepCurve cuspArc 1 (2 * t)

/-- Between the times `n / 2` and `(n + 1) / 2` the curve is the translate by `n` of the arc. -/
theorem cuspPath_of_mem (n : ℤ) {t : ℝ} (h0 : (n : ℝ) ≤ 2 * t) (h1 : 2 * t ≤ n + 1) :
    cuspPath t = (n : ℂ) + cuspArc (2 * t - n) := by
  rw [cuspPath, stepCurve_of_mem cuspArc cuspArc_one n ⟨h0, h1⟩, mul_one]

/-- The curve stays in the upper half-plane. -/
theorem im_cuspPath_pos (t : ℝ) : 0 < (cuspPath t).im := by
  have h0 := Int.floor_le (2 * t)
  have h1 := Int.lt_floor_add_one (2 * t)
  have hs := half_le_cuspAl_add (u := 2 * t - ⌊2 * t⌋) (by linarith) (by linarith)
  rw [cuspPath_of_mem ⌊2 * t⌋ h0 h1.le, Complex.add_im, Complex.intCast_im, zero_add, im_cuspArc]
  exact cuspY_pos (by linarith)

/-- The curve of the upper half-plane made of the translates of the arc by the integers, run at
the speed of two arcs in unit time. -/
noncomputable def cuspCurve (t : ℝ) : ℍ := ⟨cuspPath t, im_cuspPath_pos t⟩

/-- The curve as a complex number. -/
theorem cuspCurve_coe (t : ℝ) : (cuspCurve t : ℂ) = cuspPath t := rfl

/-- The velocity of the curve is twice that of the arc. -/
theorem hasDerivAt_cuspPath (t : ℝ) :
    HasDerivAt cuspPath (2 * cuspArcD (Int.fract (2 * t))) t := by
  have h2 : HasDerivAt (fun t : ℝ => 2 * t) 2 t := by
    simpa using (hasDerivAt_id t).const_mul 2
  have h := (hasDerivAt_stepCurve (fun _ hu => hasDerivAt_cuspArc_of_mem hu) cuspArc_one
    cuspArcD_one (2 * t)).scomp t h2
  refine HasDerivAt.congr_deriv h ?_
  rw [Complex.real_smul]
  norm_num

/-- The curve is continuously differentiable, as a curve of complex numbers. -/
theorem contDiff_cuspPath : ContDiff ℝ 1 cuspPath :=
  (contDiff_stepCurve (fun _ hu => hasDerivAt_cuspArc_of_mem hu) continuousOn_cuspArcD
    cuspArc_one cuspArcD_one).comp (contDiff_const.mul contDiff_id)

/-- The curve is continuously differentiable. -/
theorem contDiff_cuspCurve : ContDiff ℝ 1 fun t => (cuspCurve t : ℂ) :=
  contDiff_cuspPath

/-- The velocity of the curve. -/
theorem deriv_cuspCurve (t : ℝ) :
    deriv (fun s => (cuspCurve s : ℂ)) t = 2 * cuspArcD (Int.fract (2 * t)) :=
  (hasDerivAt_cuspPath t).deriv

/-- The velocity of the curve points to the right. -/
theorem re_deriv_cuspCurve_pos (t : ℝ) : 0 < (deriv (fun s => (cuspCurve s : ℂ)) t).re := by
  rw [deriv_cuspCurve]
  have h0 := Int.fract_nonneg (2 * t)
  have h1 := Int.fract_lt_one (2 * t)
  have := re_cuspArcD_pos (u := Int.fract (2 * t))
    (by linarith [half_le_cuspAl_add h0 h1.le])
  simpa using this

/-- After one period the curve has moved by `2`. -/
theorem cuspPath_add_one (t : ℝ) : cuspPath (t + 1) = cuspPath t + 2 := by
  rw [cuspPath, cuspPath, show 2 * (t + 1) = 2 * t + 1 + 1 by ring, stepCurve_add_one,
    stepCurve_add_one]
  ring

/-- The translation by `2` moves the curve along itself, by one period. -/
theorem cuspCurve_add_one (t : ℝ) : cuspCurve (t + 1) = trans 2 • cuspCurve t := by
  apply UpperHalfPlane.ext
  rw [trans_smul_coe, cuspCurve_coe, cuspCurve_coe, cuspPath_add_one]
  norm_num

/-- Following the direction of the curve for one period gives the translation by `2`. -/
theorem isTangentLift_cuspCurve : IsTangentLift cuspCurve (trans 2) := by
  refine isTangentLift_of_re_deriv_pos cuspCurve contDiff_cuspCurve re_deriv_cuspCurve_pos 2 ?_ ?_
  · have := cuspCurve_add_one 0
    rwa [zero_add] at this
  · rw [deriv_cuspCurve, deriv_cuspCurve]
    norm_num

/-- The curve is continuous. -/
theorem continuous_cuspCurve : Continuous cuspCurve :=
  continuous_of_coe cuspCurve contDiff_cuspCurve.continuous

/-- The velocity of the curve does not vanish. -/
theorem deriv_cuspCurve_ne_zero (t : ℝ) : deriv (fun s => (cuspCurve s : ℂ)) t ≠ 0 := by
  intro h
  have := re_deriv_cuspCurve_pos t
  rw [h] at this
  simp at this

/-- The abscissa of the curve increases. -/
theorem strictMono_re_cuspCurve : StrictMono fun t => (cuspCurve t).re := by
  refine strictMono_of_deriv_pos fun t => ?_
  have h : HasDerivAt (fun t => (cuspCurve t).re)
      (Complex.reCLM (deriv (fun s => (cuspCurve s : ℂ)) t)) t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
      (contDiff_cuspCurve.differentiable (by norm_num) t).hasDerivAt
  rw [h.deriv]
  exact re_deriv_cuspCurve_pos t

/-- After `k` periods the curve has moved by `2 k`. -/
theorem cuspPath_add_intCast (t : ℝ) (k : ℤ) : cuspPath (t + k) = cuspPath t + 2 * k := by
  rw [cuspPath, cuspPath, stepCurve, stepCurve, show 2 * (t + k) = 2 * t + ((2 * k : ℤ) : ℝ) by
    push_cast; ring, Int.floor_add_intCast, Int.fract_add_intCast]
  push_cast
  ring

/-- After `k` periods the abscissa of the curve has increased by `2 k`. -/
theorem re_cuspCurve_add_intCast (t : ℝ) (k : ℤ) :
    (cuspCurve (t + k)).re = (cuspCurve t).re + 2 * k := by
  have h := congrArg Complex.re (cuspPath_add_intCast t k)
  change (cuspPath (t + k)).re = (cuspPath t).re + 2 * k
  simpa using h

/-- The curve stays above the height `1 / 2`. -/
theorem half_lt_im_cuspCurve (t : ℝ) : 1 / 2 < (cuspCurve t).im := by
  have h0 := Int.floor_le (2 * t)
  have h1 := Int.lt_floor_add_one (2 * t)
  have hs := half_le_cuspAl_add (u := 2 * t - ⌊2 * t⌋) (by linarith) (by linarith)
  have hs1 := cuspAl_add_lt_one (2 * t - ⌊2 * t⌋)
  have e : (cuspCurve t).im = cuspY (2 * t - ⌊2 * t⌋) := by
    change (cuspPath t).im = _
    rw [cuspPath_of_mem ⌊2 * t⌋ h0 h1.le, Complex.add_im, Complex.intCast_im, zero_add,
      im_cuspArc]
  rw [e, cuspY]
  set σ := cuspAl (2 * t - ⌊2 * t⌋) + cuspBe (2 * t - ⌊2 * t⌋) with hσ
  have hσ0 : 0 < σ := by linarith
  rw [lt_div_iff₀ hσ0]
  refine Real.lt_sqrt_of_sq_lt ?_
  nlinarith

end Teichmuller
