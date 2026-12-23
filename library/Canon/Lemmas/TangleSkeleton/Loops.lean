/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TangleSkeleton.CircleLink
import Canon.Lemmas.TangleSkeleton.Circles

/-!
# A family of loops in the box: from a circle to a limaçon

For a real number `c` the curve `z ↦ (3 + Re (z + c z²), Im z / 2, 3 + Im (z + c z²))` on the unit
circle is an embedded closed curve in space whose picture in the `(x, z)`-plane is the limaçon
`z + c z²`, moved by `3 + 3i`. For `c = 0` the picture is a round circle; for `c = 1` it has an
inner loop and one double point, at the two points of the circle with real part `-1 / 2`; for
`c = 1 / 2` it has a cusp at `z = -1`. With `c = 2u / (1 + u²)` the curves form a smooth family
of tangles without arcs, `Tangle.limaconLoop u`, which joins the circle at `u = 0` to the limaçon
with a loop at `u = 1`.

## Main definitions

* `Tangle.limaconLoop`: the family of tangles.

## Main statements

* `Tangle.deriv_limaconLoop_circ`: the velocity at the point `x + y i` is
  `(-y - 4cxy, x / 2, x + 2c (x² - y²))`.
* `Tangle.limaconLoop_generic`: for `u = 0` and `u = 1` the velocity has a nonzero picture
  everywhere and the only points with a common picture are the two points of the double point of
  the limaçon, where the picture crosses itself transversally.
* `Tangle.limaconLoop_planeVelocity`: the picture of the velocity is `i e^{it} + 2c i e^{2it}`.
-/

open Set
open scoped ContDiff

noncomputable section

namespace Tangle

/-! ### The coefficient -/

/-- The coefficient `2u / (1 + u²)` of the loop with parameter `u`. -/
def limaconCoeff (u : ℝ) : ℝ := 2 * u / (1 + u ^ 2)

/-- The coefficient of the loop with the parameter `0` is `0`. -/
theorem limaconCoeff_zero : limaconCoeff 0 = 0 := by simp [limaconCoeff]

/-- The coefficient of the loop with the parameter `1` is `1`. -/
theorem limaconCoeff_one : limaconCoeff 1 = 1 := by norm_num [limaconCoeff]

/-- For `u = 2 - √3` the coefficient is `1 / 2`, the value at which the picture has a cusp. -/
theorem limaconCoeff_two_sub_sqrt_three : limaconCoeff (2 - √3) = 1 / 2 := by
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [limaconCoeff, div_eq_iff (by positivity)]
  linear_combination (-1 / 2 : ℝ) * h3

/-- The coefficient `limaconCoeff u` is at most `1` in absolute value. -/
theorem abs_limaconCoeff_le_one (u : ℝ) : |limaconCoeff u| ≤ 1 := by
  rw [limaconCoeff, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 + u ^ 2),
    div_le_one (by positivity), abs_le]
  constructor <;> nlinarith [sq_nonneg (u - 1), sq_nonneg (u + 1)]

/-- The coefficient `limaconCoeff u` is a smooth function of `u`. -/
theorem contDiff_limaconCoeff : ContDiff ℝ ∞ limaconCoeff :=
  (contDiff_const.mul contDiff_id).div (contDiff_const.add (contDiff_id.pow 2)) fun u => by
    positivity

/-! ### The curve -/

/-- The point of the loop with coefficient `c` at the point `x + y i` of the circle. -/
def limaconPoint (c x y : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[3 + x + c * (x ^ 2 - y ^ 2), y / 2, 3 + y + c * (2 * x * y)]

/-- The velocity of the loop with coefficient `c` at the point `x + y i` of the circle. -/
def limaconVelocity (c x y : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-y - 4 * c * x * y, x / 2, x + 2 * c * (x ^ 2 - y ^ 2)]

/-- The curve `t ↦ limaconPoint c (cos t) (sin t)` has the velocity `limaconVelocity c (cos t) (sin
t)` at `t`. -/
theorem hasDerivAt_limaconPoint (c t : ℝ) :
    HasDerivAt (fun t => limaconPoint c (Real.cos t) (Real.sin t))
      (limaconVelocity c (Real.cos t) (Real.sin t)) t := by
  have hx := Real.hasDerivAt_cos t
  have hy := Real.hasDerivAt_sin t
  have h0 : HasDerivAt (fun t => 3 + Real.cos t + c * (Real.cos t ^ 2 - Real.sin t ^ 2))
      (-Real.sin t - 4 * c * Real.cos t * Real.sin t) t := by
    refine ((hx.const_add 3).fun_add (((hx.fun_pow 2).fun_sub (hy.fun_pow 2)).const_mul
      c)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  have h1 : HasDerivAt (fun t => Real.sin t / 2) (Real.cos t / 2) t := hy.div_const 2
  have h2 : HasDerivAt (fun t => 3 + Real.sin t + c * (2 * Real.cos t * Real.sin t))
      (Real.cos t + 2 * c * (Real.cos t ^ 2 - Real.sin t ^ 2)) t := by
    refine ((hy.const_add 3).fun_add (((hx.const_mul 2).fun_mul hy).const_mul c)).congr_deriv ?_
    ring
  exact EuclideanSurface.hasDerivAt_vec3 h0 h1 h2

/-- The point `limaconPoint (limaconCoeff u) (cos t) (sin t)` is a smooth function of the pair `(u,
t)`. -/
theorem contDiff_limaconPoint :
    ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      limaconPoint (limaconCoeff p.1) (Real.cos p.2) (Real.sin p.2) := by
  have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => limaconCoeff p.1 :=
    contDiff_limaconCoeff.comp contDiff_fst
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp only [limaconPoint, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, PiLp.toLp_apply] <;> fun_prop

/-- The curve `t ↦ limaconPoint c (cos t) (sin t)` is smooth. -/
theorem contDiff_limaconPoint_curve (c : ℝ) :
    ContDiff ℝ ∞ fun t : ℝ => limaconPoint c (Real.cos t) (Real.sin t) := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp only [limaconPoint, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, PiLp.toLp_apply] <;> fun_prop

/-- The velocity `limaconVelocity c x y` is nonzero at every point `x + y i` of the unit circle. -/
theorem limaconVelocity_ne_zero (c : ℝ) {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    limaconVelocity c x y ≠ 0 := by
  intro h0
  have h1 : x / 2 = 0 := congrArg (· 1) h0
  have h2 : -y - 4 * c * x * y = 0 := congrArg (· 0) h0
  have hx : x = 0 := by linarith
  rw [hx] at h h2
  nlinarith

/-- Two points `x + y i` and `x' + y' i` of the unit circle with the same point `limaconPoint c` are
equal. -/
theorem limaconPoint_injective (c : ℝ) {x y x' y' : ℝ} (h : x ^ 2 + y ^ 2 = 1)
    (h' : x' ^ 2 + y' ^ 2 = 1) (e : limaconPoint c x y = limaconPoint c x' y') :
    x = x' ∧ y = y' := by
  have e0 : 3 + x + c * (x ^ 2 - y ^ 2) = 3 + x' + c * (x' ^ 2 - y' ^ 2) := congrArg (· 0) e
  have e1 : y / 2 = y' / 2 := congrArg (· 1) e
  have hy : y = y' := by linarith
  subst hy
  have hx : x ^ 2 = x' ^ 2 := by linarith
  rw [hx] at e0
  exact ⟨by linarith, rfl⟩

/-- For `|c| ≤ 1` and `x + y i` on the unit circle the point `limaconPoint c x y` lies in the open
box of width `6` and height `6`. -/
theorem limaconPoint_mem {c : ℝ} (hc : |c| ≤ 1) {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    limaconPoint c x y ∈ tangleBoxInterior 6 6 := by
  have hx : |x| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
  have hy : |y| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
  have h1 : |c * (x ^ 2 - y ^ 2)| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ hc (abs_nonneg _) (abs_le.2 ⟨by nlinarith, by nlinarith⟩)
  have h2 : |c * (2 * x * y)| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ hc (abs_nonneg _)
      (abs_le.2 ⟨by nlinarith [sq_nonneg (x + y)], by nlinarith [sq_nonneg (x - y)]⟩)
  rw [abs_le] at hx hy h1 h2
  simp only [tangleBoxInterior, limaconPoint, mem_ofPred_eq, mem_Ioo, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [hx.1, hx.2, hy.1, hy.2, h1.1, h1.2, h2.1, h2.2]

/-- The squares of the real part and of the imaginary part of a point of the unit circle add up to
`1`. -/
theorem re_sq_add_im_sq (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  have h := Circle.normSq_coe z
  rw [Complex.normSq_apply] at h
  linarith

/-- The real part of `Circle.exp t` is `Real.cos t`. -/
theorem coe_exp_re (t : ℝ) : ((Circle.exp t : Circle) : ℂ).re = Real.cos t := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

/-- The imaginary part of `Circle.exp t` is `Real.sin t`. -/
theorem coe_exp_im (t : ℝ) : ((Circle.exp t : Circle) : ℂ).im = Real.sin t := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

/-! ### The tangles -/

/-- The loop `z ↦ (3 + Re (z + c z²), Im z / 2, 3 + Im (z + c z²))` with `c = 2u / (1 + u²)` as
a tangle without arcs in the box of width `6` and height `6`: a round circle for `u = 0` and a
limaçon with an inner loop for `u = 1`. -/
def limaconLoop (u : ℝ) : Tangle (TangleSkeleton.ofCircles 1) where
  width := 6
  height := 6
  width_pos := by norm_num
  height_pos := by norm_num
  circ _ z := limaconPoint (limaconCoeff u) (z : ℂ).re (z : ℂ).im
  arc j := j.elim0
  circ_contDiff _ := by
    simp only [coe_exp_re, coe_exp_im]
    exact contDiff_limaconPoint_curve (limaconCoeff u)
  arc_contDiff j := j.elim0
  circ_deriv_ne_zero _ t := by
    simp only [coe_exp_re, coe_exp_im]
    rw [(hasDerivAt_limaconPoint (limaconCoeff u) t).deriv]
    exact limaconVelocity_ne_zero _ (Real.cos_sq_add_sin_sq t)
  arc_deriv_ne_zero j := j.elim0
  injective := by
    rintro (⟨i, z⟩ | ⟨j, _⟩) (⟨i', z'⟩ | ⟨j', _⟩) h
    · obtain rfl : i = i' := Subsingleton.elim (α := Fin 1) i i'
      obtain ⟨hx, hy⟩ := limaconPoint_injective _ (re_sq_add_im_sq z) (re_sq_add_im_sq z') h
      rw [Circle.ext (Complex.ext hx hy)]
    · exact j'.elim0
    · exact j.elim0
    · exact j.elim0
  topX k := k.elim0
  bottomX k := k.elim0
  topX_strictMono a := a.elim0
  bottomX_strictMono a := a.elim0
  topX_mem k := k.elim0
  bottomX_mem k := k.elim0
  arc_end j := j.elim0
  circ_mem _ z := limaconPoint_mem (abs_limaconCoeff_le_one u) (re_sq_add_im_sq z)
  arc_mem j := j.elim0

/-- The circle of the tangle `limaconLoop u` at the point `z` is `limaconPoint (limaconCoeff u)` at
the real part and the imaginary part of `z`. -/
theorem limaconLoop_circ (u : ℝ) (i : Fin (TangleSkeleton.ofCircles 1).circles) (z : Circle) :
    (limaconLoop u).circ i z = limaconPoint (limaconCoeff u) (z : ℂ).re (z : ℂ).im :=
  rfl

/-- The circle of the tangle `limaconLoop u` at the point `Circle.exp t` is `limaconPoint
(limaconCoeff u) (cos t) (sin t)`. -/
theorem limaconLoop_circ_exp (u : ℝ) (i : Fin (TangleSkeleton.ofCircles 1).circles) (t : ℝ) :
    (limaconLoop u).circ i (Circle.exp t) =
      limaconPoint (limaconCoeff u) (Real.cos t) (Real.sin t) := by
  rw [limaconLoop_circ, coe_exp_re, coe_exp_im]

/-- The loops form a smooth family. -/
theorem contDiff_limaconLoop_circ (i : Fin (TangleSkeleton.ofCircles 1).circles) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => (limaconLoop p.1).circ i (Circle.exp p.2) := by
  simp only [limaconLoop_circ_exp]
  exact contDiff_limaconPoint

/-- The velocity of the loop at its point `x + y i`, for the parameter `t ↦ z e^{it}`, is
`(-y - 4cxy, x / 2, x + 2c (x² - y²))`. -/
theorem deriv_limaconLoop_circ (u : ℝ) (i : Fin (TangleSkeleton.ofCircles 1).circles) (z : Circle) :
    deriv (fun t : ℝ => (limaconLoop u).circ i (z * Circle.exp t)) 0 =
      limaconVelocity (limaconCoeff u) (z : ℂ).re (z : ℂ).im := by
  obtain ⟨θ, rfl⟩ : ∃ θ : ℝ, Circle.exp θ = z := ⟨Complex.arg z, Circle.exp_arg z⟩
  rw [deriv_circ_mul_exp, funext (limaconLoop_circ_exp u i),
    (hasDerivAt_limaconPoint _ θ).deriv, coe_exp_re, coe_exp_im]

/-! ### The pictures for `u = 0` and `u = 1` -/

/-- Two points of the circle with the same picture on the loop with coefficient `0` or `1` are
equal, or the coefficient is `1` and they are the two points with real part `-1 / 2`. -/
theorem limacon_picture_eq {c : ℝ} (hc : c = 0 ∨ c = 1) {x y x' y' : ℝ} (h : x ^ 2 + y ^ 2 = 1)
    (h' : x' ^ 2 + y' ^ 2 = 1)
    (e0 : 3 + x + c * (x ^ 2 - y ^ 2) = 3 + x' + c * (x' ^ 2 - y' ^ 2))
    (e2 : 3 + y + c * (2 * x * y) = 3 + y' + c * (2 * x' * y')) :
    (x = x' ∧ y = y') ∨ (c = 1 ∧ x = -1 / 2 ∧ x' = -1 / 2 ∧ y' = -y) := by
  rcases hc with rfl | rfl
  · left
    constructor <;> linarith
  · have k1 : (x - x') * (1 + x + x') - (y - y') * (y + y') = 0 := by linear_combination e0
    have k2 : (x - x') * (y + y') + (y - y') * (1 + x + x') = 0 := by linear_combination e2
    have k : ((x - x') ^ 2 + (y - y') ^ 2) * ((1 + x + x') ^ 2 + (y + y') ^ 2) = 0 := by
      linear_combination ((x - x') * (1 + x + x') - (y - y') * (y + y')) * k1 +
        ((x - x') * (y + y') + (y - y') * (1 + x + x')) * k2
    rcases mul_eq_zero.1 k with k | k
    · obtain ⟨ka, kb⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 k
      exact .inl ⟨sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ka),
        sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 kb)⟩
    · obtain ⟨ka, kb⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 k
      have hs : 1 + x + x' = 0 := pow_eq_zero_iff two_ne_zero |>.1 ka
      have ht : y + y' = 0 := pow_eq_zero_iff two_ne_zero |>.1 kb
      obtain rfl : x' = -1 - x := by linarith
      obtain rfl : y' = -y := by linarith
      have hx : x = -1 / 2 := by linear_combination (1 / 2 : ℝ) * h' - (1 / 2 : ℝ) * h
      exact .inr ⟨rfl, hx, by linarith, rfl⟩

/-- The circle `limaconLoop 0` and the limaçon with a loop `limaconLoop 1` have generic pictures
in the `(x, z)`-plane: the picture of the velocity vanishes nowhere, no three points have a
common picture, and at two points with a common picture the pictures of the velocities are
independent. The statement is made for any maps `v` and `pr` which are given on the points of
the loop by the velocity and by the coordinates `x` and `z`. -/
theorem limaconLoop_generic {u : ℝ} (hu : u = 0 ∨ u = 1)
    {v : (TangleSkeleton.ofCircles 1).Point → EuclideanSpace ℝ (Fin 3)}
    {pr : (TangleSkeleton.ofCircles 1).Point → ℝ × ℝ}
    (hv : ∀ i z, v (.inl (i, z)) =
      deriv (fun t : ℝ => (limaconLoop u).circ i (z * Circle.exp t)) 0)
    (hpr : ∀ p, pr p = ((limaconLoop u).toFun p 0, (limaconLoop u).toFun p 2)) :
    (∀ p, (v p 0, v p 2) ≠ 0) ∧
      (∀ p q r, pr p = pr q → pr p = pr r → p = q ∨ p = r ∨ q = r) ∧
      ∀ p q, p ≠ q → pr p = pr q → v p 0 * v q 2 - v p 2 * v q 0 ≠ 0 := by
  have hc : limaconCoeff u = 0 ∨ limaconCoeff u = 1 := by
    rcases hu with rfl | rfl
    · exact .inl limaconCoeff_zero
    · exact .inr limaconCoeff_one
  have hv0 : ∀ i z, v (.inl (i, z)) 0 =
      -(z : ℂ).im - 4 * limaconCoeff u * (z : ℂ).re * (z : ℂ).im := by
    intro i z
    rw [hv, deriv_limaconLoop_circ]
    rfl
  have hv2 : ∀ i z, v (.inl (i, z)) 2 =
      (z : ℂ).re + 2 * limaconCoeff u * ((z : ℂ).re ^ 2 - (z : ℂ).im ^ 2) := by
    intro i z
    rw [hv, deriv_limaconLoop_circ]
    rfl
  have hp : ∀ i z, pr (.inl (i, z)) =
      (3 + (z : ℂ).re + limaconCoeff u * ((z : ℂ).re ^ 2 - (z : ℂ).im ^ 2),
        3 + (z : ℂ).im + limaconCoeff u * (2 * (z : ℂ).re * (z : ℂ).im)) := by
    intro i z
    rw [hpr]
    rfl
  have key : ∀ (i i' : Fin (TangleSkeleton.ofCircles 1).circles) (z z' : Circle),
      pr (.inl (i, z)) = pr (.inl (i', z')) →
      (Sum.inl (i, z) : (TangleSkeleton.ofCircles 1).Point) = .inl (i', z') ∨
        (limaconCoeff u = 1 ∧ (z : ℂ).re = -1 / 2 ∧ (z' : ℂ).re = -1 / 2 ∧
          (z' : ℂ).im = -(z : ℂ).im) := by
    intro i i' z z' h
    rw [hp, hp] at h
    rcases limacon_picture_eq hc (re_sq_add_im_sq z) (re_sq_add_im_sq z') (congrArg Prod.fst h)
      (congrArg Prod.snd h) with ⟨hx, hy⟩ | h
    · left
      rw [Subsingleton.elim (α := Fin 1) i i', Circle.ext (Complex.ext hx hy)]
    · exact .inr h
  refine ⟨?_, ?_, ?_⟩
  · rintro (⟨i, z⟩ | ⟨j, _⟩) h
    · have h0 : v (.inl (i, z)) 0 = 0 := congrArg Prod.fst h
      have h2 : v (.inl (i, z)) 2 = 0 := congrArg Prod.snd h
      rw [hv0] at h0
      rw [hv2] at h2
      have hz := re_sq_add_im_sq z
      rcases hc with hc | hc <;> rw [hc] at h0 h2
      · nlinarith
      · have h3 : (z : ℂ).im * (1 + 4 * (z : ℂ).re) = 0 := by linarith
        rcases mul_eq_zero.1 h3 with hy | hx
        · rw [hy] at hz h2
          nlinarith
        · have hx' : (z : ℂ).re = -1 / 4 := by linarith
          rw [hx'] at hz h2
          nlinarith
    · exact j.elim0
  · rintro (⟨i, z⟩ | ⟨j, _⟩) (⟨i', z'⟩ | ⟨j', _⟩) (⟨i'', z''⟩ | ⟨j'', _⟩) h1 h2 <;>
      first | exact j.elim0 | exact j'.elim0 | exact j''.elim0 | skip
    rcases key i i' z z' h1 with e | ⟨-, -, hx', hy'⟩
    · exact .inl e
    · rcases key i i'' z z'' h2 with e | ⟨-, -, hx'', hy''⟩
      · exact .inr (.inl e)
      · right
        right
        rw [Subsingleton.elim (α := Fin 1) i' i'',
          Circle.ext (Complex.ext (hx'.trans hx''.symm) (hy'.trans hy''.symm))]
  · rintro (⟨i, z⟩ | ⟨j, _⟩) (⟨i', z'⟩ | ⟨j', _⟩) hne h <;>
      first | exact j.elim0 | exact j'.elim0 | skip
    rcases key i i' z z' h with e | ⟨hc1, hx, hx', hy'⟩
    · exact absurd e hne
    · have hz := re_sq_add_im_sq z
      rw [hx] at hz
      have hy : (z : ℂ).im ≠ 0 := by
        intro hy
        rw [hy] at hz
        norm_num at hz
      rw [hv0, hv2, hv0, hv2, hc1, hx, hx', hy']
      intro h0
      have h3 : (z : ℂ).im ^ 3 = 0 := by linear_combination (-1 / 4 : ℝ) * h0
      exact hy (pow_eq_zero_iff (by norm_num) |>.1 h3)

/-- The picture of the velocity of the loop at the point `e^{it}`, read as a complex number, is
`i e^{it} + 2c i e^{2it}`. -/
theorem limaconLoop_planeVelocity (u : ℝ) (i : Fin (TangleSkeleton.ofCircles 1).circles)
    (t : ℝ) :
    (⟨deriv (fun s : ℝ => (limaconLoop u).circ i (Circle.exp t * Circle.exp s)) 0 0,
      deriv (fun s : ℝ => (limaconLoop u).circ i (Circle.exp t * Circle.exp s)) 0 2⟩ : ℂ) =
      Complex.I * Complex.exp (t * Complex.I) +
        2 * limaconCoeff u * Complex.I * Complex.exp (2 * t * Complex.I) := by
  have h2 : (2 * (t : ℂ) * Complex.I) = ((2 * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have hs := Real.sin_sq_add_cos_sq t
  rw [deriv_limaconLoop_circ, coe_exp_re, coe_exp_im, h2]
  apply Complex.ext
  · simp only [limaconVelocity, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, Complex.mul_im,
      Real.sin_two_mul, Real.cos_two_mul]
    simp
    ring
  · simp only [limaconVelocity, Complex.add_im, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, Complex.mul_im,
      Real.sin_two_mul, Real.cos_two_mul]
    simp
    exact .inl (by linarith)

end Tangle
