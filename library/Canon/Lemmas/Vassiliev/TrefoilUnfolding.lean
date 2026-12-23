/-
Part of the Canon library: the trefoil as a resolution of a knot with two double points.
-/
import Canon.Lemmas.Knot.SingularLink
import Canon.Lemmas.Knot.SingularCurves
import Canon.Lemmas.Knot.StandardCurves
import Canon.Lemmas.Knot.OneBridge
import Canon.Lemmas.Vassiliev.Curve
import Canon.Lemmas.ChordDiagram.TwoChords
import Canon.Vassiliev.Symbol
import Canon.Knot.Standard
import Canon.Lemmas.Vassiliev.Cube

/-!
# The trefoil from a knot with two double points

A closed curve that winds twice around the vertical axis is written as
`t ↦ ((2 + R t) cos 2t, (2 + R t) sin 2t, Z t)`. The curves of this file have
`R + i Z = e ^ (i t) (A cos 2t + i g)`, where `A = (1 + a b) / 2` and
`g = ((a - b) + (a + b) sin 2t) / 2`; the two passages over one direction are the opposite points
`± (R + i Z)` of the normal plane, so that the curve meets itself only where `A cos 2t = g = 0`.

* For `a = b = 1` the curve is `Knot.leftTrefoil`.
* For `a = b = 0` it has two transverse double points, at the directions `π / 2` and `3π / 2`,
  and its chord diagram consists of two crossing chords.
* For `a = 0` the two strands move apart at the first double point, in the direction fixed by the
  sign of `b`, and likewise for `b = 0`.
* For `(a, b) = (-1, -1)`, `(1, -1)` and `(-1, 1)` the curve is a trivial knot, by
  `Knot.OneBridge.isotopic_unknot_of_arcs`.

Hence the family `trefoilUnfolding`, bent so that the parameter `1` is the positive crossing,
unfolds the singular knot `trefoilUnfoldSingular`, and its positive resolution consists of the left
trefoil and three trivial knots. The main result, `Vassiliev.apply_leftTrefoil_sub_apply_unknot`,
reads the symbol of a knot invariant at two crossing chords as the difference of its values at
the left trefoil and at the trivial knot.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Vassiliev

open Knot Knot.MarkedSingularLink

/-! ### The bend -/

/-- The function `x ↦ -2x / (1 + x²)`: it vanishes at `0` only, takes the values `-1` at `1` and
`1` at `-1`, and stays between `-1` and `1`. -/
def trefoilUnfoldBend (x : ℝ) : ℝ := -(2 * x) / (1 + x ^ 2)

/-- The bend vanishes at `0`. -/
theorem trefoilUnfoldBend_zero : trefoilUnfoldBend 0 = 0 := by simp [trefoilUnfoldBend]

/-- The bend takes the value `-1` at `1`. -/
theorem trefoilUnfoldBend_one : trefoilUnfoldBend 1 = -1 := by norm_num [trefoilUnfoldBend]

/-- The bend takes the value `1` at `-1`. -/
theorem trefoilUnfoldBend_neg_one : trefoilUnfoldBend (-1) = 1 := by norm_num [trefoilUnfoldBend]

/-- The bend vanishes at the origin only. -/
theorem trefoilUnfoldBend_eq_zero_iff {x : ℝ} : trefoilUnfoldBend x = 0 ↔ x = 0 := by
  have h : (1 + x ^ 2) ≠ 0 := by positivity
  unfold trefoilUnfoldBend
  rw [div_eq_zero_iff]
  constructor
  · rintro (h1 | h1)
    · linarith
    · exact absurd h1 h
  · rintro rfl
    left
    ring

/-- The bend takes its values between `-1` and `1`. -/
theorem trefoilUnfoldBend_sq_le_one (x : ℝ) : trefoilUnfoldBend x ^ 2 ≤ 1 := by
  have h : 0 < 1 + x ^ 2 := by positivity
  unfold trefoilUnfoldBend
  rw [div_pow, div_le_one (by positivity)]
  nlinarith [sq_nonneg (1 - x ^ 2)]

/-- The bend is smooth. -/
theorem contDiff_trefoilUnfoldBend : ContDiff ℝ ∞ trefoilUnfoldBend := by
  unfold trefoilUnfoldBend
  refine ContDiff.div ?_ ?_ fun x => ?_
  · exact (contDiff_const.mul contDiff_id).neg
  · exact contDiff_const.add (contDiff_id.pow 2)
  · positivity

/-- The derivative of the bend at the origin is `-2`. -/
theorem hasDerivAt_trefoilUnfoldBend_zero : HasDerivAt trefoilUnfoldBend (-2) 0 := by
  have h1 : HasDerivAt (fun x : ℝ => -(2 * x)) (-(2 * 1)) 0 := ((hasDerivAt_id 0).const_mul 2).neg
  have h2 : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * 0 ^ 1 * 1) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).pow 2).const_add 1
    simpa using this
  have h3 : HasDerivAt (fun x : ℝ => -(2 * x) / (1 + x ^ 2)) _ 0 := h1.div h2 (by norm_num)
  exact h3.congr_deriv (by norm_num)

/-! ### The curves -/

/-- The first coordinate of the point `e ^ (i t) (A cos 2t + i g)` of the plane, where
`A = (1 + a b) / 2` and `g = ((a - b) + (a + b) sin 2t) / 2`. -/
def trefoilUnfoldRadial (a b t : ℝ) : ℝ :=
  (1 + a * b) / 2 * (Real.cos t * Real.cos (2 * t)) -
    ((a - b) + (a + b) * Real.sin (2 * t)) / 2 * Real.sin t

/-- The second coordinate of the point `e ^ (i t) (A cos 2t + i g)` of the plane, where
`A = (1 + a b) / 2` and `g = ((a - b) + (a + b) sin 2t) / 2`. -/
def trefoilUnfoldHeight (a b t : ℝ) : ℝ :=
  (1 + a * b) / 2 * (Real.sin t * Real.cos (2 * t)) +
    ((a - b) + (a + b) * Real.sin (2 * t)) / 2 * Real.cos t

/-- The closed curve `t ↦ ((2 + R) cos 2t, (2 + R) sin 2t, Z)` with `R + i Z =
e ^ (i t) (A cos 2t + i g)`: it runs twice around the vertical axis, and its two passages over
the same direction are the opposite points `± (R + i Z)` of the plane normal to the circle of
radius `2`. For `a = b = 1` it is the trefoil curve. -/
def trefoilUnfoldCurve (a b t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(2 + trefoilUnfoldRadial a b t) * Real.cos (2 * t),
    (2 + trefoilUnfoldRadial a b t) * Real.sin (2 * t), trefoilUnfoldHeight a b t]

/-- The first coordinate of a point of the curve. -/
theorem trefoilUnfoldCurve_apply_zero (a b t : ℝ) :
    trefoilUnfoldCurve a b t 0 = (2 + trefoilUnfoldRadial a b t) * Real.cos (2 * t) := rfl

/-- The second coordinate of a point of the curve. -/
theorem trefoilUnfoldCurve_apply_one (a b t : ℝ) :
    trefoilUnfoldCurve a b t 1 = (2 + trefoilUnfoldRadial a b t) * Real.sin (2 * t) := rfl

/-- The third coordinate of a point of the curve. -/
theorem trefoilUnfoldCurve_apply_two (a b t : ℝ) :
    trefoilUnfoldCurve a b t 2 = trefoilUnfoldHeight a b t := rfl

/-- The two coordinates `R`, `Z` turned back by the angle `t`: the first is `A cos 2t`. -/
theorem cos_mul_trefoilUnfoldRadial_add_sin_mul (a b t : ℝ) :
    Real.cos t * trefoilUnfoldRadial a b t + Real.sin t * trefoilUnfoldHeight a b t =
      (1 + a * b) / 2 * Real.cos (2 * t) := by
  unfold trefoilUnfoldRadial trefoilUnfoldHeight
  linear_combination ((1 + a * b) / 2 * Real.cos (2 * t)) * Real.sin_sq_add_cos_sq t

/-- The two coordinates `R`, `Z` turned back by the angle `t`: the second is `g`. -/
theorem cos_mul_trefoilUnfoldHeight_sub_sin_mul (a b t : ℝ) :
    Real.cos t * trefoilUnfoldHeight a b t - Real.sin t * trefoilUnfoldRadial a b t =
      ((a - b) + (a + b) * Real.sin (2 * t)) / 2 := by
  unfold trefoilUnfoldRadial trefoilUnfoldHeight
  linear_combination (((a - b) + (a + b) * Real.sin (2 * t)) / 2) * Real.sin_sq_add_cos_sq t

/-- For `a`, `b` between `-1` and `1` the curve stays away from the vertical axis. -/
theorem two_add_trefoilUnfoldRadial_pos {a b : ℝ} (ha : a ^ 2 ≤ 1) (hb : b ^ 2 ≤ 1) (t : ℝ) :
    0 < 2 + trefoilUnfoldRadial a b t := by
  have h1 := cos_mul_trefoilUnfoldRadial_add_sin_mul a b t
  have h2 := cos_mul_trefoilUnfoldHeight_sub_sin_mul a b t
  have hcs := Real.sin_sq_add_cos_sq t
  have hcs2 := Real.sin_sq_add_cos_sq (2 * t)
  have ha1 : -1 ≤ a ∧ a ≤ 1 := abs_le.1 (by rwa [← sq_le_one_iff_abs_le_one])
  have hb1 : -1 ≤ b ∧ b ≤ 1 := abs_le.1 (by rwa [← sq_le_one_iff_abs_le_one])
  have hs1 : -1 ≤ Real.sin (2 * t) := Real.neg_one_le_sin _
  have hs2 : Real.sin (2 * t) ≤ 1 := Real.sin_le_one _
  set R := trefoilUnfoldRadial a b t
  set Z := trefoilUnfoldHeight a b t
  set g := ((a - b) + (a + b) * Real.sin (2 * t)) / 2 with hg
  set A := (1 + a * b) / 2 with hA
  have hsum : R ^ 2 + Z ^ 2 = (A * Real.cos (2 * t)) ^ 2 + g ^ 2 := by
    rw [← h1, ← h2]
    linear_combination (-(R ^ 2) - Z ^ 2) * hcs
  have hA0 : 0 ≤ A := by rw [hA]; nlinarith
  have hA1 : A ≤ 1 := by rw [hA]; nlinarith
  have hg1 : g ≤ 1 := by
    rw [hg]
    nlinarith [mul_nonneg (sub_nonneg.2 ha1.2) (by linarith : (0 : ℝ) ≤ 1 + Real.sin (2 * t)),
      mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + b) (by linarith : (0 : ℝ) ≤ 1 - Real.sin (2 * t))]
  have hg0 : -1 ≤ g := by
    rw [hg]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + a)
        (by linarith : (0 : ℝ) ≤ 1 + Real.sin (2 * t)),
      mul_nonneg (sub_nonneg.2 hb1.2) (by linarith : (0 : ℝ) ≤ 1 - Real.sin (2 * t))]
  have hc2 : Real.cos (2 * t) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (Real.sin (2 * t))]
  have hA2 : (A * Real.cos (2 * t)) ^ 2 ≤ 1 := by
    rw [mul_pow]
    nlinarith [sq_nonneg (Real.cos (2 * t)), mul_nonneg hA0 hA0]
  have hg2 : g ^ 2 ≤ 1 := by nlinarith
  nlinarith [sq_nonneg Z, sq_nonneg (R + 2)]

/-! ### Derivatives along the curves -/

/-- The derivative of `R` along the curve. -/
def trefoilUnfoldRadialDeriv (a b t : ℝ) : ℝ :=
  (1 + a * b) / 2 * (-(Real.sin t * Real.cos (2 * t)) - 2 * (Real.cos t * Real.sin (2 * t))) -
    (a + b) * Real.cos (2 * t) * Real.sin t -
    ((a - b) + (a + b) * Real.sin (2 * t)) / 2 * Real.cos t

/-- The derivative of `Z` along the curve. -/
def trefoilUnfoldHeightDeriv (a b t : ℝ) : ℝ :=
  (1 + a * b) / 2 * (Real.cos t * Real.cos (2 * t) - 2 * (Real.sin t * Real.sin (2 * t))) +
    (a + b) * Real.cos (2 * t) * Real.cos t -
    ((a - b) + (a + b) * Real.sin (2 * t)) / 2 * Real.sin t

/-- The derivative of the first coordinate `R` in the normal plane. -/
theorem hasDerivAt_trefoilUnfoldRadial (a b t : ℝ) :
    HasDerivAt (trefoilUnfoldRadial a b) (trefoilUnfoldRadialDeriv a b t) t := by
  have h1 : HasDerivAt (fun s : ℝ => Real.cos s * Real.cos (2 * s)) _ t :=
    (Real.hasDerivAt_cos t).mul (hasDerivAt_cos_mul 2 t)
  have h2 : HasDerivAt (fun s : ℝ => ((a - b) + (a + b) * Real.sin (2 * s)) / 2) _ t :=
    (((hasDerivAt_sin_mul 2 t).const_mul (a + b)).const_add (a - b)).div_const 2
  have h3 : HasDerivAt (trefoilUnfoldRadial a b) _ t :=
    (h1.const_mul ((1 + a * b) / 2)).sub (h2.mul (Real.hasDerivAt_sin t))
  refine h3.congr_deriv ?_
  unfold trefoilUnfoldRadialDeriv
  ring

/-- The derivative of the second coordinate `Z` in the normal plane. -/
theorem hasDerivAt_trefoilUnfoldHeight (a b t : ℝ) :
    HasDerivAt (trefoilUnfoldHeight a b) (trefoilUnfoldHeightDeriv a b t) t := by
  have h1 : HasDerivAt (fun s : ℝ => Real.sin s * Real.cos (2 * s)) _ t :=
    (Real.hasDerivAt_sin t).mul (hasDerivAt_cos_mul 2 t)
  have h2 : HasDerivAt (fun s : ℝ => ((a - b) + (a + b) * Real.sin (2 * s)) / 2) _ t :=
    (((hasDerivAt_sin_mul 2 t).const_mul (a + b)).const_add (a - b)).div_const 2
  have h3 : HasDerivAt (trefoilUnfoldHeight a b) _ t :=
    (h1.const_mul ((1 + a * b) / 2)).add (h2.mul (Real.hasDerivAt_cos t))
  refine h3.congr_deriv ?_
  unfold trefoilUnfoldHeightDeriv
  ring

/-- The velocity of the curve. -/
theorem hasDerivAt_trefoilUnfoldCurve (a b t : ℝ) : HasDerivAt (trefoilUnfoldCurve a b)
    (!₂[trefoilUnfoldRadialDeriv a b t * Real.cos (2 * t) +
          (2 + trefoilUnfoldRadial a b t) * (-(2 * Real.sin (2 * t))),
        trefoilUnfoldRadialDeriv a b t * Real.sin (2 * t) +
          (2 + trefoilUnfoldRadial a b t) * (2 * Real.cos (2 * t)),
        trefoilUnfoldHeightDeriv a b t] : EuclideanSpace ℝ (Fin 3)) t := by
  rw [hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · exact ((hasDerivAt_trefoilUnfoldRadial a b t).const_add 2).mul (hasDerivAt_cos_mul 2 t)
  · exact ((hasDerivAt_trefoilUnfoldRadial a b t).const_add 2).mul (hasDerivAt_sin_mul 2 t)
  · exact hasDerivAt_trefoilUnfoldHeight a b t

/-- For `a`, `b` between `-1` and `1` the velocity of the curve vanishes nowhere: its horizontal
part turns around the axis at the speed `2 (2 + R) > 0`. -/
theorem deriv_trefoilUnfoldCurve_ne_zero {a b : ℝ} (ha : a ^ 2 ≤ 1) (hb : b ^ 2 ≤ 1) (t : ℝ) :
    deriv (trefoilUnfoldCurve a b) t ≠ 0 := by
  rw [(hasDerivAt_trefoilUnfoldCurve a b t).deriv]
  intro h
  have h0 : trefoilUnfoldRadialDeriv a b t * Real.cos (2 * t) +
      (2 + trefoilUnfoldRadial a b t) * (-(2 * Real.sin (2 * t))) = 0 :=
    congrFun (congrArg WithLp.ofLp h) 0
  have h1 : trefoilUnfoldRadialDeriv a b t * Real.sin (2 * t) +
      (2 + trefoilUnfoldRadial a b t) * (2 * Real.cos (2 * t)) = 0 :=
    congrFun (congrArg WithLp.ofLp h) 1
  have hcs2 := Real.sin_sq_add_cos_sq (2 * t)
  have hpos := two_add_trefoilUnfoldRadial_pos ha hb t
  have key : 2 * (2 + trefoilUnfoldRadial a b t) = 0 := by
    linear_combination (-Real.sin (2 * t)) * h0 + Real.cos (2 * t) * h1 -
      (2 * (2 + trefoilUnfoldRadial a b t)) * hcs2
  linarith

/-- The curves depend smoothly on the two shape parameters and on the parameter of the curve
jointly. -/
theorem contDiff_trefoilUnfoldCurve_uncurry :
    ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => trefoilUnfoldCurve p.1 p.2.1 p.2.2 := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · show ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ =>
      (2 + trefoilUnfoldRadial p.1 p.2.1 p.2.2) * Real.cos (2 * p.2.2)
    unfold trefoilUnfoldRadial
    fun_prop
  · show ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ =>
      (2 + trefoilUnfoldRadial p.1 p.2.1 p.2.2) * Real.sin (2 * p.2.2)
    unfold trefoilUnfoldRadial
    fun_prop
  · show ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => trefoilUnfoldHeight p.1 p.2.1 p.2.2
    unfold trefoilUnfoldHeight
    fun_prop

/-- Each curve is smooth. -/
theorem contDiff_trefoilUnfoldCurve (a b : ℝ) : ContDiff ℝ ∞ (trefoilUnfoldCurve a b) :=
  contDiff_trefoilUnfoldCurve_uncurry.comp
    (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))

/-- Each curve has period `2π`. -/
theorem periodic_trefoilUnfoldCurve (a b : ℝ) :
    Function.Periodic (trefoilUnfoldCurve a b) (2 * Real.pi) := by
  intro t
  have h2 : 2 * (t + 2 * Real.pi) = 2 * t + (2 : ℕ) * (2 * Real.pi) := by push_cast; ring
  simp only [trefoilUnfoldCurve, trefoilUnfoldRadial, trefoilUnfoldHeight, h2,
    Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi, Real.cos_add_two_pi,
    Real.sin_add_two_pi]

/-! ### Coincidences -/

/-- Half a turn of the parameter changes the sign of `R`. -/
theorem trefoilUnfoldRadial_add_pi (a b t : ℝ) :
    trefoilUnfoldRadial a b (t + Real.pi) = -trefoilUnfoldRadial a b t := by
  have h2 : 2 * (t + Real.pi) = 2 * t + 2 * Real.pi := by ring
  simp only [trefoilUnfoldRadial, h2, Real.cos_add_pi, Real.sin_add_pi, Real.cos_add_two_pi,
    Real.sin_add_two_pi]
  ring

/-- Half a turn of the parameter changes the sign of `Z`. -/
theorem trefoilUnfoldHeight_add_pi (a b t : ℝ) :
    trefoilUnfoldHeight a b (t + Real.pi) = -trefoilUnfoldHeight a b t := by
  have h2 : 2 * (t + Real.pi) = 2 * t + 2 * Real.pi := by ring
  simp only [trefoilUnfoldHeight, h2, Real.cos_add_pi, Real.sin_add_pi, Real.cos_add_two_pi,
    Real.sin_add_two_pi]
  ring

/-- Whole turns of the parameter do not change `R`. -/
theorem trefoilUnfoldRadial_add_int_mul (a b t : ℝ) (m : ℤ) :
    trefoilUnfoldRadial a b (t + m * (2 * Real.pi)) = trefoilUnfoldRadial a b t := by
  have h2 : 2 * (t + m * (2 * Real.pi)) = 2 * t + (2 * m : ℤ) * (2 * Real.pi) := by
    push_cast; ring
  simp only [trefoilUnfoldRadial, h2, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- Whole turns of the parameter do not change `Z`. -/
theorem trefoilUnfoldHeight_add_int_mul (a b t : ℝ) (m : ℤ) :
    trefoilUnfoldHeight a b (t + m * (2 * Real.pi)) = trefoilUnfoldHeight a b t := by
  have h2 : 2 * (t + m * (2 * Real.pi)) = 2 * t + (2 * m : ℤ) * (2 * Real.pi) := by
    push_cast; ring
  simp only [trefoilUnfoldHeight, h2, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- Where `R` and `Z` both vanish the curve passes a second time half a turn later. -/
theorem trefoilUnfoldCurve_add_pi_of_eq_zero {a b t : ℝ} (hR : trefoilUnfoldRadial a b t = 0)
    (hZ : trefoilUnfoldHeight a b t = 0) :
    trefoilUnfoldCurve a b (t + Real.pi) = trefoilUnfoldCurve a b t := by
  have h2 : 2 * (t + Real.pi) = 2 * t + 2 * Real.pi := by ring
  unfold trefoilUnfoldCurve
  rw [trefoilUnfoldRadial_add_pi, trefoilUnfoldHeight_add_pi, hR, hZ, h2, Real.cos_add_two_pi,
    Real.sin_add_two_pi, neg_zero]

/-- For `a`, `b` between `-1` and `1`, the functions `R` and `Z` vanish together only where
`cos 2t = 0` and either `a = 0`, `sin 2t = 1` or `b = 0`, `sin 2t = -1`. -/
theorem eq_zero_of_trefoilUnfold_eq_zero {a b t : ℝ} (ha : a ^ 2 ≤ 1) (hb : b ^ 2 ≤ 1)
    (hR : trefoilUnfoldRadial a b t = 0) (hZ : trefoilUnfoldHeight a b t = 0) :
    (a = 0 ∧ Real.cos (2 * t) = 0 ∧ Real.sin (2 * t) = 1) ∨
      (b = 0 ∧ Real.cos (2 * t) = 0 ∧ Real.sin (2 * t) = -1) := by
  have h1 := cos_mul_trefoilUnfoldRadial_add_sin_mul a b t
  have h2 := cos_mul_trefoilUnfoldHeight_sub_sin_mul a b t
  rw [hR, hZ, mul_zero, mul_zero, add_zero] at h1
  rw [hR, hZ, mul_zero, mul_zero, sub_zero] at h2
  have hcs2 := Real.sin_sq_add_cos_sq (2 * t)
  have hc : Real.cos (2 * t) = 0 := by
    by_contra hne
    have hab : 1 + a * b = 0 := by
      rcases mul_eq_zero.1 h1.symm with h | h
      · linarith
      · exact absurd h hne
    have hsum : a + b = 0 := by
      have : (a + b) ^ 2 ≤ 0 := by nlinarith
      exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm this (sq_nonneg _))
    have hdiff : a - b = 0 := by
      have h3 : (a - b) + (a + b) * Real.sin (2 * t) = 0 := by linarith
      rw [hsum, zero_mul, add_zero] at h3
      exact h3
    have ha0 : a = 0 := by linarith
    rw [ha0] at hab
    norm_num at hab
  have hs : Real.sin (2 * t) = 1 ∨ Real.sin (2 * t) = -1 := by
    rw [hc] at hcs2
    have : (Real.sin (2 * t) - 1) * (Real.sin (2 * t) + 1) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h | h
    · left; linarith
    · right; linarith
  rcases hs with hs | hs
  · left
    rw [hs] at h2
    exact ⟨by linarith, hc, hs⟩
  · right
    rw [hs] at h2
    exact ⟨by linarith, hc, hs⟩

/-- Where `cos 2t = 0` and `sin 2t = 1`, the functions `R` and `Z` vanish for `a = 0`. -/
theorem trefoilUnfold_eq_zero_of_left {b t : ℝ} (hc : Real.cos (2 * t) = 0)
    (hs : Real.sin (2 * t) = 1) :
    trefoilUnfoldRadial 0 b t = 0 ∧ trefoilUnfoldHeight 0 b t = 0 := by
  unfold trefoilUnfoldRadial trefoilUnfoldHeight
  rw [hc, hs]
  constructor <;> ring

/-- Where `cos 2t = 0` and `sin 2t = -1`, the functions `R` and `Z` vanish for `b = 0`. -/
theorem trefoilUnfold_eq_zero_of_right {a t : ℝ} (hc : Real.cos (2 * t) = 0)
    (hs : Real.sin (2 * t) = -1) :
    trefoilUnfoldRadial a 0 t = 0 ∧ trefoilUnfoldHeight a 0 t = 0 := by
  unfold trefoilUnfoldRadial trefoilUnfoldHeight
  rw [hc, hs]
  constructor <;> ring

/-- For `a`, `b` between `-1` and `1`, two parameters with the same point on the curve differ by
whole turns, or by half a turn more at a common zero of `R` and `Z`. -/
theorem trefoilUnfoldCurve_eq_imp {a b s t : ℝ} (ha : a ^ 2 ≤ 1) (hb : b ^ 2 ≤ 1)
    (h : trefoilUnfoldCurve a b s = trefoilUnfoldCurve a b t) :
    (∃ k : ℤ, s - t = k * (2 * Real.pi)) ∨
      ((∃ k : ℤ, s - t = Real.pi + k * (2 * Real.pi)) ∧ trefoilUnfoldRadial a b t = 0 ∧
        trefoilUnfoldHeight a b t = 0) := by
  have h0 : (2 + trefoilUnfoldRadial a b s) * Real.cos (2 * s)
      = (2 + trefoilUnfoldRadial a b t) * Real.cos (2 * t) := congrFun (congrArg WithLp.ofLp h) 0
  have h1 : (2 + trefoilUnfoldRadial a b s) * Real.sin (2 * s)
      = (2 + trefoilUnfoldRadial a b t) * Real.sin (2 * t) := congrFun (congrArg WithLp.ofLp h) 1
  have h2 : trefoilUnfoldHeight a b s = trefoilUnfoldHeight a b t :=
    congrFun (congrArg WithLp.ofLp h) 2
  have hps := two_add_trefoilUnfoldRadial_pos ha hb s
  have hpt := two_add_trefoilUnfoldRadial_pos ha hb t
  have hsq : (2 + trefoilUnfoldRadial a b s) ^ 2 = (2 + trefoilUnfoldRadial a b t) ^ 2 := by
    have e1 : (2 + trefoilUnfoldRadial a b s) ^ 2
        = ((2 + trefoilUnfoldRadial a b s) * Real.cos (2 * s)) ^ 2
          + ((2 + trefoilUnfoldRadial a b s) * Real.sin (2 * s)) ^ 2 := by
      have := Real.sin_sq_add_cos_sq (2 * s); nlinarith
    have e2 : (2 + trefoilUnfoldRadial a b t) ^ 2
        = ((2 + trefoilUnfoldRadial a b t) * Real.cos (2 * t)) ^ 2
          + ((2 + trefoilUnfoldRadial a b t) * Real.sin (2 * t)) ^ 2 := by
      have := Real.sin_sq_add_cos_sq (2 * t); nlinarith
    rw [e1, e2, h0, h1]
  have hr : 2 + trefoilUnfoldRadial a b s = 2 + trefoilUnfoldRadial a b t := by nlinarith
  have hR : trefoilUnfoldRadial a b s = trefoilUnfoldRadial a b t := by linarith
  rw [hr] at h0 h1
  have hc2 : Real.cos (2 * s) = Real.cos (2 * t) := mul_left_cancel₀ hpt.ne' h0
  have hs2 : Real.sin (2 * s) = Real.sin (2 * t) := mul_left_cancel₀ hpt.ne' h1
  obtain ⟨k, hk⟩ := exists_int_sub_eq_of_cos_eq_of_sin_eq hc2 hs2
  rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
  · left
    refine ⟨m, ?_⟩
    push_cast at hk
    linarith
  · right
    have hst : s = t + Real.pi + m * (2 * Real.pi) := by
      push_cast at hk
      linarith
    refine ⟨⟨m, by rw [hst]; ring⟩, ?_, ?_⟩
    · rw [hst, trefoilUnfoldRadial_add_int_mul, trefoilUnfoldRadial_add_pi] at hR
      linarith
    · rw [hst, trefoilUnfoldHeight_add_int_mul, trefoilUnfoldHeight_add_pi] at h2
      linarith

/-- The parameters with `cos 2t = 0` and `sin 2t = 1` are `π / 4` plus the multiples of `π`. -/
theorem exists_int_eq_of_sin_two_mul_eq_one {t : ℝ} (hc : Real.cos (2 * t) = 0)
    (hs : Real.sin (2 * t) = 1) : ∃ m : ℤ, t = Real.pi / 4 + m * Real.pi := by
  obtain ⟨k, hk⟩ := exists_int_sub_eq_of_cos_eq_of_sin_eq (a := 2 * t) (b := Real.pi / 2)
    (by rw [hc, Real.cos_pi_div_two]) (by rw [hs, Real.sin_pi_div_two])
  exact ⟨k, by linarith⟩

/-- The parameters with `cos 2t = 0` and `sin 2t = -1` are `3π / 4` plus the multiples of
`π`. -/
theorem exists_int_eq_of_sin_two_mul_eq_neg_one {t : ℝ} (hc : Real.cos (2 * t) = 0)
    (hs : Real.sin (2 * t) = -1) : ∃ m : ℤ, t = 3 * Real.pi / 4 + m * Real.pi := by
  obtain ⟨k, hk⟩ := exists_int_sub_eq_of_cos_eq_of_sin_eq (a := 2 * t) (b := -(Real.pi / 2))
    (by rw [hc, Real.cos_neg, Real.cos_pi_div_two])
    (by rw [hs, Real.sin_neg, Real.sin_pi_div_two])
  exact ⟨k - 1, by push_cast; linarith⟩

/-! ### The family over `ℝ²` and its double points -/

/-- The family of closed curves indexed by `u : Fin 2 → ℝ`: the curve with the shape parameters
`a = -2 u₀ / (1 + u₀²)` and `b = -2 u₁ / (1 + u₁²)`. -/
def trefoilUnfolding (u : Fin 2 → ℝ) (_ : Fin 1) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  trefoilUnfoldCurve (trefoilUnfoldBend (u 0)) (trefoilUnfoldBend (u 1)) t

/-- The parameters of the two double points: the `j`-th double point is reached at
`π / 4 + j π / 2` (named `false`) and half a turn later (named `true`). -/
def trefoilUnfoldBranch (j : Fin 2) (b : Bool) : Fin 1 × ℝ :=
  (0, Real.pi / 4 + (j : ℕ) * (Real.pi / 2) + if b then Real.pi else 0)

/-- The member of the family with parameter `u` is the curve bent by `u 0` and by `u 1`. -/
theorem trefoilUnfolding_apply (u : Fin 2 → ℝ) (i : Fin 1) (t : ℝ) :
    trefoilUnfolding u i t =
      trefoilUnfoldCurve (trefoilUnfoldBend (u 0)) (trefoilUnfoldBend (u 1)) t := rfl

/-- The first parameter of the first double point is `π / 4`. -/
theorem trefoilUnfoldBranch_zero_false : trefoilUnfoldBranch 0 false = (0, Real.pi / 4) := by
  simp [trefoilUnfoldBranch]

/-- The second parameter of the first double point is `π / 4 + π`. -/
theorem trefoilUnfoldBranch_zero_true :
    trefoilUnfoldBranch 0 true = (0, Real.pi / 4 + Real.pi) := by
  simp [trefoilUnfoldBranch]

/-- The first parameter of the second double point is `3π / 4`. -/
theorem trefoilUnfoldBranch_one_false : trefoilUnfoldBranch 1 false = (0, 3 * Real.pi / 4) := by
  simp only [trefoilUnfoldBranch, Fin.val_one, Nat.cast_one, one_mul, Bool.false_eq_true, if_false,
    add_zero, Prod.mk.injEq, true_and]
  ring

/-- The second parameter of the second double point is `3π / 4 + π`. -/
theorem trefoilUnfoldBranch_one_true :
    trefoilUnfoldBranch 1 true = (0, 3 * Real.pi / 4 + Real.pi) := by
  simp only [trefoilUnfoldBranch, Fin.val_one, Nat.cast_one, one_mul, if_true, Prod.mk.injEq,
    true_and]
  ring

/-- At the parameter `π / 4`: `cos 2t = 0` and `sin 2t = 1`. -/
theorem cos_sin_two_mul_pi_div_four :
    Real.cos (2 * (Real.pi / 4)) = 0 ∧ Real.sin (2 * (Real.pi / 4)) = 1 := by
  have h : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
  rw [h, Real.cos_pi_div_two, Real.sin_pi_div_two]
  exact ⟨rfl, rfl⟩

/-- At the parameter `3π / 4`: `cos 2t = 0` and `sin 2t = -1`. -/
theorem cos_sin_two_mul_three_pi_div_four :
    Real.cos (2 * (3 * Real.pi / 4)) = 0 ∧ Real.sin (2 * (3 * Real.pi / 4)) = -1 := by
  have h : 2 * (3 * Real.pi / 4) = Real.pi / 2 + Real.pi := by ring
  rw [h, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_two, Real.sin_pi_div_two]
  exact ⟨neg_zero, rfl⟩

/-- The shape parameters of the family lie between `-1` and `1`, so every curve of the family
is an immersed closed curve. -/
theorem deriv_trefoilUnfolding_ne_zero (u : Fin 2 → ℝ) (i : Fin 1) (t : ℝ) :
    deriv (trefoilUnfolding u i) t ≠ 0 :=
  deriv_trefoilUnfoldCurve_ne_zero (trefoilUnfoldBend_sq_le_one _) (trefoilUnfoldBend_sq_le_one _) t

/-- The family is smooth in the two variables together. -/
theorem contDiff_trefoilUnfolding (i : Fin 1) :
    ContDiff ℝ ∞ fun x : (Fin 2 → ℝ) × ℝ => trefoilUnfolding x.1 i x.2 := by
  have h0 : ContDiff ℝ ∞ fun x : (Fin 2 → ℝ) × ℝ => trefoilUnfoldBend (x.1 0) :=
    contDiff_trefoilUnfoldBend.comp ((contDiff_apply ℝ ℝ (0 : Fin 2)).comp contDiff_fst)
  have h1 : ContDiff ℝ ∞ fun x : (Fin 2 → ℝ) × ℝ => trefoilUnfoldBend (x.1 1) :=
    contDiff_trefoilUnfoldBend.comp ((contDiff_apply ℝ ℝ (1 : Fin 2)).comp contDiff_fst)
  exact contDiff_trefoilUnfoldCurve_uncurry.comp (h0.prodMk (h1.prodMk contDiff_snd))

/-- On the wall `u j = 0` the curve of the family passes twice through its `j`-th double
point. -/
theorem trefoilUnfolding_branch {u : Fin 2 → ℝ} {j : Fin 2} (hu : u j = 0) :
    trefoilUnfolding u 0 (trefoilUnfoldBranch j true).2 =
      trefoilUnfolding u 0 (trefoilUnfoldBranch j false).2 := by
  fin_cases j
  · have hu0 : u 0 = 0 := hu
    obtain ⟨hR, hZ⟩ := trefoilUnfold_eq_zero_of_left (b := trefoilUnfoldBend (u 1))
      cos_sin_two_mul_pi_div_four.1 cos_sin_two_mul_pi_div_four.2
    show trefoilUnfolding u 0 (trefoilUnfoldBranch 0 true).2 =
      trefoilUnfolding u 0 (trefoilUnfoldBranch 0 false).2
    rw [trefoilUnfoldBranch_zero_true, trefoilUnfoldBranch_zero_false, trefoilUnfolding_apply,
      trefoilUnfolding_apply, hu0, trefoilUnfoldBend_zero]
    exact trefoilUnfoldCurve_add_pi_of_eq_zero hR hZ
  · have hu1 : u 1 = 0 := hu
    obtain ⟨hR, hZ⟩ := trefoilUnfold_eq_zero_of_right (a := trefoilUnfoldBend (u 0))
      cos_sin_two_mul_three_pi_div_four.1 cos_sin_two_mul_three_pi_div_four.2
    show trefoilUnfolding u 0 (trefoilUnfoldBranch 1 true).2 =
      trefoilUnfolding u 0 (trefoilUnfoldBranch 1 false).2
    rw [trefoilUnfoldBranch_one_true, trefoilUnfoldBranch_one_false, trefoilUnfolding_apply,
      trefoilUnfolding_apply, hu1, trefoilUnfoldBend_zero]
    exact trefoilUnfoldCurve_add_pi_of_eq_zero hR hZ

/-- Parameters that are the same point of the circle have the same image. -/
theorem trefoilUnfolding_eq_of_sameParam (u : Fin 2 → ℝ) {p q : Fin 1 × ℝ} (h : SameParam p q) :
    trefoilUnfolding u p.1 p.2 = trefoilUnfolding u q.1 q.2 := by
  obtain ⟨-, m, hm⟩ := h
  have hp : p.2 = q.2 + m * (2 * Real.pi) := by linarith
  rw [trefoilUnfolding_apply, trefoilUnfolding_apply, hp]
  exact (periodic_trefoilUnfoldCurve _ _).int_mul m q.2

/-- The coincidences of the curve `trefoilUnfolding u`: two parameter points have the same image
exactly when they are the same point of the circle, or they are the two parameters of a double
point whose coordinate of `u` vanishes. -/
theorem trefoilUnfolding_eq_iff (u : Fin 2 → ℝ) (p q : Fin 1 × ℝ) :
    trefoilUnfolding u p.1 p.2 = trefoilUnfolding u q.1 q.2 ↔
      SameParam p q ∨ ∃ j b, u j = 0 ∧ SameParam p (trefoilUnfoldBranch j b) ∧
        SameParam q (trefoilUnfoldBranch j !b) := by
  constructor
  · intro h
    rw [trefoilUnfolding_apply, trefoilUnfolding_apply] at h
    rcases trefoilUnfoldCurve_eq_imp (trefoilUnfoldBend_sq_le_one _)
      (trefoilUnfoldBend_sq_le_one _) h with
      ⟨k, hk⟩ | ⟨⟨k, hk⟩, hR, hZ⟩
    · exact Or.inl ⟨Subsingleton.elim _ _, k, hk⟩
    · right
      rcases eq_zero_of_trefoilUnfold_eq_zero (trefoilUnfoldBend_sq_le_one _)
        (trefoilUnfoldBend_sq_le_one _)
        hR hZ with ⟨ha, hc, hs⟩ | ⟨hb, hc, hs⟩
      · obtain ⟨m, hm⟩ := exists_int_eq_of_sin_two_mul_eq_one hc hs
        rcases Int.even_or_odd' m with ⟨l, rfl | rfl⟩
        · refine ⟨0, true, trefoilUnfoldBend_eq_zero_iff.1 ha, ⟨Subsingleton.elim _ _, l + k, ?_⟩,
            ⟨Subsingleton.elim _ _, l, ?_⟩⟩
          · rw [trefoilUnfoldBranch_zero_true]
            push_cast at hm ⊢
            linarith
          · show q.2 - (trefoilUnfoldBranch 0 false).2 = _
            rw [trefoilUnfoldBranch_zero_false]
            push_cast at hm ⊢
            linarith
        · refine ⟨0, false, trefoilUnfoldBend_eq_zero_iff.1 ha,
            ⟨Subsingleton.elim _ _, l + k + 1, ?_⟩,
            ⟨Subsingleton.elim _ _, l, ?_⟩⟩
          · rw [trefoilUnfoldBranch_zero_false]
            push_cast at hm ⊢
            linarith
          · show q.2 - (trefoilUnfoldBranch 0 true).2 = _
            rw [trefoilUnfoldBranch_zero_true]
            push_cast at hm ⊢
            linarith
      · obtain ⟨m, hm⟩ := exists_int_eq_of_sin_two_mul_eq_neg_one hc hs
        rcases Int.even_or_odd' m with ⟨l, rfl | rfl⟩
        · refine ⟨1, true, trefoilUnfoldBend_eq_zero_iff.1 hb, ⟨Subsingleton.elim _ _, l + k, ?_⟩,
            ⟨Subsingleton.elim _ _, l, ?_⟩⟩
          · rw [trefoilUnfoldBranch_one_true]
            push_cast at hm ⊢
            linarith
          · show q.2 - (trefoilUnfoldBranch 1 false).2 = _
            rw [trefoilUnfoldBranch_one_false]
            push_cast at hm ⊢
            linarith
        · refine ⟨1, false, trefoilUnfoldBend_eq_zero_iff.1 hb,
            ⟨Subsingleton.elim _ _, l + k + 1, ?_⟩,
            ⟨Subsingleton.elim _ _, l, ?_⟩⟩
          · rw [trefoilUnfoldBranch_one_false]
            push_cast at hm ⊢
            linarith
          · show q.2 - (trefoilUnfoldBranch 1 true).2 = _
            rw [trefoilUnfoldBranch_one_true]
            push_cast at hm ⊢
            linarith
  · rintro (h | ⟨j, b, hu, hp, hq⟩)
    · exact trefoilUnfolding_eq_of_sameParam u h
    · rw [trefoilUnfolding_eq_of_sameParam u hp, trefoilUnfolding_eq_of_sameParam u hq]
      have hi : ∀ c : Bool, (trefoilUnfoldBranch j c).1 = 0 := fun c => rfl
      rw [hi, hi]
      cases b
      · exact (trefoilUnfolding_branch hu).symm
      · exact trefoilUnfolding_branch hu

/-- The four parameters of the double points are different points of the circle. -/
theorem trefoilUnfoldBranch_injective (j : Fin 2) (b : Bool) (j' : Fin 2) (b' : Bool)
    (h : SameParam (trefoilUnfoldBranch j b) (trefoilUnfoldBranch j' b')) : j = j' ∧ b = b' := by
  obtain ⟨-, m, hm⟩ := h
  have hpi := Real.pi_pos
  have key : ∀ n : ℤ, (n : ℝ) * (Real.pi / 4) = m * (2 * Real.pi) → n = 8 * m := by
    intro n hn
    have h1 : (n : ℝ) = 8 * m := by
      have h2 : Real.pi * (n : ℝ) = Real.pi * (8 * m) := by linarith
      exact mul_left_cancel₀ hpi.ne' h2
    exact_mod_cast h1
  fin_cases j <;> fin_cases j' <;> cases b <;> cases b' <;>
    first
    | exact ⟨rfl, rfl⟩
    | (exfalso
       simp only [trefoilUnfoldBranch, Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, add_zero,
         if_true, Bool.false_eq_true, if_false] at hm
       first
       | (have := key 4 (by push_cast; linarith); omega)
       | (have := key (-4) (by push_cast; linarith); omega)
       | (have := key 2 (by push_cast; linarith); omega)
       | (have := key (-2) (by push_cast; linarith); omega)
       | (have := key 6 (by push_cast; linarith); omega)
       | (have := key (-6) (by push_cast; linarith); omega))

/-! ### Velocities on the walls -/

/-- The velocity of a curve with `a = 0` at a parameter with `cos 2t = 0` and `sin 2t = 1`. -/
theorem deriv_trefoilUnfoldCurve_of_left {b t : ℝ} (hc : Real.cos (2 * t) = 0)
    (hs : Real.sin (2 * t) = 1) :
    deriv (trefoilUnfoldCurve 0 b) t = !₂[-4, -Real.cos t, -Real.sin t] := by
  have h := hasDerivAt_euclidean_iff.1 (hasDerivAt_trefoilUnfoldCurve 0 b t)
  refine HasDerivAt.deriv (hasDerivAt_euclidean_iff.2 fun i => ?_)
  fin_cases i
  · refine (h 0).congr_deriv ?_
    show trefoilUnfoldRadialDeriv 0 b t * Real.cos (2 * t) +
      (2 + trefoilUnfoldRadial 0 b t) * (-(2 * Real.sin (2 * t))) = -4
    unfold trefoilUnfoldRadialDeriv trefoilUnfoldRadial
    rw [hc, hs]
    ring
  · refine (h 1).congr_deriv ?_
    show trefoilUnfoldRadialDeriv 0 b t * Real.sin (2 * t) +
      (2 + trefoilUnfoldRadial 0 b t) * (2 * Real.cos (2 * t)) = -Real.cos t
    unfold trefoilUnfoldRadialDeriv trefoilUnfoldRadial
    rw [hc, hs]
    ring
  · refine (h 2).congr_deriv ?_
    show trefoilUnfoldHeightDeriv 0 b t = -Real.sin t
    unfold trefoilUnfoldHeightDeriv
    rw [hc, hs]
    ring

/-- The velocity of a curve with `b = 0` at a parameter with `cos 2t = 0` and `sin 2t = -1`. -/
theorem deriv_trefoilUnfoldCurve_of_right {a t : ℝ} (hc : Real.cos (2 * t) = 0)
    (hs : Real.sin (2 * t) = -1) :
    deriv (trefoilUnfoldCurve a 0) t = !₂[4, -Real.cos t, Real.sin t] := by
  have h := hasDerivAt_euclidean_iff.1 (hasDerivAt_trefoilUnfoldCurve a 0 t)
  refine HasDerivAt.deriv (hasDerivAt_euclidean_iff.2 fun i => ?_)
  fin_cases i
  · refine (h 0).congr_deriv ?_
    show trefoilUnfoldRadialDeriv a 0 t * Real.cos (2 * t) +
      (2 + trefoilUnfoldRadial a 0 t) * (-(2 * Real.sin (2 * t))) = 4
    unfold trefoilUnfoldRadialDeriv trefoilUnfoldRadial
    rw [hc, hs]
    ring
  · refine (h 1).congr_deriv ?_
    show trefoilUnfoldRadialDeriv a 0 t * Real.sin (2 * t) +
      (2 + trefoilUnfoldRadial a 0 t) * (2 * Real.cos (2 * t)) = -Real.cos t
    unfold trefoilUnfoldRadialDeriv trefoilUnfoldRadial
    rw [hc, hs]
    ring
  · refine (h 2).congr_deriv ?_
    show trefoilUnfoldHeightDeriv a 0 t = Real.sin t
    unfold trefoilUnfoldHeightDeriv
    rw [hc, hs]
    ring

/-- The velocity at which a point with `cos 2t = 0` and `sin 2t = 1` moves as the first
coordinate of `u` leaves `0`. -/
theorem hasDerivAt_trefoilUnfoldCurve_bend_left {b t : ℝ} (hc : Real.cos (2 * t) = 0)
    (hs : Real.sin (2 * t) = 1) :
    HasDerivAt (fun s => trefoilUnfoldCurve (trefoilUnfoldBend s) b t)
      (!₂[0, 2 * Real.sin t, -(2 * Real.cos t)] : EuclideanSpace ℝ (Fin 3)) 0 := by
  have hβ := hasDerivAt_trefoilUnfoldBend_zero
  have hR : HasDerivAt (fun s => trefoilUnfoldRadial (trefoilUnfoldBend s) b t)
      (2 * Real.sin t) 0 := by
    have h1 : HasDerivAt
        (fun s => (1 + trefoilUnfoldBend s * b) / 2 * (Real.cos t * Real.cos (2 * t)))
        ((-2 * b) / 2 * (Real.cos t * Real.cos (2 * t))) 0 :=
      (((hβ.mul_const b).const_add 1).div_const 2).mul_const _
    have h2 : HasDerivAt
        (fun s => ((trefoilUnfoldBend s - b) + (trefoilUnfoldBend s + b) * Real.sin (2 * t)) / 2
        * Real.sin t) (((-2) + (-2) * Real.sin (2 * t)) / 2 * Real.sin t) 0 :=
      (((hβ.sub_const b).add ((hβ.add_const b).mul_const _)).div_const 2).mul_const _
    refine (h1.sub h2).congr_deriv ?_
    rw [hc, hs]
    ring
  have hZ : HasDerivAt (fun s => trefoilUnfoldHeight (trefoilUnfoldBend s) b t)
      (-(2 * Real.cos t)) 0 := by
    have h1 : HasDerivAt
        (fun s => (1 + trefoilUnfoldBend s * b) / 2 * (Real.sin t * Real.cos (2 * t)))
        ((-2 * b) / 2 * (Real.sin t * Real.cos (2 * t))) 0 :=
      (((hβ.mul_const b).const_add 1).div_const 2).mul_const _
    have h2 : HasDerivAt
        (fun s => ((trefoilUnfoldBend s - b) + (trefoilUnfoldBend s + b) * Real.sin (2 * t)) / 2
        * Real.cos t) (((-2) + (-2) * Real.sin (2 * t)) / 2 * Real.cos t) 0 :=
      (((hβ.sub_const b).add ((hβ.add_const b).mul_const _)).div_const 2).mul_const _
    refine (h1.add h2).congr_deriv ?_
    rw [hc, hs]
    ring
  rw [hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · refine ((hR.const_add 2).mul_const (Real.cos (2 * t))).congr_deriv ?_
    rw [hc]
    simp
  · refine ((hR.const_add 2).mul_const (Real.sin (2 * t))).congr_deriv ?_
    rw [hs]
    simp
  · exact hZ

/-- The velocity at which a point with `cos 2t = 0` and `sin 2t = -1` moves as the second
coordinate of `u` leaves `0`. -/
theorem hasDerivAt_trefoilUnfoldCurve_bend_right {a t : ℝ} (hc : Real.cos (2 * t) = 0)
    (hs : Real.sin (2 * t) = -1) :
    HasDerivAt (fun s => trefoilUnfoldCurve a (trefoilUnfoldBend s) t)
      (!₂[0, 2 * Real.sin t, 2 * Real.cos t] : EuclideanSpace ℝ (Fin 3)) 0 := by
  have hβ := hasDerivAt_trefoilUnfoldBend_zero
  have hR : HasDerivAt (fun s => trefoilUnfoldRadial a (trefoilUnfoldBend s) t)
      (-(2 * Real.sin t)) 0 := by
    have h1 : HasDerivAt
        (fun s => (1 + a * trefoilUnfoldBend s) / 2 * (Real.cos t * Real.cos (2 * t)))
        ((a * -2) / 2 * (Real.cos t * Real.cos (2 * t))) 0 :=
      (((hβ.const_mul a).const_add 1).div_const 2).mul_const _
    have h2 : HasDerivAt
        (fun s => ((a - trefoilUnfoldBend s) + (a + trefoilUnfoldBend s) * Real.sin (2 * t)) / 2
        * Real.sin t) (((- -2) + (-2) * Real.sin (2 * t)) / 2 * Real.sin t) 0 :=
      (((hβ.const_sub a).add ((hβ.const_add a).mul_const _)).div_const 2).mul_const _
    refine (h1.sub h2).congr_deriv ?_
    rw [hc, hs]
    ring
  have hZ : HasDerivAt (fun s => trefoilUnfoldHeight a (trefoilUnfoldBend s) t)
      (2 * Real.cos t) 0 := by
    have h1 : HasDerivAt
        (fun s => (1 + a * trefoilUnfoldBend s) / 2 * (Real.sin t * Real.cos (2 * t)))
        ((a * -2) / 2 * (Real.sin t * Real.cos (2 * t))) 0 :=
      (((hβ.const_mul a).const_add 1).div_const 2).mul_const _
    have h2 : HasDerivAt
        (fun s => ((a - trefoilUnfoldBend s) + (a + trefoilUnfoldBend s) * Real.sin (2 * t)) / 2
        * Real.cos t) (((- -2) + (-2) * Real.sin (2 * t)) / 2 * Real.cos t) 0 :=
      (((hβ.const_sub a).add ((hβ.const_add a).mul_const _)).div_const 2).mul_const _
    refine (h1.add h2).congr_deriv ?_
    rw [hc, hs]
    ring
  rw [hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · refine ((hR.const_add 2).mul_const (Real.cos (2 * t))).congr_deriv ?_
    rw [hc]
    simp
  · refine ((hR.const_add 2).mul_const (Real.sin (2 * t))).congr_deriv ?_
    rw [hs]
    simp
  · exact hZ

/-- On the wall `u j = 0`, the velocities of the two branches of the curve through its `j`-th
double point and the velocity at which the branch named `true` moves away from the other one
as `u j` increases have the triple product `32`. -/
theorem tripleProduct_trefoilUnfolding_wall (u : Fin 2 → ℝ) (j : Fin 2) (hu : u j = 0) :
    tripleProduct
      (deriv (trefoilUnfolding u (trefoilUnfoldBranch j true).1) (trefoilUnfoldBranch j true).2)
      (deriv (trefoilUnfolding u (trefoilUnfoldBranch j false).1) (trefoilUnfoldBranch j false).2)
      (deriv (fun s => trefoilUnfolding (Function.update u j s) (trefoilUnfoldBranch j true).1
          (trefoilUnfoldBranch j true).2) 0 -
        deriv (fun s => trefoilUnfolding (Function.update u j s) (trefoilUnfoldBranch j false).1
          (trefoilUnfoldBranch j false).2) 0) = 32 := by
  have hcs := Real.sin_sq_add_cos_sq
  fin_cases j
  · have hu0 : u 0 = 0 := hu
    obtain ⟨hc, hs⟩ := cos_sin_two_mul_pi_div_four
    have h2 : 2 * (Real.pi / 4 + Real.pi) = 2 * (Real.pi / 4) + 2 * Real.pi := by ring
    have hc' : Real.cos (2 * (Real.pi / 4 + Real.pi)) = 0 := by
      rw [h2, Real.cos_add_two_pi, hc]
    have hs' : Real.sin (2 * (Real.pi / 4 + Real.pi)) = 1 := by
      rw [h2, Real.sin_add_two_pi, hs]
    have e1 : deriv (trefoilUnfolding u (trefoilUnfoldBranch 0 true).1)
        (trefoilUnfoldBranch 0 true).2 =
        !₂[-4, -Real.cos (Real.pi / 4 + Real.pi), -Real.sin (Real.pi / 4 + Real.pi)] := by
      rw [trefoilUnfoldBranch_zero_true]
      show deriv (trefoilUnfoldCurve (trefoilUnfoldBend (u 0)) (trefoilUnfoldBend (u 1))) _ = _
      rw [hu0, trefoilUnfoldBend_zero]
      exact deriv_trefoilUnfoldCurve_of_left hc' hs'
    have e2 : deriv (trefoilUnfolding u (trefoilUnfoldBranch 0 false).1)
        (trefoilUnfoldBranch 0 false).2 =
        !₂[-4, -Real.cos (Real.pi / 4), -Real.sin (Real.pi / 4)] := by
      rw [trefoilUnfoldBranch_zero_false]
      show deriv (trefoilUnfoldCurve (trefoilUnfoldBend (u 0)) (trefoilUnfoldBend (u 1))) _ = _
      rw [hu0, trefoilUnfoldBend_zero]
      exact deriv_trefoilUnfoldCurve_of_left hc hs
    have e3 : deriv (fun s => trefoilUnfolding (Function.update u 0 s)
        (trefoilUnfoldBranch 0 true).1
        (trefoilUnfoldBranch 0 true).2) 0 = !₂[0, 2 * Real.sin (Real.pi / 4 + Real.pi),
          -(2 * Real.cos (Real.pi / 4 + Real.pi))] := by
      rw [trefoilUnfoldBranch_zero_true]
      have e : (fun s => trefoilUnfolding (Function.update u 0 s) (0 : Fin 1)
          (Real.pi / 4 + Real.pi)) = fun s => trefoilUnfoldCurve (trefoilUnfoldBend s)
            (trefoilUnfoldBend (u 1)) (Real.pi / 4 + Real.pi) := by
        funext s
        rw [trefoilUnfolding_apply, Function.update_self,
          Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
      rw [e]
      exact (hasDerivAt_trefoilUnfoldCurve_bend_left hc' hs').deriv
    have e4 : deriv (fun s => trefoilUnfolding (Function.update u 0 s)
        (trefoilUnfoldBranch 0 false).1
        (trefoilUnfoldBranch 0 false).2) 0 = !₂[0, 2 * Real.sin (Real.pi / 4),
          -(2 * Real.cos (Real.pi / 4))] := by
      rw [trefoilUnfoldBranch_zero_false]
      have e : (fun s => trefoilUnfolding (Function.update u 0 s) (0 : Fin 1)
          (Real.pi / 4)) = fun s => trefoilUnfoldCurve (trefoilUnfoldBend s)
            (trefoilUnfoldBend (u 1)) (Real.pi / 4) := by
        funext s
        rw [trefoilUnfolding_apply, Function.update_self,
          Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
      rw [e]
      exact (hasDerivAt_trefoilUnfoldCurve_bend_left hc hs).deriv
    show tripleProduct
      (deriv (trefoilUnfolding u (trefoilUnfoldBranch 0 true).1) (trefoilUnfoldBranch 0 true).2)
      (deriv (trefoilUnfolding u (trefoilUnfoldBranch 0 false).1) (trefoilUnfoldBranch 0 false).2)
      (deriv (fun s => trefoilUnfolding (Function.update u 0 s) (trefoilUnfoldBranch 0 true).1
          (trefoilUnfoldBranch 0 true).2) 0 -
        deriv (fun s => trefoilUnfolding (Function.update u 0 s) (trefoilUnfoldBranch 0 false).1
          (trefoilUnfoldBranch 0 false).2) 0) = 32
    rw [e1, e2, e3, e4, Real.cos_add_pi, Real.sin_add_pi, tripleProduct_eq]
    simp only [Fin.isValue, neg_neg, Matrix.cons_val_zero, Matrix.cons_val_one, mul_neg, neg_mul,
      PiLp.sub_apply, Matrix.cons_val, sub_neg_eq_add, sub_self, mul_zero, add_zero, sub_zero]
    linear_combination 32 * hcs (Real.pi / 4)
  · have hu1 : u 1 = 0 := hu
    obtain ⟨hc, hs⟩ := cos_sin_two_mul_three_pi_div_four
    have h2 : 2 * (3 * Real.pi / 4 + Real.pi) = 2 * (3 * Real.pi / 4) + 2 * Real.pi := by ring
    have hc' : Real.cos (2 * (3 * Real.pi / 4 + Real.pi)) = 0 := by
      rw [h2, Real.cos_add_two_pi, hc]
    have hs' : Real.sin (2 * (3 * Real.pi / 4 + Real.pi)) = -1 := by
      rw [h2, Real.sin_add_two_pi, hs]
    have e1 : deriv (trefoilUnfolding u (trefoilUnfoldBranch 1 true).1)
        (trefoilUnfoldBranch 1 true).2 =
        !₂[4, -Real.cos (3 * Real.pi / 4 + Real.pi), Real.sin (3 * Real.pi / 4 + Real.pi)] := by
      rw [trefoilUnfoldBranch_one_true]
      show deriv (trefoilUnfoldCurve (trefoilUnfoldBend (u 0)) (trefoilUnfoldBend (u 1))) _ = _
      rw [hu1, trefoilUnfoldBend_zero]
      exact deriv_trefoilUnfoldCurve_of_right hc' hs'
    have e2 : deriv (trefoilUnfolding u (trefoilUnfoldBranch 1 false).1)
        (trefoilUnfoldBranch 1 false).2 =
        !₂[4, -Real.cos (3 * Real.pi / 4), Real.sin (3 * Real.pi / 4)] := by
      rw [trefoilUnfoldBranch_one_false]
      show deriv (trefoilUnfoldCurve (trefoilUnfoldBend (u 0)) (trefoilUnfoldBend (u 1))) _ = _
      rw [hu1, trefoilUnfoldBend_zero]
      exact deriv_trefoilUnfoldCurve_of_right hc hs
    have e3 : deriv (fun s => trefoilUnfolding (Function.update u 1 s)
        (trefoilUnfoldBranch 1 true).1
        (trefoilUnfoldBranch 1 true).2) 0 = !₂[0, 2 * Real.sin (3 * Real.pi / 4 + Real.pi),
          2 * Real.cos (3 * Real.pi / 4 + Real.pi)] := by
      rw [trefoilUnfoldBranch_one_true]
      have e : (fun s => trefoilUnfolding (Function.update u 1 s) (0 : Fin 1)
          (3 * Real.pi / 4 + Real.pi)) = fun s => trefoilUnfoldCurve (trefoilUnfoldBend (u 0))
            (trefoilUnfoldBend s) (3 * Real.pi / 4 + Real.pi) := by
        funext s
        rw [trefoilUnfolding_apply, Function.update_self,
          Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      rw [e]
      exact (hasDerivAt_trefoilUnfoldCurve_bend_right hc' hs').deriv
    have e4 : deriv (fun s => trefoilUnfolding (Function.update u 1 s)
        (trefoilUnfoldBranch 1 false).1
        (trefoilUnfoldBranch 1 false).2) 0 = !₂[0, 2 * Real.sin (3 * Real.pi / 4),
          2 * Real.cos (3 * Real.pi / 4)] := by
      rw [trefoilUnfoldBranch_one_false]
      have e : (fun s => trefoilUnfolding (Function.update u 1 s) (0 : Fin 1)
          (3 * Real.pi / 4)) = fun s => trefoilUnfoldCurve (trefoilUnfoldBend (u 0))
            (trefoilUnfoldBend s) (3 * Real.pi / 4) := by
        funext s
        rw [trefoilUnfolding_apply, Function.update_self,
          Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      rw [e]
      exact (hasDerivAt_trefoilUnfoldCurve_bend_right hc hs).deriv
    show tripleProduct
      (deriv (trefoilUnfolding u (trefoilUnfoldBranch 1 true).1) (trefoilUnfoldBranch 1 true).2)
      (deriv (trefoilUnfolding u (trefoilUnfoldBranch 1 false).1) (trefoilUnfoldBranch 1 false).2)
      (deriv (fun s => trefoilUnfolding (Function.update u 1 s) (trefoilUnfoldBranch 1 true).1
          (trefoilUnfoldBranch 1 true).2) 0 -
        deriv (fun s => trefoilUnfolding (Function.update u 1 s) (trefoilUnfoldBranch 1 false).1
          (trefoilUnfoldBranch 1 false).2) 0) = 32
    rw [e1, e2, e3, e4, Real.cos_add_pi, Real.sin_add_pi, tripleProduct_eq]
    simp only [Fin.isValue, neg_neg, Matrix.cons_val_zero, Matrix.cons_val_one, mul_neg,
      PiLp.sub_apply, Matrix.cons_val, neg_mul, sub_self, mul_zero, add_zero, sub_zero]
    linear_combination 32 * hcs (3 * Real.pi / 4)

/-! ### The singular knot and its positive resolution -/

/-- The coincidences of the curve at the origin of the family: two parameter points have the
same image exactly when they are the same point of the circle or the two parameters of one of
the two double points. -/
theorem trefoilUnfolding_zero_eq_iff (p q : Fin 1 × ℝ) :
    trefoilUnfolding 0 p.1 p.2 = trefoilUnfolding 0 q.1 q.2 ↔
      SameParam p q ∨ ∃ j b, SameParam p (trefoilUnfoldBranch j b) ∧
        SameParam q (trefoilUnfoldBranch j !b) := by
  rw [trefoilUnfolding_eq_iff]
  constructor
  · rintro (h | ⟨j, b, -, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨j, b, h⟩
  · rintro (h | ⟨j, b, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨j, b, rfl, h⟩

/-- The closed curve `t ↦ ((2 + R) cos 2t, (2 + R) sin 2t, Z)` with
`R + i Z = e ^ (i t) cos 2t / 2`, a singular knot with two double points: the point `(0, 2, 0)`,
reached at the parameters `π / 4` and `5π / 4`, and the point `(0, -2, 0)`, reached at
`3π / 4` and `7π / 4`. -/
def trefoilUnfoldSingular :
    MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 2 :=
  ofContDiff (trefoilUnfolding 0) trefoilUnfoldBranch
    (fun _ => contDiff_trefoilUnfoldCurve _ _) (deriv_trefoilUnfolding_ne_zero 0)
    trefoilUnfolding_zero_eq_iff trefoilUnfoldBranch_injective
    fun j => linearIndependent_pair_of_tripleProduct_ne_zero
      (ne_of_eq_of_ne (tripleProduct_trefoilUnfolding_wall 0 j rfl) (by norm_num))

/-- The singular knot is the member of the family at the origin. -/
theorem trefoilUnfoldSingular_toFun : trefoilUnfoldSingular.toFun = trefoilUnfolding 0 := rfl

/-- The parameters of the double points of the singular knot. -/
theorem trefoilUnfoldSingular_branch : trefoilUnfoldSingular.branch = trefoilUnfoldBranch := rfl

/-- The family of closed two-braids unfolds the singular knot. -/
theorem isUnfolding_trefoilUnfolding : trefoilUnfoldSingular.IsUnfolding trefoilUnfolding :=
  isUnfolding_of_contDiff trefoilUnfoldSingular trefoilUnfolding contDiff_trefoilUnfolding
    (fun _ _ => rfl) deriv_trefoilUnfolding_ne_zero trefoilUnfolding_eq_iff
    fun u j hu => linearIndependent_of_tripleProduct_ne_zero
      (ne_of_eq_of_ne (tripleProduct_trefoilUnfolding_wall u j hu) (by norm_num))

/-- The complete resolution of the singular knot by the four curves at the corners
`u = (± 1, ± 1)` of the family, with the sign `+` for `true`. -/
def trefoilUnfoldResolution (ε : Fin 2 → Bool) :
    Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
  isUnfolding_trefoilUnfolding.link (fun j => if ε j then 1 else -1)
    (IsUnfolding.corner_ne_zero ε)

/-- A resolution is the member of the family whose parameter is `1` or `-1` in each place. -/
theorem trefoilUnfoldResolution_apply (ε : Fin 2 → Bool) (i : Fin 1) (t : ℝ) :
    trefoilUnfoldResolution ε i t = trefoilUnfoldCurve (trefoilUnfoldBend (if ε 0 then 1 else -1))
      (trefoilUnfoldBend (if ε 1 then 1 else -1)) t := rfl

/-- The four curves at the corners form a positive resolution of the singular knot. -/
theorem isPositiveResolution_trefoilUnfoldResolution :
    trefoilUnfoldSingular.IsPositiveResolution trefoilUnfoldResolution := by
  refine ⟨trefoilUnfolding, isUnfolding_trefoilUnfolding, fun u j hu => ?_, fun _ _ _ => rfl⟩
  simp only [velocity_eq_deriv]
  rw [trefoilUnfoldSingular_branch, tripleProduct_trefoilUnfolding_wall u j hu]
  norm_num

/-- For `a = b = 1` the function `R` is `cos 3t`. -/
theorem trefoilUnfoldRadial_one_one (t : ℝ) : trefoilUnfoldRadial 1 1 t = Real.cos (3 * t) := by
  have h3 : 3 * t = t + 2 * t := by ring
  unfold trefoilUnfoldRadial
  rw [h3, Real.cos_add]
  ring

/-- For `a = b = 1` the function `Z` is `sin 3t`. -/
theorem trefoilUnfoldHeight_one_one (t : ℝ) : trefoilUnfoldHeight 1 1 t = Real.sin (3 * t) := by
  have h3 : 3 * t = t + 2 * t := by ring
  unfold trefoilUnfoldHeight
  rw [h3, Real.sin_add]
  ring

/-- For `a = b = 1` the curve is the trefoil curve. -/
theorem trefoilUnfoldCurve_one_one (t : ℝ) : trefoilUnfoldCurve 1 1 t = trefoilCurve t := by
  unfold trefoilUnfoldCurve trefoilCurve
  rw [trefoilUnfoldRadial_one_one, trefoilUnfoldHeight_one_one]

/-- For `a = b = -1` the function `Z` is `-sin t`. -/
theorem trefoilUnfoldHeight_neg_one_neg_one (t : ℝ) :
    trefoilUnfoldHeight (-1) (-1) t = -Real.sin t := by
  unfold trefoilUnfoldHeight
  rw [Real.cos_two_mul, Real.sin_two_mul]
  ring

/-- For `a = -1` and `b = 1` the function `Z` is `-cos t`. -/
theorem trefoilUnfoldHeight_neg_one_one (t : ℝ) :
    trefoilUnfoldHeight (-1) 1 t = -Real.cos t := by
  unfold trefoilUnfoldHeight
  ring

/-- For `a = 1` and `b = -1` the function `Z` is `cos t`. -/
theorem trefoilUnfoldHeight_one_neg_one (t : ℝ) :
    trefoilUnfoldHeight 1 (-1) t = Real.cos t := by
  unfold trefoilUnfoldHeight
  ring

/-- The member of the resolution named `false` at both double points is the left trefoil. -/
theorem trefoilUnfoldResolution_false_false :
    trefoilUnfoldResolution ![false, false] = leftTrefoil := by
  refine Link.ext fun i t => ?_
  rw [trefoilUnfoldResolution_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Bool.false_eq_true, if_false,
    trefoilUnfoldBend_neg_one]
  exact trefoilUnfoldCurve_one_one t

/-- The member of the resolution named `true` at both double points is a trivial knot: its
height is `-sin t`, with one maximum and one minimum. -/
theorem trefoilUnfoldResolution_true_true_isotopic :
    (trefoilUnfoldResolution ![true, true]).IsotopicB unknot := by
  have hpi := Real.pi_pos
  have hz : (fun s => trefoilUnfoldResolution ![true, true] 0 s 2) = fun s => -Real.sin s := by
    funext s
    rw [trefoilUnfoldResolution_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, if_true, trefoilUnfoldBend_one]
    exact trefoilUnfoldHeight_neg_one_neg_one s
  have hd : ∀ t : ℝ, deriv (fun s => -Real.sin s) t = -Real.cos t :=
    fun t => (Real.hasDerivAt_sin t).neg.deriv
  refine OneBridge.isotopic_unknot_of_arcs _ (a := Real.pi / 2) (b := 3 * Real.pi / 2)
    (by linarith) (by linarith) (fun t ht => ?_) (fun t ht => ?_)
  · rw [hz, hd]
    have := Real.cos_neg_of_pi_div_two_lt_of_lt ht.1 (by linarith [ht.2])
    linarith
  · rw [hz, hd]
    have h1 : Real.cos t = Real.cos (t - 2 * Real.pi) := (Real.cos_sub_two_pi t).symm
    have := Real.cos_pos_of_mem_Ioo (x := t - 2 * Real.pi)
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    linarith

/-- The member of the resolution named `true` at the first double point and `false` at the
second is a trivial knot: its height is `-cos t`. -/
theorem trefoilUnfoldResolution_true_false_isotopic :
    (trefoilUnfoldResolution ![true, false]).IsotopicB unknot := by
  have hpi := Real.pi_pos
  have hz : (fun s => trefoilUnfoldResolution ![true, false] 0 s 2) = fun s => -Real.cos s := by
    funext s
    rw [trefoilUnfoldResolution_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, if_true, Bool.false_eq_true, if_false,
      trefoilUnfoldBend_one, trefoilUnfoldBend_neg_one]
    exact trefoilUnfoldHeight_neg_one_one s
  have hd : ∀ t : ℝ, deriv (fun s => -Real.cos s) t = Real.sin t := fun t => by
    have h : HasDerivAt (fun s => -Real.cos s) (- -Real.sin t) t := (Real.hasDerivAt_cos t).neg
    rw [h.deriv, neg_neg]
  refine OneBridge.isotopic_unknot_of_arcs _ (a := 0) (b := Real.pi)
    (by linarith) (by linarith) (fun t ht => ?_) (fun t ht => ?_)
  · rw [hz, hd]
    exact Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  · rw [hz, hd]
    have h1 : Real.sin t = Real.sin (t - 2 * Real.pi) := (Real.sin_sub_two_pi t).symm
    have := Real.sin_neg_of_neg_of_neg_pi_lt (x := t - 2 * Real.pi) (by linarith [ht.2])
      (by linarith [ht.1])
    linarith

/-- The member of the resolution named `false` at the first double point and `true` at the
second is a trivial knot: its height is `cos t`. -/
theorem trefoilUnfoldResolution_false_true_isotopic :
    (trefoilUnfoldResolution ![false, true]).IsotopicB unknot := by
  have hpi := Real.pi_pos
  have hz : (fun s => trefoilUnfoldResolution ![false, true] 0 s 2) = fun s => Real.cos s := by
    funext s
    rw [trefoilUnfoldResolution_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, if_true, Bool.false_eq_true, if_false,
      trefoilUnfoldBend_one, trefoilUnfoldBend_neg_one]
    exact trefoilUnfoldHeight_one_neg_one s
  have hd : ∀ t : ℝ, deriv (fun s => Real.cos s) t = -Real.sin t :=
    fun t => (Real.hasDerivAt_cos t).deriv
  refine OneBridge.isotopic_unknot_of_arcs _ (a := Real.pi) (b := 2 * Real.pi)
    (by linarith) (by linarith) (fun t ht => ?_) (fun t ht => ?_)
  · rw [hz, hd]
    have h1 : Real.sin t = Real.sin (t - 2 * Real.pi) := (Real.sin_sub_two_pi t).symm
    have := Real.sin_neg_of_neg_of_neg_pi_lt (x := t - 2 * Real.pi) (by linarith [ht.2])
      (by linarith [ht.1])
    linarith
  · rw [hz, hd]
    have h1 : Real.sin t = Real.sin (t - 2 * Real.pi) := (Real.sin_sub_two_pi t).symm
    have := Real.sin_pos_of_pos_of_lt_pi (x := t - 2 * Real.pi) (by linarith [ht.1])
      (by linarith [ht.2])
    linarith

/-- The chord diagram of the singular knot: two chords that cross. -/
theorem chordDiagram_trefoilUnfoldSingular (h : ChordDiagram.IsCode (k := 1) ![[0, 1, 0, 1]]) :
    trefoilUnfoldSingular.chordDiagram = ChordDiagram.OnCircles.mk ![[0, 1, 0, 1]] h := by
  have hpi := Real.pi_pos
  have hI : ∀ x : ℝ, 0 ≤ x → x < 2 * Real.pi → toIcoMod Real.two_pi_pos 0 x = x :=
    fun x h0 h1 => (toIcoMod_eq_self Real.two_pi_pos).2 ⟨h0, by simpa using h1⟩
  have v00 : toIcoMod Real.two_pi_pos 0 (trefoilUnfoldSingular.branch 0 false).2 = Real.pi / 4 := by
    rw [trefoilUnfoldSingular_branch, trefoilUnfoldBranch_zero_false]
    exact hI _ (by positivity) (by linarith)
  have v01 : toIcoMod Real.two_pi_pos 0 (trefoilUnfoldSingular.branch 0 true).2
      = Real.pi / 4 + Real.pi := by
    rw [trefoilUnfoldSingular_branch, trefoilUnfoldBranch_zero_true]
    exact hI _ (by positivity) (by linarith)
  have v10 : toIcoMod Real.two_pi_pos 0 (trefoilUnfoldSingular.branch 1 false).2
      = 3 * Real.pi / 4 := by
    rw [trefoilUnfoldSingular_branch, trefoilUnfoldBranch_one_false]
    exact hI _ (by positivity) (by linarith)
  have v11 : toIcoMod Real.two_pi_pos 0 (trefoilUnfoldSingular.branch 1 true).2
      = 3 * Real.pi / 4 + Real.pi := by
    rw [trefoilUnfoldSingular_branch, trefoilUnfoldBranch_one_true]
    exact hI _ (by positivity) (by linarith)
  unfold MarkedSingularLink.chordDiagram
  refine (ChordDiagram.ofEndpoints_two_eq_cross_iff _ h ?_ ?_ ?_).2 (Or.inl ⟨?_, ?_, ?_⟩)
  · show toIcoMod Real.two_pi_pos 0 (trefoilUnfoldSingular.branch 0 false).2 <
      toIcoMod Real.two_pi_pos 0 (trefoilUnfoldSingular.branch 0 true).2
    rw [v00, v01]
    linarith
  · show toIcoMod Real.two_pi_pos 0 (trefoilUnfoldSingular.branch 1 false).2 <
      toIcoMod Real.two_pi_pos 0 (trefoilUnfoldSingular.branch 1 true).2
    rw [v10, v11]
    linarith
  · intro b b'
    show toIcoMod Real.two_pi_pos 0 (trefoilUnfoldSingular.branch 0 b).2 ≠
      toIcoMod Real.two_pi_pos 0 (trefoilUnfoldSingular.branch 1 b').2
    cases b <;> cases b' <;> simp only [v00, v01, v10, v11] <;> intro h' <;> linarith
  · show toIcoMod Real.two_pi_pos 0 (trefoilUnfoldSingular.branch 0 false).2 <
      toIcoMod Real.two_pi_pos 0 (trefoilUnfoldSingular.branch 1 false).2
    rw [v00, v10]
    linarith
  · show toIcoMod Real.two_pi_pos 0 (trefoilUnfoldSingular.branch 1 false).2 <
      toIcoMod Real.two_pi_pos 0 (trefoilUnfoldSingular.branch 0 true).2
    rw [v10, v01]
    linarith
  · show toIcoMod Real.two_pi_pos 0 (trefoilUnfoldSingular.branch 0 true).2 <
      toIcoMod Real.two_pi_pos 0 (trefoilUnfoldSingular.branch 1 true).2
    rw [v01, v11]
    linarith

/-! ### The value of a symbol at two crossing chords -/

/-- Let `v` be a function of knots in `ℝ³` that takes the same value on isotopic knots, and let
`r` be the value of its symbol at the chord diagram of two crossing chords. Then
`v (left trefoil) - v (unknot) = r`: the singular knot `trefoilUnfoldSingular` has this chord
diagram, and its positive resolution consists of the left trefoil, named `false` at both double
points, and three trivial knots. -/
theorem apply_leftTrefoil_sub_apply_unknot {A : Type*} [AddCommGroup A]
    (v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → A)
    (hv : ∀ L L', L.IsotopicB L' → v L = v L')
    (h : ChordDiagram.IsCode (k := 1) ![[0, 1, 0, 1]]) {r : A}
    (hr : IsSymbolAt v (ChordDiagram.OnCircles.mk ![[0, 1, 0, 1]] h) r) :
    v leftTrefoil - v unknot = r := by
  have hsum := hr.2 2 trefoilUnfoldSingular trefoilUnfoldResolution
    (chordDiagram_trefoilUnfoldSingular h) isPositiveResolution_trefoilUnfoldResolution
  have e := Cube.sum_fin_two fun ε => v (trefoilUnfoldResolution ε)
  have e' : ∑ ε : Fin 2 → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card •
      v (trefoilUnfoldResolution ε) = v (trefoilUnfoldResolution ![true, true]) -
        v (trefoilUnfoldResolution ![true, false]) - v (trefoilUnfoldResolution ![false, true]) +
          v (trefoilUnfoldResolution ![false, false]) := e
  rw [e', hv _ _ trefoilUnfoldResolution_true_true_isotopic,
    hv _ _ trefoilUnfoldResolution_true_false_isotopic,
    hv _ _ trefoilUnfoldResolution_false_true_isotopic,
    trefoilUnfoldResolution_false_false] at hsum
  rw [← hsum]
  abel

end Vassiliev
