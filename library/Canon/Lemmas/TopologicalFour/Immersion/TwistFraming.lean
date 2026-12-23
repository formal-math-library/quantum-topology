/-
A normal framing of the model of an interior twist.
-/
import Canon.Lemmas.TopologicalFour.Immersion.TwistModel
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The framing change of an interior twist

The twisted plane `twistMap ε`, `ε = ± 1`, carries two normal fields on the whole plane which,
outside the unit disc, are the standard normal fields turned by `(x + ε y i)²`.  Thus inserting
the model in a framed surface changes the framing along a circle round the inserted disc by two
full turns, of direction given by `ε`.

The fields come from a spinor `(α, β)` of the projection `v` of the horizontal derivative: `v` is
`(|α|² - |β|², 2 Re ᾱβ, 2 Im ᾱβ)` up to a positive factor, and the real and imaginary parts of
`(-2αβ, α² - β², i (α² + β²))` are orthogonal to it.

## Main results

* `TopologicalFour.Immersion.exists_normalFields_twistMap`: the two fields.
-/

open Set Function Real
open scoped ContDiff

noncomputable section

namespace TopologicalFour.Immersion

/-- The first coordinate of the horizontal derivative of the twisted plane. -/
def twistA (p : ℝ × ℝ) : ℝ := 1 - 2 * profile p - 2 * p.1 ^ 2 * profileSlope p

/-- The third coordinate of the horizontal derivative of the twisted plane. -/
def twistC (p : ℝ × ℝ) : ℝ := profileSlope p * p.1

/-- The fourth coordinate of the horizontal derivative of the twisted plane. -/
def twistD (ε : ℝ) (p : ℝ × ℝ) : ℝ := ε * (p.2 * (profile p + p.1 ^ 2 * profileSlope p))

/-- The length of the horizontal derivative without its second coordinate. -/
def twistN (ε : ℝ) (p : ℝ × ℝ) : ℝ := √(twistA p ^ 2 + twistC p ^ 2 + twistD ε p ^ 2)

/-- The real part of the first entry of the spinor. -/
def spinAlphaRe (ε : ℝ) (p : ℝ × ℝ) : ℝ :=
  -p.1 * (twistN ε p + twistA p) + profile p * twistC p

/-- The imaginary part of the first entry of the spinor. -/
def spinAlphaIm (ε : ℝ) (p : ℝ × ℝ) : ℝ :=
  -(ε * p.2) * (twistN ε p + twistA p) - profile p * twistD ε p

/-- The real part of the second entry of the spinor. -/
def spinBetaRe (ε : ℝ) (p : ℝ × ℝ) : ℝ :=
  -p.1 * twistC p + ε * p.2 * twistD ε p + profile p * (twistN ε p - twistA p)

/-- The imaginary part of the second entry of the spinor. -/
def spinBetaIm (ε : ℝ) (p : ℝ × ℝ) : ℝ := -p.1 * twistD ε p - ε * p.2 * twistC p

/-- The first normal field of the twisted plane. -/
def twistNormalOne (ε : ℝ) (p : ℝ × ℝ) : (ℝ × ℝ) × (ℝ × ℝ) :=
  ((-2 * (spinAlphaRe ε p * spinBetaRe ε p - spinAlphaIm ε p * spinBetaIm ε p), 0),
    (spinAlphaRe ε p ^ 2 - spinAlphaIm ε p ^ 2 - spinBetaRe ε p ^ 2 + spinBetaIm ε p ^ 2,
      -2 * (spinAlphaRe ε p * spinAlphaIm ε p + spinBetaRe ε p * spinBetaIm ε p)))

/-- The second normal field of the twisted plane. -/
def twistNormalTwo (ε : ℝ) (p : ℝ × ℝ) : (ℝ × ℝ) × (ℝ × ℝ) :=
  ((-2 * (spinAlphaRe ε p * spinBetaIm ε p + spinAlphaIm ε p * spinBetaRe ε p), 0),
    (2 * (spinAlphaRe ε p * spinAlphaIm ε p - spinBetaRe ε p * spinBetaIm ε p),
      spinAlphaRe ε p ^ 2 - spinAlphaIm ε p ^ 2 + spinBetaRe ε p ^ 2 - spinBetaIm ε p ^ 2))

variable {ε : ℝ} {p : ℝ × ℝ}

/-- The bump is positive in the open unit disc. -/
theorem profile_pos (h : p.1 ^ 2 + p.2 ^ 2 < 1) : 0 < profile p :=
  mul_pos (exp_pos 1) (expNegInvGlue.pos_of_pos (by linarith))

/-- The square of the length. -/
theorem twistN_sq : twistN ε p ^ 2 = twistA p ^ 2 + twistC p ^ 2 + twistD ε p ^ 2 :=
  sq_sqrt (by positivity)

/-- At the centre the horizontal derivative points backwards. -/
theorem twistA_zero : twistA 0 = -1 := by norm_num [twistA, profile_zero]

/-- The projection of the horizontal derivative never vanishes. -/
theorem twistN_pos (hε : ε ≠ 0) : 0 < twistN ε p := by
  refine sqrt_pos.2 ((by positivity : (0 : ℝ) ≤ _).lt_of_ne' fun h => ?_)
  have ha : twistA p = 0 := by nlinarith [sq_nonneg (twistC p), sq_nonneg (twistD ε p)]
  have hc : twistC p = 0 := by nlinarith [sq_nonneg (twistA p), sq_nonneg (twistD ε p)]
  have hd : twistD ε p = 0 := by nlinarith [sq_nonneg (twistC p), sq_nonneg (twistA p)]
  rcases lt_or_ge (p.1 ^ 2 + p.2 ^ 2) 1 with hp | hp
  · simp only [twistC, mul_eq_zero, (profileSlope_neg hp).ne, false_or] at hc
    simp only [twistD, hc, mul_eq_zero, hε, false_or, zero_pow two_ne_zero, zero_mul, add_zero,
      (profile_pos hp).ne', or_false] at hd
    rw [show p = 0 from Prod.ext hc hd, twistA_zero] at ha
    norm_num at ha
  · norm_num [twistA, profile_eq_zero hp, profileSlope_eq_zero hp] at ha

/-- In the disc the horizontal derivative does not point forwards. -/
theorem twistA_lt_twistN (hε : ε ≠ 0) (hp : p.1 ^ 2 + p.2 ^ 2 < 1) :
    twistA p < twistN ε p := by
  by_cases h : twistC p = 0 ∧ twistD ε p = 0
  · obtain ⟨hc, hd⟩ := h
    simp only [twistC, mul_eq_zero, (profileSlope_neg hp).ne, false_or] at hc
    simp only [twistD, hc, mul_eq_zero, hε, false_or, zero_pow two_ne_zero, zero_mul, add_zero,
      (profile_pos hp).ne', or_false] at hd
    rw [show p = 0 from Prod.ext hc hd, twistA_zero]
    exact neg_one_lt_zero.trans (twistN_pos hε)
  · have hpos : 0 < twistC p ^ 2 + twistD ε p ^ 2 := by
      rcases not_and_or.1 h with h | h <;> positivity
    nlinarith [twistN_sq (ε := ε) (p := p), twistN_pos (p := p) hε]

/-- In the disc the second entry of the spinor has positive real part. -/
theorem spinBetaRe_pos (hε : ε ^ 2 = 1) (hp : p.1 ^ 2 + p.2 ^ 2 < 1) :
    0 < spinBetaRe ε p := by
  have hε0 : ε ≠ 0 := by intro e; simp [e] at hε
  have e : spinBetaRe ε p = -profileSlope p * p.1 ^ 2 * (1 - p.2 ^ 2) + p.2 ^ 2 * profile p +
      profile p * (twistN ε p - twistA p) := by
    simp only [spinBetaRe, twistC, twistD]
    linear_combination p.2 ^ 2 * (profile p + p.1 ^ 2 * profileSlope p) * hε
  have h1 : 0 ≤ -profileSlope p * p.1 ^ 2 * (1 - p.2 ^ 2) :=
    mul_nonneg (mul_nonneg (neg_nonneg.2 (profileSlope_neg hp).le) (sq_nonneg _))
      (by nlinarith [sq_nonneg p.1])
  rw [e]
  nlinarith [mul_pos (profile_pos hp) (sub_pos.2 (twistA_lt_twistN hε0 hp)),
    mul_nonneg (sq_nonneg p.2) (profile_pos hp).le]

/-- The determinant of the two derivatives and the two normal fields. -/
theorem det_twistFields (p : ℝ × ℝ) :
    LinearMap.det (((fderiv ℝ (twistMap ε) p).coprod
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (twistNormalOne ε p) +
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (twistNormalTwo ε p))).toLinearMap) =
      (spinAlphaRe ε p ^ 2 + spinAlphaIm ε p ^ 2 + spinBetaRe ε p ^ 2 + spinBetaIm ε p ^ 2) *
        (twistA p * (spinAlphaRe ε p ^ 2 + spinAlphaIm ε p ^ 2 -
            spinBetaRe ε p ^ 2 - spinBetaIm ε p ^ 2) +
          2 * twistC p * (spinAlphaRe ε p * spinBetaRe ε p + spinAlphaIm ε p * spinBetaIm ε p) +
          2 * twistD ε p * (spinAlphaRe ε p * spinBetaIm ε p -
            spinAlphaIm ε p * spinBetaRe ε p)) := by
  let e : Module.Basis (Fin 4) ℝ ((ℝ × ℝ) × (ℝ × ℝ)) :=
    ((Module.Basis.finTwoProd ℝ).prod (Module.Basis.finTwoProd ℝ)).reindex finSumFinEquiv
  have i0 : (finSumFinEquiv (m := 2) (n := 2)).symm 0 = Sum.inl 0 := rfl
  have i1 : (finSumFinEquiv (m := 2) (n := 2)).symm 1 = Sum.inl 1 := rfl
  have i2 : (finSumFinEquiv (m := 2) (n := 2)).symm 2 = Sum.inr 0 := rfl
  have i3 : (finSumFinEquiv (m := 2) (n := 2)).symm 3 = Sum.inr 1 := rfl
  rw [← LinearMap.det_toMatrix e]
  have hM : LinearMap.toMatrix e e ((fderiv ℝ (twistMap ε) p).coprod
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (twistNormalOne ε p) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (twistNormalTwo ε p))).toLinearMap =
      !![twistA p, -2 * p.1 * p.2 * profileSlope p, (twistNormalOne ε p).1.1,
          (twistNormalTwo ε p).1.1;
        0, 1, 0, 0;
        twistC p, p.2 * profileSlope p, (twistNormalOne ε p).2.1, (twistNormalTwo ε p).2.1;
        twistD ε p, ε * (p.1 * (profile p + p.2 ^ 2 * profileSlope p)), (twistNormalOne ε p).2.2,
          (twistNormalTwo ε p).2.2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [e, LinearMap.toMatrix_apply, i0, i1, i2, i3, fderiv_twistMap_apply, twistA, twistC,
        twistD, twistNormalOne, twistNormalTwo] <;>
      first | ring1 | (left; ring1)
  rw [hM]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, twistNormalOne,
    twistNormalTwo]
  ring

/-- **The derivatives and the two fields form a positive frame everywhere.** -/
theorem det_twistFields_pos (hε : ε ^ 2 = 1) (p : ℝ × ℝ) :
    0 < LinearMap.det (((fderiv ℝ (twistMap ε) p).coprod
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (twistNormalOne ε p) +
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (twistNormalTwo ε p))).toLinearMap) := by
  have hε0 : ε ≠ 0 := by intro e; simp [e] at hε
  have hn2 := twistN_sq (ε := ε) (p := p)
  rw [det_twistFields]
  rcases lt_or_ge (p.1 ^ 2 + p.2 ^ 2) 1 with hp | hp
  · set a := twistA p
    set c := twistC p
    set d := twistD ε p
    set n := twistN ε p
    set m := n - a with hm
    set x := spinBetaRe ε p with hx
    set y := spinBetaIm ε p with hy
    have hm0 : 0 < m := sub_pos.2 (twistA_lt_twistN hε0 hp)
    have hx0 : 0 < x := spinBetaRe_pos hε hp
    have hr : spinAlphaRe ε p * m = x * c + y * d := by
      simp only [hx, hy, hm, spinAlphaRe, spinBetaRe, spinBetaIm, n, a, c, d]
      linear_combination -p.1 * hn2
    have hi : spinAlphaIm ε p * m = y * c - x * d := by
      simp only [hx, hy, hm, spinAlphaIm, spinBetaRe, spinBetaIm, n, a, c, d]
      linear_combination -ε * p.2 * hn2
    set u := spinAlphaRe ε p
    set v := spinAlphaIm ε p
    have hsq : (u ^ 2 + v ^ 2) * m = (n + a) * (x ^ 2 + y ^ 2) := by
      refine mul_right_cancel₀ hm0.ne' ?_
      rw [hm] at hr hi ⊢
      linear_combination (u * (n - a) + (x * c + y * d)) * hr +
        (v * (n - a) + (y * c - x * d)) * hi - (x ^ 2 + y ^ 2) * hn2
    have hv : (a * (u ^ 2 + v ^ 2 - x ^ 2 - y ^ 2) + 2 * c * (u * x + v * y) +
        2 * d * (u * y - v * x)) * m = 2 * n ^ 2 * (x ^ 2 + y ^ 2) := by
      rw [hm] at hr hi hsq ⊢
      linear_combination a * hsq + 2 * (c * x + d * y) * hr + 2 * (c * y - d * x) * hi -
        2 * (x ^ 2 + y ^ 2) * hn2
    have hxy : 0 < x ^ 2 + y ^ 2 := by positivity
    refine mul_pos (by positivity) (pos_of_mul_pos_left ?_ hm0.le)
    rw [hv]
    exact mul_pos (mul_pos two_pos (pow_pos (twistN_pos hε0) 2)) hxy
  · have hp0 : 0 < p.1 ^ 2 + p.2 ^ 2 := one_pos.trans_le hp
    simp [spinAlphaRe, spinAlphaIm, spinBetaRe, spinBetaIm, twistN, twistA, twistC, twistD,
      profile_eq_zero hp, profileSlope_eq_zero hp]
    nlinarith [mul_pos hp0 hp0, hε]

/-- **An interior twist changes the framing by two turns.**  Outside the unit disc the fields are
four times the standard normal frame turned by `(x + ε y i)²`. -/
theorem exists_normalFields_twistMap (hε : ε ^ 2 = 1) :
    ∃ N₁ N₂ : ℝ × ℝ → (ℝ × ℝ) × (ℝ × ℝ), ContDiff ℝ ∞ N₁ ∧ ContDiff ℝ ∞ N₂ ∧
      (∀ p, 0 < LinearMap.det (((fderiv ℝ (twistMap ε) p).coprod
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (N₁ p) +
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (N₂ p))).toLinearMap)) ∧
      ∀ p : ℝ × ℝ, 1 ≤ p.1 ^ 2 + p.2 ^ 2 →
        N₁ p = ((0, 0), (4 * (p.1 ^ 2 - p.2 ^ 2), -(8 * ε * (p.1 * p.2)))) ∧
        N₂ p = ((0, 0), (8 * ε * (p.1 * p.2), 4 * (p.1 ^ 2 - p.2 ^ 2))) := by
  have hε0 : ε ≠ 0 := by intro e; simp [e] at hε
  have hP := contDiff_profile
  have hS := contDiff_profileSlope
  have hA : ContDiff ℝ ∞ twistA := by unfold twistA; fun_prop
  have hC : ContDiff ℝ ∞ twistC := by unfold twistC; fun_prop
  have hD : ContDiff ℝ ∞ (twistD ε) := by unfold twistD; fun_prop
  have hN : ContDiff ℝ ∞ (twistN ε) :=
    (((hA.pow 2).add (hC.pow 2)).add (hD.pow 2)).sqrt fun p =>
      ne_of_gt (sqrt_pos.1 (twistN_pos (p := p) hε0))
  have ha : ContDiff ℝ ∞ (spinAlphaRe ε) := by unfold spinAlphaRe; fun_prop
  have hb : ContDiff ℝ ∞ (spinAlphaIm ε) := by unfold spinAlphaIm; fun_prop
  have hc : ContDiff ℝ ∞ (spinBetaRe ε) := by unfold spinBetaRe; fun_prop
  have hd : ContDiff ℝ ∞ (spinBetaIm ε) := by unfold spinBetaIm; fun_prop
  refine ⟨twistNormalOne ε, twistNormalTwo ε, by unfold twistNormalOne; fun_prop,
    by unfold twistNormalTwo; fun_prop, det_twistFields_pos hε, fun p hp => ?_⟩
  simp [twistNormalOne, twistNormalTwo, spinAlphaRe, spinAlphaIm, spinBetaRe, spinBetaIm, twistN,
    twistA, twistC, twistD, profile_eq_zero hp, profileSlope_eq_zero hp]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> first | ring1 | linear_combination -4 * p.2 ^ 2 * hε

end TopologicalFour.Immersion
