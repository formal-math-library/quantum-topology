/-
A round profile for the smoothings of a crossing in a picture of the box.
-/
import Canon.Lemmas.Skein.BigonPicture
import Canon.Lemmas.Analysis.Staircase

/-!
# A round profile

The smoothings of a crossing in a picture (`Skein.Bigon.throughCore`, `Skein.Bigon.turnCore`)
are drawn with a profile `m`, a rounding of the absolute value with one nondegenerate minimum
and no other critical point (`Skein.Bigon.IsRoundAbs`).  This file gives one: the primitive
`Skein.Bigon.roundProfile` of the odd slope `Skein.Bigon.roundSlope t = 2 σ((t + 1) / 2) - 1`,
where `σ` is Mathlib's smooth transition, normalised to be the absolute value outside
`(-1, 1)`.

## Main results

* `Skein.Bigon.isRoundAbs_roundProfile`: `Skein.Bigon.roundProfile` is a round profile.
* `Skein.Bigon.exists_isRoundAbs`: there is a round profile.
-/

open scoped ContDiff
open MeasureTheory

noncomputable section

namespace Skein.Bigon

/-- The slope of the round profile: `2 σ((t + 1) / 2) - 1` for the smooth transition `σ`, an odd
smooth function which is `1` from `1` on and positive on the positive half-line. -/
def roundSlope (t : ℝ) : ℝ :=
  2 * Real.smoothTransition ((t + 1) / 2) - 1

/-- The slope of the round profile is smooth. -/
theorem contDiff_roundSlope : ContDiff ℝ ∞ roundSlope :=
  (contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_id.add contDiff_const).div_const 2))).sub contDiff_const

/-- The slope of the round profile is odd. -/
theorem roundSlope_neg (t : ℝ) : roundSlope (-t) = -roundSlope t := by
  unfold roundSlope
  rw [show (-t + 1) / 2 = 1 - (t + 1) / 2 by ring, Real.smoothTransition_one_sub]
  ring

/-- The slope of the round profile is `1` from `1` on. -/
theorem roundSlope_of_one_le {t : ℝ} (h : 1 ≤ t) : roundSlope t = 1 := by
  unfold roundSlope
  rw [Real.smoothTransition.one_of_one_le (by linarith)]
  norm_num

/-- The slope of the round profile is positive on the positive half-line. -/
theorem roundSlope_pos {t : ℝ} (h : 0 < t) : 0 < roundSlope t := by
  unfold roundSlope
  have := Real.half_lt_smoothTransition (x := (t + 1) / 2) (by linarith)
  linarith

/-- The slope of the round profile is at most `1`. -/
theorem roundSlope_le_one (t : ℝ) : roundSlope t ≤ 1 := by
  unfold roundSlope
  have := Real.smoothTransition.le_one ((t + 1) / 2)
  linarith

/-- The slope of the round profile vanishes at `0`. -/
theorem roundSlope_zero : roundSlope 0 = 0 := by
  unfold roundSlope
  rw [show ((0 : ℝ) + 1) / 2 = 1 / 2 by norm_num, Real.smoothTransition_half]
  norm_num

/-- The slope of the round profile increases at `0`. -/
theorem deriv_roundSlope_zero_pos : 0 < deriv roundSlope 0 := by
  have hd : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (1 / 2))
      (((0 : ℝ) + 1) / 2) := by
    rw [show ((0 : ℝ) + 1) / 2 = 1 / 2 by norm_num]
    exact ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt
  have hin : HasDerivAt (fun t : ℝ => (t + 1) / 2) (1 / 2) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).add_const 1).div_const 2
  have h := ((hd.comp (0 : ℝ) hin).const_mul 2).sub_const 1
  have h0 : deriv roundSlope 0 = deriv Real.smoothTransition (1 / 2) := by
    rw [show roundSlope = fun t => 2 * (Real.smoothTransition ∘ fun t : ℝ => (t + 1) / 2) t - 1
      from rfl, h.deriv]
    ring
  rw [h0]
  exact Real.deriv_smoothTransition_pos (by norm_num) (by norm_num)

/-- The integral of the slope of the round profile over `[0, 1]` is less than `1`. -/
theorem integral_roundSlope_lt_one : ∫ t in (0 : ℝ)..1, roundSlope t < 1 := by
  have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (a := 0) (b := 1) (f := roundSlope) (g := fun _ => (1 : ℝ)) one_pos
    contDiff_roundSlope.continuous.continuousOn continuousOn_const
    (fun t _ => roundSlope_le_one t) ⟨0, by simp, by rw [roundSlope_zero]; norm_num⟩
  simpa using h

/-- The round profile: the primitive of `Skein.Bigon.roundSlope` which is `1` at `1`. -/
def roundProfile (v : ℝ) : ℝ :=
  1 - (∫ t in (0 : ℝ)..1, roundSlope t) + ∫ t in (0 : ℝ)..v, roundSlope t

/-- The derivative of the round profile is its slope. -/
theorem hasDerivAt_roundProfile (v : ℝ) : HasDerivAt roundProfile (roundSlope v) v :=
  (intervalIntegral.integral_hasDerivAt_right
    (contDiff_roundSlope.continuous.intervalIntegrable 0 v)
    (contDiff_roundSlope.continuous.stronglyMeasurableAtFilter _ _)
    contDiff_roundSlope.continuous.continuousAt).const_add _

/-- The derivative of the round profile is its slope. -/
theorem deriv_roundProfile : deriv roundProfile = roundSlope :=
  funext fun v => (hasDerivAt_roundProfile v).deriv

/-- The round profile is smooth. -/
theorem contDiff_roundProfile : ContDiff ℝ ∞ roundProfile :=
  contDiff_infty_iff_deriv.2 ⟨fun v => (hasDerivAt_roundProfile v).differentiableAt, by
    rw [deriv_roundProfile]; exact contDiff_roundSlope⟩

/-- The round profile is even. -/
theorem roundProfile_neg (v : ℝ) : roundProfile (-v) = roundProfile v := by
  unfold roundProfile
  congr 1
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := v) roundSlope
  simp only [roundSlope_neg, intervalIntegral.integral_neg, neg_zero] at h
  rw [intervalIntegral.integral_symm 0 (-v)] at h
  linarith

/-- From `1` on the round profile is the identity. -/
theorem roundProfile_of_one_le {v : ℝ} (h : 1 ≤ v) : roundProfile v = v := by
  unfold roundProfile
  have hint : ∀ a b : ℝ, IntervalIntegrable roundSlope volume a b := fun a b =>
    contDiff_roundSlope.continuous.intervalIntegrable a b
  have h1 : ∫ t in (1 : ℝ)..v, roundSlope t = ∫ _ in (1 : ℝ)..v, (1 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le h] at ht
    exact roundSlope_of_one_le ht.1
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 1) (hint 1 v), h1,
    intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- Outside `(-1, 1)` the round profile is the absolute value. -/
theorem roundProfile_of_one_le_abs {v : ℝ} (h : 1 ≤ |v|) : roundProfile v = |v| := by
  rcases le_abs'.1 h with h | h
  · rw [← roundProfile_neg, roundProfile_of_one_le (by linarith), abs_of_nonpos (by linarith)]
  · rw [roundProfile_of_one_le h, abs_of_nonneg (by linarith)]

/-- The round profile is positive at `0`. -/
theorem roundProfile_zero_pos : 0 < roundProfile 0 := by
  have h := integral_roundSlope_lt_one
  unfold roundProfile
  rw [intervalIntegral.integral_same]
  linarith

/-- `Skein.Bigon.roundProfile` is a round profile: smooth, even, the absolute value outside
`(-1, 1)`, increasing on the positive half-line, with a positive nondegenerate minimum at
`0`. -/
theorem isRoundAbs_roundProfile : IsRoundAbs roundProfile := by
  refine ⟨contDiff_roundProfile, roundProfile_neg, fun v hv => roundProfile_of_one_le_abs hv,
    fun v hv => ?_, roundProfile_zero_pos, ?_⟩
  · rw [deriv_roundProfile]
    exact roundSlope_pos hv
  · rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_roundProfile]
    exact deriv_roundSlope_zero_pos

/-- **There is a round profile**: a rounding of the absolute value with one nondegenerate
minimum and no other critical point. -/
theorem exists_isRoundAbs : ∃ m : ℝ → ℝ, IsRoundAbs m :=
  ⟨roundProfile, isRoundAbs_roundProfile⟩

end Skein.Bigon
