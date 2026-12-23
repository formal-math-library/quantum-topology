/-
The profile functions of the orbit picture of two strands.
-/
import Canon.Lemmas.Skein.GridAnalysis
import Canon.Lemmas.Analysis.SmoothReparam
import Canon.Lemmas.Analysis.SmoothWave

/-!
# The profile functions of the orbit picture

The orbit picture of two strands (`Canon.Lemmas.Skein.TwoStrand.Strips`) is drawn in the
coordinates `(u, v, z)` of `ℝ³` with bands of width `1/8` whose centre lines are the graphs
`v = ± profile u`.  This file collects the functions of one real variable which draw it, all at
the scale `1/8` of the rounded corner `Skein.corner`.

## Main definitions

* `Skein.TwoStrand.pos`: the rounded positive part.
* `Skein.TwoStrand.profile`: the centre line of the first strand: `|u| - 1` with the corner at
  `u = 0` rounded, and `1` for `|u| ≥ 2 + 3/16`.  The two strands cross over `u = -1` and
  `u = 1`.
* `Skein.TwoStrand.throughProfile`: the centre line of the upper strand after the two crossings
  are smoothed in the way that keeps the strands running from left to right.
* `Skein.TwoStrand.bump`: a plateau function, `1` for `u² ≤ 3` and `0` for `4 ≤ u²`.
* `Skein.TwoStrand.slope`: the slope of the profile near the two crossings, `-1` on
  `[-3/2, -1/2]` and `1` on `[1/2, 3/2]`, cut off to `0` for `5/2 ≤ |u|`; its derivative is at
  most `30` in absolute value.
-/

open scoped ContDiff

open Set SmoothReparam

noncomputable section

namespace Skein

namespace TwoStrand

/-! ### The rounded positive part -/

/-- The rounded positive part at scale `1/8`: the mean of `x` and its rounded absolute value. -/
def pos (x : ℝ) : ℝ :=
  (x + corner (1 / 8) x) / 2

/-- The rounded positive part is smooth. -/
theorem contDiff_pos : ContDiff ℝ ∞ pos :=
  (contDiff_id.add (contDiff_corner _)).div_const 2

/-- The rounded positive part vanishes for `x ≤ -3/16`. -/
theorem pos_of_le {x : ℝ} (h : x ≤ -(3 / 16)) : pos x = 0 := by
  unfold pos
  rw [corner_eq_abs (by norm_num) (by rw [abs_of_nonpos (by linarith)]; linarith),
    abs_of_nonpos (by linarith)]
  ring

/-- The rounded positive part is the identity for `3/16 ≤ x`. -/
theorem pos_of_ge {x : ℝ} (h : 3 / 16 ≤ x) : pos x = x := by
  unfold pos
  rw [corner_eq_abs (by norm_num) (by rw [abs_of_nonneg (by linarith)]; linarith),
    abs_of_nonneg (by linarith)]
  ring

/-- The rounded positive part is at least the positive part. -/
theorem max_le_pos (x : ℝ) : max x 0 ≤ pos x := by
  unfold pos
  have h := abs_le_corner (l := 1 / 8) (by norm_num) x
  rcases abs_cases x with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [max_eq_left h2]; linarith
  · rw [max_eq_right h2.le]; linarith

/-- The rounded positive part exceeds the positive part by at most `1/16`. -/
theorem pos_le (x : ℝ) : pos x ≤ max x 0 + 1 / 16 := by
  unfold pos
  have h := corner_le (l := 1 / 8) (by norm_num) x
  rcases abs_cases x with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [max_eq_left h2]; linarith
  · rw [max_eq_right h2.le]; linarith

/-! ### The profile -/

/-- The centre line of the first strand of the orbit picture: the rounded corner lowered by `1`
and levelled off at the height `1` on both sides. -/
def profile (u : ℝ) : ℝ :=
  corner (1 / 8) u - 1 - pos (u - 2) - pos (-u - 2)

/-- The profile is smooth. -/
theorem contDiff_profile : ContDiff ℝ ∞ profile :=
  ((((contDiff_corner _).sub contDiff_const).sub
    (contDiff_pos.comp (contDiff_id.sub contDiff_const))).sub
    (contDiff_pos.comp (contDiff_neg.sub contDiff_const)))

/-- The profile is even. -/
theorem profile_neg (u : ℝ) : profile (-u) = profile u := by
  unfold profile
  rw [corner_neg, neg_neg]
  ring

/-- For `|u| ≤ 29/16` the profile is the rounded corner lowered by `1`. -/
theorem profile_of_abs_le {u : ℝ} (h : |u| ≤ 29 / 16) : profile u = corner (1 / 8) u - 1 := by
  have h' := abs_le.1 h
  unfold profile
  rw [pos_of_le (by linarith), pos_of_le (by linarith)]
  ring

/-- For `3/16 ≤ |u| ≤ 29/16` the profile is `|u| - 1`. -/
theorem profile_eq_abs {u : ℝ} (h1 : 3 / 16 ≤ |u|) (h2 : |u| ≤ 29 / 16) :
    profile u = |u| - 1 := by
  rw [profile_of_abs_le h2, corner_eq_abs (by norm_num) (by linarith)]

/-- For `35/16 ≤ |u|` the profile is `1`. -/
theorem profile_of_le_abs {u : ℝ} (h : 35 / 16 ≤ |u|) : profile u = 1 := by
  wlog hu : 0 ≤ u generalizing u
  · rw [← profile_neg]
    exact this (by rwa [abs_neg]) (by linarith)
  rw [abs_of_nonneg hu] at h
  unfold profile
  rw [pos_of_ge (by linarith), pos_of_le (by linarith),
    corner_eq_abs (by norm_num) (by rw [abs_of_nonneg hu]; linarith), abs_of_nonneg hu]
  ring

/-- For `29/16 ≤ |u|` the profile lies between `3/4` and `1`. -/
theorem profile_mem_of_le_abs {u : ℝ} (h : 29 / 16 ≤ |u|) : 3 / 4 ≤ profile u ∧ profile u ≤ 1 := by
  wlog hu : 0 ≤ u generalizing u
  · rw [← profile_neg]
    exact this (by rwa [abs_neg]) (by linarith)
  rw [abs_of_nonneg hu] at h
  have h1 := max_le_pos (u - 2)
  have h2 := pos_le (u - 2)
  have e : profile u = u - 1 - pos (u - 2) := by
    unfold profile
    rw [pos_of_le (x := -u - 2) (by linarith),
      corner_eq_abs (by norm_num) (by rw [abs_of_nonneg hu]; linarith), abs_of_nonneg hu]
    ring
  rw [e]
  rcases le_total (u - 2) 0 with h3 | h3
  · rw [max_eq_right h3] at h1 h2
    constructor <;> linarith
  · rw [max_eq_left h3] at h1 h2
    constructor <;> linarith

/-- The profile lies between `-7/8` and `1`. -/
theorem profile_mem (u : ℝ) : -(7 / 8) ≤ profile u ∧ profile u ≤ 1 := by
  rcases le_total |u| (29 / 16) with h | h
  · rw [profile_of_abs_le h]
    have h1 := le_corner (l := 1 / 8) (by norm_num) u
    have h2 := corner_le (l := 1 / 8) (by norm_num) u
    constructor <;> linarith
  · have := profile_mem_of_le_abs h
    constructor <;> linarith [this.1, this.2]

/-- Where the profile is at most `1/16`, `|u| ≤ 17/16`. -/
theorem abs_le_of_profile_le {u : ℝ} (h : profile u ≤ 1 / 16) : |u| ≤ 17 / 16 := by
  rcases le_total |u| (29 / 16) with h1 | h1
  · rw [profile_of_abs_le h1] at h
    have := abs_le_corner (l := 1 / 8) (by norm_num) u
    linarith
  · have := (profile_mem_of_le_abs h1).1
    linarith

/-- Where the profile is at most `1/16` in absolute value, `|u|` is within `1/16` of `1`. -/
theorem abs_abs_sub_one_le_of_abs_profile_le {u : ℝ} (h : |profile u| ≤ 1 / 16) :
    |(|u|) - 1| ≤ 1 / 16 := by
  have h' := abs_le.1 h
  have hu := abs_le_of_profile_le h'.2
  rw [profile_of_abs_le (by linarith)] at h'
  rcases le_total (3 / 16) |u| with h1 | h1
  · rw [corner_eq_abs (by norm_num) (by linarith)] at h'
    rw [abs_le]
    constructor <;> linarith [h'.1, h'.2]
  · have := corner_le (l := 1 / 8) (by norm_num) u
    linarith [h'.1]

/-! ### The profile of the through-going strands -/

/-- The centre line of the upper strand after both crossings of the orbit picture are smoothed
so that the two strands run from left to right: the rounded corners at `u = -1` and `u = 1`
point downwards and the one at `u = 0` upwards. -/
def throughProfile (u : ℝ) : ℝ :=
  profile u + corner (1 / 8) (u + 1) + corner (1 / 8) (u - 1) - 2 * corner (1 / 8) u

/-- The profile of the through-going strands is smooth. -/
theorem contDiff_throughProfile : ContDiff ℝ ∞ throughProfile :=
  ((contDiff_profile.add ((contDiff_corner _).comp (contDiff_id.add contDiff_const))).add
    ((contDiff_corner _).comp (contDiff_id.sub contDiff_const))).sub
    (contDiff_const.mul (contDiff_corner _))

/-- The profile of the through-going strands is even. -/
theorem throughProfile_neg (u : ℝ) : throughProfile (-u) = throughProfile u := by
  unfold throughProfile
  rw [profile_neg, corner_neg, show -u + 1 = -(u - 1) by ring, corner_neg,
    show -u - 1 = -(u + 1) by ring, corner_neg]
  ring

/-- Near `u = 0` the upper through-going strand is the second strand of the orbit picture. -/
theorem throughProfile_of_abs_le {u : ℝ} (h : |u| ≤ 13 / 16) :
    throughProfile u = 1 - corner (1 / 8) u := by
  have h' := abs_le.1 h
  unfold throughProfile
  rw [profile_of_abs_le (by linarith),
    corner_eq_abs (by norm_num) (U := u + 1) (by rw [abs_of_nonneg (by linarith)]; linarith),
    corner_eq_abs (by norm_num) (U := u - 1) (by rw [abs_of_nonpos (by linarith)]; linarith),
    abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
  ring

/-- Near `u = -1` the upper through-going strand turns a rounded corner. -/
theorem throughProfile_near_neg_one {u : ℝ} (h : |u + 1| ≤ 13 / 16) :
    throughProfile u = corner (1 / 8) (u + 1) := by
  have h' := abs_le.1 h
  have hu : |u| = -u := abs_of_nonpos (by linarith)
  unfold throughProfile
  rw [profile_eq_abs (by rw [hu]; linarith) (by rw [hu]; linarith),
    corner_eq_abs (by norm_num) (U := u) (by rw [hu]; linarith),
    corner_eq_abs (by norm_num) (U := u - 1) (by rw [abs_of_nonpos (by linarith)]; linarith),
    hu, abs_of_nonpos (by linarith)]
  ring

/-- Near `u = 1` the upper through-going strand turns a rounded corner. -/
theorem throughProfile_near_one {u : ℝ} (h : |u - 1| ≤ 13 / 16) :
    throughProfile u = corner (1 / 8) (u - 1) := by
  have h1 := throughProfile_near_neg_one (u := -u) (by
    rw [show -u + 1 = -(u - 1) by ring, abs_neg]
    exact h)
  rw [throughProfile_neg, show -u + 1 = -(u - 1) by ring, corner_neg] at h1
  exact h1

/-- For `19/16 ≤ |u|` the upper through-going strand is the first strand of the orbit picture. -/
theorem throughProfile_of_le_abs {u : ℝ} (h : 19 / 16 ≤ |u|) : throughProfile u = profile u := by
  wlog hu : 0 ≤ u generalizing u
  · rw [← throughProfile_neg, ← profile_neg]
    exact this (by rwa [abs_neg]) (by linarith)
  rw [abs_of_nonneg hu] at h
  unfold throughProfile
  rw [corner_eq_abs (by norm_num) (U := u + 1) (by rw [abs_of_nonneg (by linarith)]; linarith),
    corner_eq_abs (by norm_num) (U := u - 1) (by rw [abs_of_nonneg (by linarith)]; linarith),
    corner_eq_abs (by norm_num) (U := u) (by rw [abs_of_nonneg (by linarith)]; linarith),
    abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg hu]
  ring

/-- The upper through-going strand stays at least `1/8` above the axis. -/
theorem le_throughProfile (u : ℝ) : 1 / 8 ≤ throughProfile u := by
  wlog hu : 0 ≤ u generalizing u
  · rw [← throughProfile_neg]
    exact this (-u) (by linarith)
  rcases le_total u (3 / 16) with h1 | h1
  · rw [throughProfile_of_abs_le (by rw [abs_of_nonneg hu]; linarith)]
    have := corner_le (l := 1 / 8) (by norm_num) u
    rw [abs_of_nonneg hu] at this
    linarith
  rcases le_total u (29 / 16) with h2 | h2
  · rw [throughProfile_near_one (by rw [abs_le]; constructor <;> linarith)]
    exact le_corner (by norm_num) _
  · rw [throughProfile_of_le_abs (by rw [abs_of_nonneg hu]; linarith)]
    have := (profile_mem_of_le_abs (u := u) (by rw [abs_of_nonneg hu]; linarith)).1
    linarith

/-- For `35/16 ≤ |u|` the upper through-going strand runs at the height `1`. -/
theorem throughProfile_of_le_abs' {u : ℝ} (h : 35 / 16 ≤ |u|) : throughProfile u = 1 := by
  rw [throughProfile_of_le_abs (by linarith), profile_of_le_abs h]

/-! ### The plateau -/

/-- A plateau function: `1` for `u² ≤ 3` and `0` for `4 ≤ u²`. -/
def bump (u : ℝ) : ℝ :=
  Real.smoothTransition (4 - u * u)

/-- The plateau function is smooth. -/
theorem contDiff_bump : ContDiff ℝ ∞ bump :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.mul contDiff_id))

/-- The plateau function is `1` for `|u| ≤ 3/2`. -/
theorem bump_of_abs_le {u : ℝ} (h : |u| ≤ 3 / 2) : bump u = 1 := by
  have h' := abs_le.1 h
  exact Real.smoothTransition.one_of_one_le (by nlinarith)

/-- The plateau function vanishes for `2 ≤ |u|`. -/
theorem bump_of_le_abs {u : ℝ} (h : 2 ≤ |u|) : bump u = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have := abs_mul_abs_self u
  nlinarith [abs_nonneg u]

/-- The plateau function takes its values in `[0, 1]`. -/
theorem bump_mem (u : ℝ) : 0 ≤ bump u ∧ bump u ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-! ### The slope near the crossings -/

/-- The derivative of a smooth step of length `1` is at most `15`. -/
theorem deriv_step_le (a t : ℝ) : deriv (step a (a + 1)) t ≤ 15 := by
  have h1 : HasDerivAt (fun t : ℝ => (t - a) / (a + 1 - a)) (1 / (a + 1 - a)) t :=
    ((hasDerivAt_id t).sub_const a).div_const _
  have h2 := (Real.hasDerivAt_smoothTransition ((t - a) / (a + 1 - a))).comp t h1
  have e : deriv (step a (a + 1)) t =
      deriv Real.smoothTransition ((t - a) / (a + 1 - a)) * (1 / (a + 1 - a)) := h2.deriv
  rw [e, show a + 1 - a = (1 : ℝ) by ring, div_one, one_div_one, mul_one]
  exact Real.deriv_smoothTransition_le _

/-- The slope of the profile near the two crossings: `-1` on `[-3/2, -1/2]`, `1` on
`[1/2, 3/2]`, and `0` for `5/2 ≤ |u|`. -/
def slope (u : ℝ) : ℝ :=
  2 * step (-(1 / 2)) (-(1 / 2) + 1) u - step (-(5 / 2)) (-(5 / 2) + 1) u -
    step (3 / 2) (3 / 2 + 1) u

/-- The slope function is smooth. -/
theorem contDiff_slope : ContDiff ℝ ∞ slope :=
  ((contDiff_const.mul (contDiff_step _ _)).sub (contDiff_step _ _)).sub (contDiff_step _ _)

/-- The slope function is `-1` on `[-3/2, -1/2]`. -/
theorem slope_near_neg_one {u : ℝ} (h1 : -(3 / 2) ≤ u) (h2 : u ≤ -(1 / 2)) : slope u = -1 := by
  unfold slope
  rw [step_of_le (by norm_num) h2, step_of_ge (by norm_num) (by linarith),
    step_of_le (by norm_num) (by linarith)]
  norm_num

/-- The slope function is `1` on `[1/2, 3/2]`. -/
theorem slope_near_one {u : ℝ} (h1 : 1 / 2 ≤ u) (h2 : u ≤ 3 / 2) : slope u = 1 := by
  unfold slope
  rw [step_of_ge (by norm_num) (by linarith), step_of_ge (by norm_num) (by linarith),
    step_of_le (by norm_num) h2]
  norm_num

/-- The slope function vanishes for `5/2 ≤ |u|`. -/
theorem slope_of_le_abs {u : ℝ} (h : 5 / 2 ≤ |u|) : slope u = 0 := by
  unfold slope
  rcases le_abs.1 h with h1 | h1
  · rw [step_of_ge (by norm_num) (by linarith), step_of_ge (by norm_num) (by linarith),
      step_of_ge (by norm_num) (by linarith)]
    norm_num
  · rw [step_of_le (by norm_num) (by linarith), step_of_le (by norm_num) (by linarith),
      step_of_le (by norm_num) (by linarith)]
    norm_num

/-- The derivative of the slope function is at most `30` in absolute value. -/
theorem abs_deriv_slope_le (u : ℝ) : |deriv slope u| ≤ 30 := by
  have h1 := hasDerivAt_step (-(1 / 2)) (-(1 / 2) + 1) u
  have h2 := hasDerivAt_step (-(5 / 2)) (-(5 / 2) + 1) u
  have h3 := hasDerivAt_step (3 / 2) (3 / 2 + 1) u
  have e : deriv slope u = 2 * deriv (step (-(1 / 2)) (-(1 / 2) + 1)) u -
      deriv (step (-(5 / 2)) (-(5 / 2) + 1)) u - deriv (step (3 / 2) (3 / 2 + 1)) u :=
    (((h1.const_mul 2).sub h2).sub h3).deriv
  have b1 := deriv_step_le (-(1 / 2)) u
  have b2 := deriv_step_le (-(5 / 2)) u
  have b3 := deriv_step_le (3 / 2) u
  have n1 := deriv_step_nonneg (a := -(1 / 2)) (b := -(1 / 2) + 1) (by norm_num) u
  have n2 := deriv_step_nonneg (a := -(5 / 2)) (b := -(5 / 2) + 1) (by norm_num) u
  have n3 := deriv_step_nonneg (a := 3 / 2) (b := 3 / 2 + 1) (by norm_num) u
  rw [e, abs_le]
  rcases le_total u (-1) with hu | hu
  · rw [deriv_step_of_le (a := -(1 / 2)) (by norm_num) (by linarith),
      deriv_step_of_le (a := 3 / 2) (by norm_num) (by linarith)]
    constructor <;> linarith
  rcases le_total u 1 with hu' | hu'
  · rw [deriv_step_of_ge (a := -(5 / 2)) (by norm_num) (by linarith),
      deriv_step_of_le (a := 3 / 2) (by norm_num) (by linarith)]
    constructor <;> linarith
  · rw [deriv_step_of_ge (a := -(5 / 2)) (by norm_num) (by linarith),
      deriv_step_of_ge (a := -(1 / 2)) (by norm_num) (by linarith)]
    constructor <;> linarith

end TwoStrand

end Skein
