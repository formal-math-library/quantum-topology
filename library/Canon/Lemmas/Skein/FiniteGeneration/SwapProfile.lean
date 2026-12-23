/-
The real functions of the strip swap: a smooth trapezoid step, the connectors and their heights.
-/
import Canon.Lemmas.Skein.GridAnalysis

/-!
# The profile functions of the strip swap

The strip swap cuts a simple closed curve on a surface at two parallel strands crossing an edge
of a cut system and closes the two halves by two connectors.  In a chart in which the two strands
are the vertical lines `x = 0` and `x = 1`, everything is drawn with a few explicit smooth
functions of one real variable, collected here.

## Main definitions

* `Skein.StripSwap.trapezoid η`: a smooth step from `0` to `1` which is the identity on
  `[η, 1 - η]`.
* `Skein.StripSwap.Profile`: the constants of the construction: the half-height `d` of the
  strip, the position `x₀` of the crossing, the slope `Λ` of the connectors, the scale `c` of
  the chart at the crossing, and the margin `η`.
* `Skein.StripSwap.Profile.κ`: the connector `x = κ t`, which runs from the line `x = 1` to the
  line `x = 0` and is the straight line `x = x₀ - Λ t` in between.
* `Skein.StripSwap.Profile.χ`: a bump which is `1` for `|t| ≤ d / 2` and `0` for
  `|t| ≥ 3 d / 4`; the connectors run at the heights `± (2 - χ t)`.
* `Skein.StripSwap.fingerSign`: the height, in the standard chart of a crossing, along an arc of
  the smoothing which joins the upper strand to the lower one; `Skein.StripSwap.Profile.hA` is
  the height along the fingers.
-/

open scoped ContDiff

noncomputable section

namespace Skein.StripSwap

/-! ### The trapezoid step -/

/-- A smooth bump which is `1` on `[η, 1 - η]` and `0` outside `(0, 1)`. -/
def plateau (η x : ℝ) : ℝ :=
  Real.smoothTransition (x / η) * Real.smoothTransition ((1 - x) / η)

/-- The bump is smooth. -/
theorem contDiff_plateau (η : ℝ) : ContDiff ℝ ∞ (plateau η) :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.div_const η)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const η))

/-- The bump is nonnegative. -/
theorem plateau_nonneg (η x : ℝ) : 0 ≤ plateau η x :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

/-- The bump is at most `1`. -/
theorem plateau_le_one (η x : ℝ) : plateau η x ≤ 1 :=
  mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)

/-- The bump vanishes to the left of `0`. -/
theorem plateau_of_nonpos {η x : ℝ} (hη : 0 < η) (hx : x ≤ 0) : plateau η x = 0 := by
  unfold plateau
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hx hη.le), zero_mul]

/-- The bump vanishes to the right of `1`. -/
theorem plateau_of_one_le {η x : ℝ} (hη : 0 < η) (hx : 1 ≤ x) : plateau η x = 0 := by
  have h : Real.smoothTransition ((1 - x) / η) = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le)
  unfold plateau
  rw [h, mul_zero]

/-- The bump is `1` on `[η, 1 - η]`. -/
theorem plateau_of_mem {η x : ℝ} (hη : 0 < η) (h1 : η ≤ x) (h2 : x ≤ 1 - η) :
    plateau η x = 1 := by
  unfold plateau
  rw [Real.smoothTransition.one_of_one_le ((one_le_div hη).2 h1),
    Real.smoothTransition.one_of_one_le ((one_le_div hη).2 (by linarith)), one_mul]

/-- A smooth step from `0` to `1` which is the identity on `[η, 1 - η]`: it is at most `η` to
the left of `η` and at least `1 - η` to the right of `1 - η`. -/
def trapezoid (η x : ℝ) : ℝ :=
  plateau η x * x + (1 - plateau η x) * Real.smoothTransition ((x - η) / (1 - 2 * η))

/-- The trapezoid step is smooth. -/
theorem contDiff_trapezoid (η : ℝ) : ContDiff ℝ ∞ (trapezoid η) :=
  ((contDiff_plateau η).mul contDiff_id).add
    ((contDiff_const.sub (contDiff_plateau η)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)))

/-- The trapezoid step is the identity on `[η, 1 - η]`. -/
theorem trapezoid_of_mem {η x : ℝ} (hη : 0 < η) (h1 : η ≤ x) (h2 : x ≤ 1 - η) :
    trapezoid η x = x := by
  unfold trapezoid
  rw [plateau_of_mem hη h1 h2]
  ring

/-- To the left of `η` the trapezoid step lies between `0` and `η`. -/
theorem trapezoid_mem_of_le {η x : ℝ} (hη : 0 < η) (hη2 : 2 * η < 1) (hx : x ≤ η) :
    0 ≤ trapezoid η x ∧ trapezoid η x ≤ η := by
  have h0 : Real.smoothTransition ((x - η) / (1 - 2 * η)) = 0 :=
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  unfold trapezoid
  rw [h0, mul_zero, add_zero]
  rcases le_or_gt x 0 with hx0 | hx0
  · rw [plateau_of_nonpos hη hx0, zero_mul]
    exact ⟨le_rfl, hη.le⟩
  · have h1 := plateau_nonneg η x
    have h2 := plateau_le_one η x
    exact ⟨mul_nonneg h1 hx0.le, by nlinarith⟩

/-- To the right of `1 - η` the trapezoid step lies between `1 - η` and `1`. -/
theorem trapezoid_mem_of_ge {η x : ℝ} (hη : 0 < η) (hη2 : 2 * η < 1) (hx : 1 - η ≤ x) :
    1 - η ≤ trapezoid η x ∧ trapezoid η x ≤ 1 := by
  have h0 : Real.smoothTransition ((x - η) / (1 - 2 * η)) = 1 :=
    Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))
  unfold trapezoid
  rw [h0, mul_one]
  rcases le_or_gt 1 x with hx1 | hx1
  · rw [plateau_of_one_le hη hx1]
    constructor <;> linarith
  · have h1 := plateau_nonneg η x
    have h2 := plateau_le_one η x
    constructor <;> nlinarith

/-- The trapezoid step vanishes to the left of `0`. -/
theorem trapezoid_of_nonpos {η x : ℝ} (hη : 0 < η) (hη2 : 2 * η < 1) (hx : x ≤ 0) :
    trapezoid η x = 0 := by
  unfold trapezoid
  rw [plateau_of_nonpos hη hx, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]
  ring

/-- The trapezoid step is `1` to the right of `1`. -/
theorem trapezoid_of_one_le {η x : ℝ} (hη : 0 < η) (hη2 : 2 * η < 1) (hx : 1 ≤ x) :
    trapezoid η x = 1 := by
  unfold trapezoid
  rw [plateau_of_one_le hη hx, Real.smoothTransition.one_of_one_le
    ((one_le_div (by linarith)).2 (by linarith))]
  ring

/-- The trapezoid step takes its values in `[0, 1]`. -/
theorem trapezoid_mem (η : ℝ) {x : ℝ} (hη : 0 < η) (hη2 : 2 * η < 1) :
    0 ≤ trapezoid η x ∧ trapezoid η x ≤ 1 := by
  rcases le_or_gt x η with h1 | h1
  · obtain ⟨h, h'⟩ := trapezoid_mem_of_le hη hη2 h1
    exact ⟨h, by linarith⟩
  · rcases le_or_gt (1 - η) x with h2 | h2
    · obtain ⟨h, h'⟩ := trapezoid_mem_of_ge hη hη2 h2
      exact ⟨by linarith, h'⟩
    · rw [trapezoid_of_mem hη h1.le h2.le]
      constructor <;> linarith

/-! ### The height along an arc of a smoothing -/

/-- The height, in the standard chart of a crossing tilted so that the upper strand runs at the
level `1` and the lower strand at the level `-1`, along the arc of a smoothing that joins the
lower strand to the upper strand, as a function of the difference `v` of the two coordinates:
it is `-1` for `v ≤ -3/2` and `1` for `v ≥ 3/2`. -/
def fingerSign (v : ℝ) : ℝ :=
  hill ((v - smoothAbs v) / 2) - hill ((-v - smoothAbs v) / 2)

/-- The height along the arc is smooth. -/
theorem contDiff_fingerSign : ContDiff ℝ ∞ fingerSign :=
  (contDiff_hill.comp ((contDiff_id.sub contDiff_smoothAbs).div_const 2)).sub
    (contDiff_hill.comp ((contDiff_id.neg.sub contDiff_smoothAbs).div_const 2))

/-- The height along the arc lies between `-1` and `1`. -/
theorem abs_fingerSign_le (v : ℝ) : |fingerSign v| ≤ 1 := by
  unfold fingerSign
  rw [abs_le]
  have h1 := hill_nonneg ((v - smoothAbs v) / 2)
  have h2 := hill_le_one ((v - smoothAbs v) / 2)
  have h3 := hill_nonneg ((-v - smoothAbs v) / 2)
  have h4 := hill_le_one ((-v - smoothAbs v) / 2)
  constructor <;> linarith

/-- Far along the upper strand the height is `1`. -/
theorem fingerSign_of_ge {v : ℝ} (hv : 3 / 2 ≤ v) : fingerSign v = 1 := by
  unfold fingerSign
  have h1 : smoothAbs v = v := by
    rw [smoothAbs_eq_abs_of_le (by rw [abs_of_nonneg (by linarith)]; exact hv),
      abs_of_nonneg (by linarith)]
  rw [h1, sub_self, zero_div, hill_zero, hill_of_one_le, sub_zero]
  rw [abs_of_nonpos (by linarith)]
  linarith

/-- Far along the lower strand the height is `-1`. -/
theorem fingerSign_of_le {v : ℝ} (hv : v ≤ -(3 / 2)) : fingerSign v = -1 := by
  unfold fingerSign
  have h1 : smoothAbs v = -v := by
    rw [smoothAbs_eq_abs_of_le (by rw [abs_of_nonpos (by linarith)]; linarith),
      abs_of_nonpos (by linarith)]
  rw [h1, sub_self, zero_div, hill_zero, hill_of_one_le, zero_sub]
  rw [abs_of_nonpos (by linarith)]
  linarith

/-! ### The constants and the profile functions -/

/-- The constants of the strip swap: the half-height `d` of the strip, the position `x₀` of the
crossing of the two connectors on the edge, the slope `Λ` of the connectors, the scale `c` of the
standard chart at the crossing and the margin `η`. -/
structure Profile where
  /-- The half-height of the strip. -/
  d : ℝ
  /-- The position of the crossing of the connectors. -/
  x₀ : ℝ
  /-- The slope of the connectors. -/
  Λ : ℝ
  /-- The scale of the chart at the crossing. -/
  c : ℝ
  /-- The margin: the connectors are straight while they are further than `η` from the two
  strands. -/
  η : ℝ
  d_pos : 0 < d
  η_pos : 0 < η
  η_lt : η < x₀
  lt_η : x₀ < 1 - η
  two_le : 2 ≤ Λ * d
  c_pos : 0 < c
  c_le : 16 * c ≤ d
  c_lt_left : 8 * c * Λ < x₀ - η
  c_lt_right : 8 * c * Λ < 1 - η - x₀

namespace Profile

variable (P : Profile)

/-- The margin is less than a half. -/
theorem two_η_lt : 2 * P.η < 1 := by
  linarith [P.η_lt, P.lt_η]

/-- The slope of the connectors is positive. -/
theorem Λ_pos : 0 < P.Λ := by
  by_contra h
  have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) P.d_pos.le
  linarith [P.two_le]

/-- The connector: the curve `x = κ t` runs from the line `x = 1`, for `t ≤ -d / 2`, to the line
`x = 0`, for `t ≥ d / 2`, and is the straight line `x = x₀ - Λ t` while `η ≤ x ≤ 1 - η`. -/
def κ (t : ℝ) : ℝ :=
  trapezoid P.η (P.x₀ - P.Λ * t)

/-- The connector is smooth. -/
theorem contDiff_κ : ContDiff ℝ ∞ P.κ :=
  (contDiff_trapezoid P.η).comp (contDiff_const.sub (contDiff_const.mul contDiff_id))

/-- The connector stays between the two strands. -/
theorem κ_mem (t : ℝ) : 0 ≤ P.κ t ∧ P.κ t ≤ 1 :=
  trapezoid_mem P.η P.η_pos P.two_η_lt

/-- Below the level `-d / 2` the connector is the line `x = 1`. -/
theorem κ_of_le {t : ℝ} (ht : t ≤ -(P.d / 2)) : P.κ t = 1 := by
  refine trapezoid_of_one_le P.η_pos P.two_η_lt ?_
  have h1 : P.Λ * (P.d / 2) ≤ P.Λ * (-t) := mul_le_mul_of_nonneg_left (by linarith) P.Λ_pos.le
  nlinarith [P.two_le, P.η_lt, P.η_pos]

/-- Above the level `d / 2` the connector is the line `x = 0`. -/
theorem κ_of_ge {t : ℝ} (ht : P.d / 2 ≤ t) : P.κ t = 0 := by
  refine trapezoid_of_nonpos P.η_pos P.two_η_lt ?_
  have h1 : P.Λ * (P.d / 2) ≤ P.Λ * t := mul_le_mul_of_nonneg_left ht P.Λ_pos.le
  nlinarith [P.two_le, P.lt_η, P.η_pos]

/-- Where the straight line `x = x₀ - Λ t` lies in `[η, 1 - η]` the connector is this line. -/
theorem κ_of_mem {t : ℝ} (h1 : P.η ≤ P.x₀ - P.Λ * t) (h2 : P.x₀ - P.Λ * t ≤ 1 - P.η) :
    P.κ t = P.x₀ - P.Λ * t :=
  trapezoid_of_mem P.η_pos h1 h2

/-- Near the edge the connector is the straight line `x = x₀ - Λ t`. -/
theorem κ_of_abs_le {t : ℝ} (ht : |t| ≤ 8 * P.c) : P.κ t = P.x₀ - P.Λ * t := by
  have h1 := abs_le.1 ht
  have h2 : P.Λ * t ≤ P.Λ * (8 * P.c) := mul_le_mul_of_nonneg_left h1.2 P.Λ_pos.le
  have h3 : P.Λ * (-(8 * P.c)) ≤ P.Λ * t := mul_le_mul_of_nonneg_left h1.1 P.Λ_pos.le
  exact P.κ_of_mem (by nlinarith [P.c_lt_left]) (by nlinarith [P.c_lt_right])

/-- Where the connector is further than `η` from the line `x = 0`, the straight line is. -/
theorem lt_of_lt_κ {t : ℝ} (h : P.η < P.κ t) : P.η < P.x₀ - P.Λ * t := by
  by_contra hcon
  exact absurd (trapezoid_mem_of_le P.η_pos P.two_η_lt (not_lt.1 hcon)).2 (not_le.2 h)

/-- Where the connector is further than `η` from the line `x = 1`, the straight line is. -/
theorem lt_of_κ_lt {t : ℝ} (h : P.κ t < 1 - P.η) : P.x₀ - P.Λ * t < 1 - P.η := by
  by_contra hcon
  exact absurd (trapezoid_mem_of_ge P.η_pos P.two_η_lt (not_lt.1 hcon)).1 (not_le.2 h)

/-- Where the connector is further than `η` from both strands its slope is `-Λ`. -/
theorem hasDerivAt_κ {t : ℝ} (h1 : P.η < P.κ t) (h2 : P.κ t < 1 - P.η) :
    HasDerivAt P.κ (-P.Λ) t := by
  have h3 := P.lt_of_lt_κ h1
  have h4 := P.lt_of_κ_lt h2
  have hlin : HasDerivAt (fun t : ℝ => P.x₀ - P.Λ * t) (-P.Λ) t := by
    simpa using ((hasDerivAt_id t).const_mul P.Λ).const_sub P.x₀
  refine hlin.congr_of_eventuallyEq ?_
  have hc : ContinuousAt (fun t : ℝ => P.x₀ - P.Λ * t) t := by fun_prop
  filter_upwards [hc.eventually (lt_mem_nhds h3), hc.eventually (gt_mem_nhds h4)] with t' h5 h6
  exact P.κ_of_mem h5.le h6.le

/-- Above the edge the connector lies to the left of the crossing. -/
theorem κ_lt {t : ℝ} (ht : 0 < t) : P.κ t < P.x₀ := by
  have hΛt : 0 < P.Λ * t := mul_pos P.Λ_pos ht
  rcases le_or_gt (P.x₀ - P.Λ * t) P.η with h | h
  · exact lt_of_le_of_lt (trapezoid_mem_of_le P.η_pos P.two_η_lt h).2 P.η_lt
  · rw [P.κ_of_mem h.le (by linarith [P.lt_η])]
    linarith

/-- Below the edge the connector lies to the right of the crossing. -/
theorem lt_κ {t : ℝ} (ht : t < 0) : P.x₀ < P.κ t := by
  have hΛt : P.Λ * t < 0 := mul_neg_of_pos_of_neg P.Λ_pos ht
  rcases le_or_gt (1 - P.η) (P.x₀ - P.Λ * t) with h | h
  · exact lt_of_lt_of_le P.lt_η (trapezoid_mem_of_ge P.η_pos P.two_η_lt h).1
  · rw [P.κ_of_mem (by linarith [P.η_lt]) h.le]
    linarith

/-- A bump which is `1` for `|t| ≤ d / 2` and `0` for `|t| ≥ 3 d / 4`: the connectors run at the
heights `± (2 - χ t)`. -/
def χ (t : ℝ) : ℝ :=
  Real.smoothTransition ((3 * P.d / 4 - t) / (P.d / 4)) *
    Real.smoothTransition ((3 * P.d / 4 + t) / (P.d / 4))

/-- The height bump is smooth. -/
theorem contDiff_χ : ContDiff ℝ ∞ P.χ :=
  (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.add contDiff_id).div_const _))

/-- The height bump is at most `1`. -/
theorem χ_le_one (t : ℝ) : P.χ t ≤ 1 :=
  mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)

/-- The height bump is even. -/
theorem χ_neg (t : ℝ) : P.χ (-t) = P.χ t := by
  unfold χ
  rw [sub_neg_eq_add, ← sub_eq_add_neg, mul_comm]

/-- The height bump is `1` near the edge. -/
theorem χ_of_abs_le {t : ℝ} (ht : |t| ≤ P.d / 2) : P.χ t = 1 := by
  have h := abs_le.1 ht
  have hd := P.d_pos
  unfold χ
  rw [Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith)),
    Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith)), one_mul]

/-- The height bump vanishes near the ends of the strip. -/
theorem χ_of_le_abs {t : ℝ} (ht : 3 * P.d / 4 ≤ |t|) : P.χ t = 0 := by
  have hd := P.d_pos
  unfold χ
  rcases le_abs'.1 ht with h | h
  · rw [Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (a := 3 * P.d / 4 + t) (by linarith) (by linarith)),
      mul_zero]
  · rw [Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (a := 3 * P.d / 4 - t) (by linarith) (by linarith)),
      zero_mul]

/-- The rounded absolute value at the scale of the chart at the crossing: the fingers are the
curves `x = κ (w t)` and `x = κ (-w t)`. -/
def w (t : ℝ) : ℝ :=
  corner P.c t

/-- The rounded absolute value is smooth. -/
theorem contDiff_w : ContDiff ℝ ∞ P.w :=
  contDiff_corner P.c

/-- The rounded absolute value is at least the scale of the chart. -/
theorem c_le_w (t : ℝ) : P.c ≤ P.w t :=
  le_corner P.c_pos t

/-- The rounded absolute value is positive. -/
theorem w_pos (t : ℝ) : 0 < P.w t :=
  lt_of_lt_of_le P.c_pos (P.c_le_w t)

/-- The rounded absolute value is at least the absolute value. -/
theorem abs_le_w (t : ℝ) : |t| ≤ P.w t :=
  abs_le_corner P.c_pos t

/-- Away from the edge the rounded absolute value is the absolute value. -/
theorem w_eq_abs {t : ℝ} (ht : 3 / 2 * P.c ≤ |t|) : P.w t = |t| :=
  corner_eq_abs P.c_pos ht

/-- The height along the fingers: `-2` at the lower end, `2` at the upper end, between `-1` and
`1` where the finger has left its strand, and the height of the arc of the smoothing in the
chart at the crossing. -/
def hA (t : ℝ) : ℝ :=
  fingerSign (t / P.c) * (2 - P.χ (P.w t))

/-- The height along the fingers is smooth. -/
theorem contDiff_hA : ContDiff ℝ ∞ P.hA :=
  (contDiff_fingerSign.comp (contDiff_id.div_const P.c)).mul
    (contDiff_const.sub (P.contDiff_χ.comp P.contDiff_w))

/-- Above the chart at the crossing the height along the fingers is that of the upper
connector. -/
theorem hA_of_ge {t : ℝ} (ht : 3 / 2 * P.c ≤ t) : P.hA t = 2 - P.χ t := by
  have hc := P.c_pos
  have ht0 : 0 ≤ t := by nlinarith
  unfold hA
  rw [fingerSign_of_ge ((le_div_iff₀ hc).2 ht), one_mul,
    P.w_eq_abs (by rwa [abs_of_nonneg ht0]), abs_of_nonneg ht0]

/-- Below the chart at the crossing the height along the fingers is that of the lower
connector. -/
theorem hA_of_le {t : ℝ} (ht : t ≤ -(3 / 2 * P.c)) : P.hA t = -(2 - P.χ t) := by
  have hc := P.c_pos
  have ht0 : t ≤ 0 := by nlinarith
  unfold hA
  rw [fingerSign_of_le ((div_le_iff₀ hc).2 (by linarith)),
    P.w_eq_abs (by rw [abs_of_nonpos ht0]; linarith), abs_of_nonpos ht0, P.χ_neg]
  ring

/-- Where the rounded absolute value is at most `d / 2` the fingers run at heights between `-1`
and `1`. -/
theorem abs_hA_le {t : ℝ} (ht : P.w t ≤ P.d / 2) : |P.hA t| ≤ 1 := by
  unfold hA
  rw [P.χ_of_abs_le (by rwa [abs_of_pos (P.w_pos t)])]
  norm_num
  exact abs_fingerSign_le _

/-- Where the connector is further than `η` from both strands the level is less than `d / 2`
away from the edge. -/
theorem abs_lt_of_κ_mem {t : ℝ} (h1 : P.η < P.κ t) (h2 : P.κ t < 1 - P.η) : |t| < P.d / 2 := by
  have h3 := P.lt_of_lt_κ h1
  have h4 := P.lt_of_κ_lt h2
  have hΛ := P.Λ_pos
  rw [abs_lt]
  constructor
  · by_contra hcon
    have h5 : P.Λ * (P.d / 2) ≤ P.Λ * (-t) := mul_le_mul_of_nonneg_left (by linarith) hΛ.le
    nlinarith [P.two_le, P.η_lt, P.η_pos]
  · by_contra hcon
    have h5 : P.Λ * (P.d / 2) ≤ P.Λ * t := mul_le_mul_of_nonneg_left (by linarith) hΛ.le
    nlinarith [P.two_le, P.lt_η, P.η_pos]

/-- The scale of the chart at the crossing is small against the strip. -/
theorem c_lt_d : 3 / 2 * P.c < P.d / 2 := by
  linarith [P.c_le, P.c_pos]

/-- Away from the edge the left finger lies on the line `x = 0`. -/
theorem κ_w_of_le_abs {t : ℝ} (ht : P.d / 2 ≤ |t|) : P.κ (P.w t) = 0 :=
  P.κ_of_ge (ht.trans (P.abs_le_w t))

/-- Away from the edge the right finger lies on the line `x = 1`. -/
theorem κ_neg_w_of_le_abs {t : ℝ} (ht : P.d / 2 ≤ |t|) : P.κ (-P.w t) = 1 :=
  P.κ_of_le (neg_le_neg (ht.trans (P.abs_le_w t)))

/-- Near the upper end of the strip the fingers run at the height `2`. -/
theorem hA_of_ge' {t : ℝ} (ht : 3 * P.d / 4 ≤ t) : P.hA t = 2 := by
  have hd := P.d_pos
  rw [P.hA_of_ge (by linarith [P.c_lt_d]), P.χ_of_le_abs (by rwa [abs_of_nonneg (by linarith)])]
  ring

/-- Near the lower end of the strip the fingers run at the height `-2`. -/
theorem hA_of_le' {t : ℝ} (ht : t ≤ -(3 * P.d / 4)) : P.hA t = -2 := by
  have hd := P.d_pos
  rw [P.hA_of_le (by linarith [P.c_lt_d]),
    P.χ_of_le_abs (by rw [abs_of_nonpos (by linarith)]; linarith)]
  ring

/-- The left finger stays between the first strand and the left half of its final position. -/
theorem gA_mem {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (t : ℝ) :
    0 ≤ (1 - u) * P.κ (P.w t) ∧ (1 - u) * P.κ (P.w t) ≤ P.κ (P.w t) := by
  have h1 := (P.κ_mem (P.w t)).1
  constructor
  · exact mul_nonneg (by linarith) h1
  · nlinarith

/-- The right finger stays between the right half of its final position and the second
strand. -/
theorem gB_mem {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (t : ℝ) :
    P.κ (-P.w t) ≤ 1 - (1 - u) * (1 - P.κ (-P.w t)) ∧
      1 - (1 - u) * (1 - P.κ (-P.w t)) ≤ 1 := by
  have h1 := (P.κ_mem (-P.w t)).2
  constructor
  · nlinarith
  · nlinarith

/-- The left finger lies to the left of the crossing. -/
theorem gA_lt {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (t : ℝ) : (1 - u) * P.κ (P.w t) < P.x₀ :=
  lt_of_le_of_lt (P.gA_mem hu0 hu1 t).2 (P.κ_lt (P.w_pos t))

/-- The right finger lies to the right of the crossing. -/
theorem lt_gB {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (t : ℝ) :
    P.x₀ < 1 - (1 - u) * (1 - P.κ (-P.w t)) :=
  lt_of_lt_of_le (P.lt_κ (neg_lt_zero.2 (P.w_pos t))) (P.gB_mem hu0 hu1 t).1

/-- Where the left finger has left its strand by more than `η` it runs at heights between `-1`
and `1`. -/
theorem abs_hA_le_of_lt_gA {u t : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (h : P.η < (1 - u) * P.κ (P.w t)) : |P.hA t| ≤ 1 := by
  have h1 : P.η < P.κ (P.w t) := lt_of_lt_of_le h (P.gA_mem hu0 hu1 t).2
  have h2 : P.κ (P.w t) < 1 - P.η := lt_trans (P.κ_lt (P.w_pos t)) P.lt_η
  have h3 := P.abs_lt_of_κ_mem h1 h2
  rw [abs_of_pos (P.w_pos t)] at h3
  exact P.abs_hA_le h3.le

/-- Where the right finger has left its strand by more than `η` it runs at heights between `-1`
and `1`. -/
theorem abs_hA_le_of_gB_lt {u t : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (h : 1 - (1 - u) * (1 - P.κ (-P.w t)) < 1 - P.η) : |P.hA t| ≤ 1 := by
  have h1 : P.κ (-P.w t) < 1 - P.η := lt_of_le_of_lt (P.gB_mem hu0 hu1 t).1 h
  have h2 : P.η < P.κ (-P.w t) := lt_trans P.η_lt (P.lt_κ (neg_lt_zero.2 (P.w_pos t)))
  have h3 := P.abs_lt_of_κ_mem h2 h1
  rw [abs_neg, abs_of_pos (P.w_pos t)] at h3
  exact P.abs_hA_le h3.le

/-- The left finger depends smoothly on the time and the level. -/
theorem contDiff_gA : ContDiff ℝ ∞ fun q : ℝ × ℝ => (1 - q.1) * P.κ (P.w q.2) :=
  (contDiff_const.sub contDiff_fst).mul ((P.contDiff_κ.comp P.contDiff_w).comp contDiff_snd)

/-- The right finger depends smoothly on the time and the level. -/
theorem contDiff_gB :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => 1 - (1 - q.1) * (1 - P.κ (-P.w q.2)) :=
  contDiff_const.sub ((contDiff_const.sub contDiff_fst).mul
    (contDiff_const.sub ((P.contDiff_κ.comp P.contDiff_w.neg).comp contDiff_snd)))

end Profile

end Skein.StripSwap
