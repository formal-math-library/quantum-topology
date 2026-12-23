/-
The curve of slope (1, 2) of the punctured torus whose image under the plumbing immersion is the
kinked loop around the two holes of the twice-punctured disc.
-/
import Canon.Lemmas.Skein.TwicePuncturedDisc.PlumbingCrossing
import Canon.Lemmas.Skein.TwicePuncturedDisc.PlumbingData

/-!
# The kinked loop as the image of the curve of slope `(1, 2)`

The immersion `Skein.TwicePuncturedDisc.Plumbing.planeMap` of the plumbing of two bands sends
the curve of slope `(1, 2)` of the punctured torus to a closed curve of the twice-punctured disc
with one double point: a loop around the two holes with one kink.  This file fixes a lift
`kinkPath` of this curve to the plane and computes its image `kinkCurve`.

In a period the lift crosses the band twice.  At the first crossing, about the parameters
`t ∈ ℤ`, the angle in the band increases from `π + 19/40` to `2π + 13/40`: the image follows
the left lobe of the figure-eight curve, passes its double point at `t = 0` on the upper sheet,
and leaves the curve at the inner right foot.  The lift then runs up the vertical line at
distance `3/(80π)` to the left of the centre line of the strip, whose image is the inner arch,
of base angle `13/40`, with its top at `t = 1/4`.  At the second crossing, about
`t ∈ ℤ + 1/2`, the angle decreases from `3π + 13/40` to `2π + 19/40`: the image comes down from
the inner left foot, passes the double point at `t = 1/2` on the lower sheet, follows the right
lobe and leaves it at the outer right foot.  The lift finally runs up the vertical line at
distance `3/(80π)` to the right of the centre line, whose image is the outer arch, of base
angle `19/40`, with its top at `t = 3/4`.

## Main definitions and results

* `Skein.TwicePuncturedDisc.Plumbing.kinkSweep`,
  `Skein.TwicePuncturedDisc.Plumbing.kinkSweepBack`: the angle functions of the two crossings.
* `Skein.TwicePuncturedDisc.Plumbing.kinkPath`: the lift of the curve of slope `(1, 2)`.
* `Skein.TwicePuncturedDisc.Plumbing.kinkCurve`: its image, the kinked loop;
  `Skein.TwicePuncturedDisc.Plumbing.kinkCurve_of_abs_lt`,
  `Skein.TwicePuncturedDisc.Plumbing.kinkCurve_of_mem_Ioo_left`,
  `Skein.TwicePuncturedDisc.Plumbing.kinkCurve_of_abs_sub_lt`,
  `Skein.TwicePuncturedDisc.Plumbing.kinkCurve_of_mem_Ioo_right`: the kinked loop as the fold of
  explicit curves of the cylinder on four intervals which cover a period.
-/

open Real
open scoped ContDiff Real Topology

noncomputable section

namespace Skein.TwicePuncturedDisc.Plumbing

/-! ### The angle functions of the two crossings -/

/-- The derivative of the smooth transition vanishes on the negative numbers. -/
theorem deriv_smoothTransition_of_neg {y : ℝ} (h : y < 0) : deriv smoothTransition y = 0 := by
  have h1 : smoothTransition =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [Iio_mem_nhds h] with z hz
    exact smoothTransition.zero_of_nonpos (le_of_lt hz)
  rw [h1.deriv_eq, deriv_const]

/-- The angle function of the first crossing of the curve of slope `(1, 2)`: it increases from
`π + 19/40` for `x ≤ -1/80` to `2π + 13/40` for `x ≥ 1/80` and takes the value `2π`, the angle
of the double point of the figure-eight curve on the upper sheet, at `x = 0`. -/
def kinkSweep (x : ℝ) : ℝ :=
  2 * π + (13 / 40 + (π - 4 / 5) * smoothTransition (-160 * x)) * turn (40 * x)

/-- The amplitude of the angle function is positive. -/
theorem kinkSweep_amp_pos (x : ℝ) :
    0 < 13 / 40 + (π - 4 / 5) * smoothTransition (-160 * x) := by
  have h1 := smoothTransition.nonneg (-160 * x)
  have h2 : 0 ≤ (π - 4 / 5) * smoothTransition (-160 * x) :=
    mul_nonneg (by linarith [pi_gt_three]) h1
  linarith

/-- For `x ≥ 0` the angle is `2π + 13/40 turn (40 x)`. -/
theorem kinkSweep_of_nonneg {x : ℝ} (h : 0 ≤ x) :
    kinkSweep x = 2 * π + 13 / 40 * turn (40 * x) := by
  rw [kinkSweep, smoothTransition.zero_of_nonpos (by linarith)]
  ring

/-- For `x ≤ -1/160` the angle is `2π + (π - 19/40) turn (40 x)`. -/
theorem kinkSweep_of_le_neg {x : ℝ} (h : x ≤ -(1 / 160)) :
    kinkSweep x = 2 * π + (π - 19 / 40) * turn (40 * x) := by
  rw [kinkSweep, smoothTransition.one_of_one_le (by linarith)]
  ring

/-- At `x = 0` the angle is `2π`. -/
theorem kinkSweep_zero : kinkSweep 0 = 2 * π := by
  rw [kinkSweep_of_nonneg le_rfl, mul_zero, turn_zero]
  ring

/-- For `x ≥ 1/80` the angle is `2π + 13/40`. -/
theorem kinkSweep_of_ge {x : ℝ} (h : 1 / 80 ≤ x) : kinkSweep x = 2 * π + 13 / 40 := by
  rw [kinkSweep_of_nonneg (by linarith), turn_of_ge (by linarith)]
  ring

/-- For `x ≤ -1/80` the angle is `π + 19/40`. -/
theorem kinkSweep_of_le {x : ℝ} (h : x ≤ -(1 / 80)) : kinkSweep x = π + 19 / 40 := by
  rw [kinkSweep_of_le_neg (by linarith), turn_of_le (by linarith)]
  ring

/-- For `x ≥ 0` the angle function is the sweep from `2π - 13/40` to `2π + 13/40`. -/
theorem kinkSweep_eq_sweep_of_nonneg {x : ℝ} (h : 0 ≤ x) :
    kinkSweep x = sweep (2 * π - 13 / 40) (2 * π + 13 / 40) x := by
  rw [kinkSweep_of_nonneg h, sweep]
  ring

/-- For `x ≤ -1/160` the angle function is the sweep from `π + 19/40` to `3π - 19/40`. -/
theorem kinkSweep_eq_sweep_of_le {x : ℝ} (h : x ≤ -(1 / 160)) :
    kinkSweep x = sweep (π + 19 / 40) (3 * π - 19 / 40) x := by
  rw [kinkSweep_of_le_neg h, sweep]
  ring

/-- The angle function is smooth. -/
theorem contDiff_kinkSweep : ContDiff ℝ ∞ kinkSweep := by
  have h1 : ContDiff ℝ ∞ fun x : ℝ => smoothTransition (-160 * x) :=
    smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
  have h2 : ContDiff ℝ ∞ fun x : ℝ => turn (40 * x) :=
    contDiff_turn.comp (contDiff_const.mul contDiff_id)
  exact contDiff_const.add ((contDiff_const.add (contDiff_const.mul h1)).mul h2)

/-- The angle exceeds `2π` exactly for `x > 0`. -/
theorem two_pi_lt_kinkSweep_iff {x : ℝ} : 2 * π < kinkSweep x ↔ 0 < x := by
  have ha := kinkSweep_amp_pos x
  have h1 : 0 < turn (40 * x) ↔ 0 < x := by
    rw [turn_pos_iff]
    constructor <;> intro h <;> linarith
  rw [← h1, kinkSweep]
  constructor
  · intro h
    by_contra h0
    nlinarith
  · intro h
    nlinarith

/-- The angle is less than `2π` exactly for `x < 0`. -/
theorem kinkSweep_lt_two_pi_iff {x : ℝ} : kinkSweep x < 2 * π ↔ x < 0 := by
  have ha := kinkSweep_amp_pos x
  have h1 : 0 < turn (40 * -x) ↔ x < 0 := by
    rw [turn_pos_iff]
    constructor <;> intro h <;> linarith
  rw [← h1, show 40 * -x = -(40 * x) by ring, turn_neg, kinkSweep]
  constructor
  · intro h
    by_contra h0
    nlinarith
  · intro h
    nlinarith

/-- The derivative of the angle function. -/
theorem hasDerivAt_kinkSweep (x : ℝ) :
    HasDerivAt kinkSweep
      (-(160 * (π - 4 / 5) * deriv smoothTransition (-160 * x) * turn (40 * x)) +
        40 * (13 / 40 + (π - 4 / 5) * smoothTransition (-160 * x)) * deriv turn (40 * x)) x := by
  have hS : Differentiable ℝ smoothTransition :=
    (smoothTransition.contDiff (n := 1)).differentiable (by simp)
  have hT : Differentiable ℝ turn := contDiff_turn.differentiable (by simp)
  have d1 : HasDerivAt (fun y : ℝ => -160 * y) (-160) x := by
    simpa using (hasDerivAt_id x).const_mul (-160 : ℝ)
  have d2 : HasDerivAt (fun y : ℝ => 40 * y) 40 x := by
    simpa using (hasDerivAt_id x).const_mul (40 : ℝ)
  have e1 := (hS (-160 * x)).hasDerivAt.comp x d1
  have e2 := (hT (40 * x)).hasDerivAt.comp x d2
  have key := ((((e1.const_mul (π - 4 / 5)).const_add (13 / 40)).mul e2).const_add (2 * π))
  refine key.congr_deriv ?_
  simp only [Function.comp_apply]
  ring

/-- The derivative of the angle function is nonnegative. -/
theorem deriv_kinkSweep_nonneg (x : ℝ) : 0 ≤ deriv kinkSweep x := by
  rw [(hasDerivAt_kinkSweep x).deriv]
  have ha := kinkSweep_amp_pos x
  have h1 : deriv smoothTransition (-160 * x) * turn (40 * x) ≤ 0 := by
    rcases lt_or_ge 0 x with h | h
    · rw [deriv_smoothTransition_of_neg (by linarith), zero_mul]
    · have h2 : turn (40 * x) ≤ 0 := by
        have := turn_nonneg (x := -(40 * x)) (by linarith)
        rw [turn_neg] at this
        linarith
      exact mul_nonpos_of_nonneg_of_nonpos smoothTransition.monotone.deriv_nonneg h2
  have h3 : 0 ≤ 40 * (13 / 40 + (π - 4 / 5) * smoothTransition (-160 * x)) *
      deriv turn (40 * x) := mul_nonneg (by positivity) (deriv_turn_nonneg _)
  have h4 : 0 ≤ 160 * (π - 4 / 5) := by linarith [pi_gt_three]
  nlinarith

/-- The derivative of the angle function is positive for `|x| < 1/80`. -/
theorem deriv_kinkSweep_pos {x : ℝ} (h : |x| < 1 / 80) : 0 < deriv kinkSweep x := by
  rw [(hasDerivAt_kinkSweep x).deriv]
  have ha := kinkSweep_amp_pos x
  have h1 : deriv smoothTransition (-160 * x) * turn (40 * x) ≤ 0 := by
    rcases lt_or_ge 0 x with h | h
    · rw [deriv_smoothTransition_of_neg (by linarith), zero_mul]
    · have h2 : turn (40 * x) ≤ 0 := by
        have := turn_nonneg (x := -(40 * x)) (by linarith)
        rw [turn_neg] at this
        linarith
      exact mul_nonpos_of_nonneg_of_nonpos smoothTransition.monotone.deriv_nonneg h2
  have h2 : 0 < deriv turn (40 * x) := by
    refine deriv_turn_pos ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 40)]
    linarith
  have h3 : 0 < 40 * (13 / 40 + (π - 4 / 5) * smoothTransition (-160 * x)) *
      deriv turn (40 * x) := mul_pos (by positivity) h2
  have h4 : 0 ≤ 160 * (π - 4 / 5) := by linarith [pi_gt_three]
  nlinarith

/-- The angle function is monotone. -/
theorem monotone_kinkSweep : Monotone kinkSweep :=
  monotone_of_deriv_nonneg (contDiff_kinkSweep.differentiable (by simp)) deriv_kinkSweep_nonneg

/-- The angle stays between `π + 19/40` and `2π + 13/40`. -/
theorem kinkSweep_mem (x : ℝ) : π + 19 / 40 ≤ kinkSweep x ∧ kinkSweep x ≤ 2 * π + 13 / 40 := by
  constructor
  · rw [← kinkSweep_of_le (x := min x (-(1 / 80))) (min_le_right _ _)]
    exact monotone_kinkSweep (min_le_left _ _)
  · rw [← kinkSweep_of_ge (x := max x (1 / 80)) (le_max_right _ _)]
    exact monotone_kinkSweep (le_max_left _ _)

/-- The angle function is injective on `[-1/80, 1/80]`. -/
theorem eq_of_kinkSweep_eq {x y : ℝ} (hx : |x| ≤ 1 / 80) (hy : |y| ≤ 1 / 80)
    (h : kinkSweep x = kinkSweep y) : x = y := by
  have hmono : StrictMonoOn kinkSweep (Set.Icc (-(1 / 80)) (1 / 80)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) contDiff_kinkSweep.continuous.continuousOn
      fun z hz => ?_
    rw [interior_Icc] at hz
    exact deriv_kinkSweep_pos (abs_lt.2 ⟨hz.1, hz.2⟩)
  exact hmono.injOn (abs_le.1 hx) (abs_le.1 hy) h

/-- The angle function of the second crossing of the curve of slope `(1, 2)`: the angle function
of the first crossing run backwards and turned by half a turn.  It decreases from `3π + 13/40`
for `x ≤ -1/80` to `2π + 19/40` for `x ≥ 1/80` and takes the value `3π`, the angle of the double
point of the figure-eight curve on the lower sheet, at `x = 0`. -/
def kinkSweepBack (x : ℝ) : ℝ :=
  π + kinkSweep (-x)

/-- At `x = 0` the angle of the second crossing is `3π`. -/
theorem kinkSweepBack_zero : kinkSweepBack 0 = 3 * π := by
  rw [kinkSweepBack, neg_zero, kinkSweep_zero]
  ring

/-- For `x ≤ -1/80` the angle of the second crossing is `3π + 13/40`. -/
theorem kinkSweepBack_of_le {x : ℝ} (h : x ≤ -(1 / 80)) : kinkSweepBack x = 3 * π + 13 / 40 := by
  rw [kinkSweepBack, kinkSweep_of_ge (by linarith)]
  ring

/-- For `x ≥ 1/80` the angle of the second crossing is `2π + 19/40`. -/
theorem kinkSweepBack_of_ge {x : ℝ} (h : 1 / 80 ≤ x) : kinkSweepBack x = 2 * π + 19 / 40 := by
  rw [kinkSweepBack, kinkSweep_of_le (by linarith)]
  ring

/-- The angle function of the second crossing is smooth. -/
theorem contDiff_kinkSweepBack : ContDiff ℝ ∞ kinkSweepBack :=
  contDiff_const.add (contDiff_kinkSweep.comp contDiff_neg)

/-- The derivative of the angle function of the second crossing. -/
theorem hasDerivAt_kinkSweepBack (x : ℝ) :
    HasDerivAt kinkSweepBack (-deriv kinkSweep (-x)) x := by
  have h1 : HasDerivAt kinkSweep (deriv kinkSweep (-x)) (-x) :=
    (contDiff_kinkSweep.differentiable (by simp) (-x)).hasDerivAt
  have h2 : HasDerivAt (fun y : ℝ => -y) (-1) x := hasDerivAt_neg' x
  have := (h1.comp x h2).const_add π
  refine this.congr_deriv ?_
  ring

/-- The derivative of the angle function of the second crossing is negative for
`|x| < 1/80`. -/
theorem deriv_kinkSweepBack_neg {x : ℝ} (h : |x| < 1 / 80) : deriv kinkSweepBack x < 0 := by
  rw [(hasDerivAt_kinkSweepBack x).deriv]
  have := deriv_kinkSweep_pos (x := -x) (by rwa [abs_neg])
  linarith

/-- The derivative of the angle function of the second crossing is nonpositive. -/
theorem deriv_kinkSweepBack_nonpos (x : ℝ) : deriv kinkSweepBack x ≤ 0 := by
  rw [(hasDerivAt_kinkSweepBack x).deriv]
  linarith [deriv_kinkSweep_nonneg (-x)]

/-- The angle of the second crossing stays between `2π + 19/40` and `3π + 13/40`. -/
theorem kinkSweepBack_mem (x : ℝ) :
    2 * π + 19 / 40 ≤ kinkSweepBack x ∧ kinkSweepBack x ≤ 3 * π + 13 / 40 := by
  have := kinkSweep_mem (-x)
  rw [kinkSweepBack]
  constructor <;> linarith [this.1, this.2]

/-- The angle function of the second crossing is injective on `[-1/80, 1/80]`. -/
theorem eq_of_kinkSweepBack_eq {x y : ℝ} (hx : |x| ≤ 1 / 80) (hy : |y| ≤ 1 / 80)
    (h : kinkSweepBack x = kinkSweepBack y) : x = y := by
  have := eq_of_kinkSweep_eq (x := -x) (y := -y) (by rwa [abs_neg]) (by rwa [abs_neg])
    (by unfold kinkSweepBack at h; linarith)
  linarith

/-! ### One period of the curve of slope `(1, 2)` -/

/-- One period of the curve of slope `(1, 2)`, for the parameters `x ∈ [-1/2, 3/2]`: the first
crossing of the band about `x = 0`, the vertical line `u = 3/2 - 3/(80π)`, and, one unit
higher, the second crossing about `x = 1`.  Before the first crossing it is the vertical line
`u = 1/2 + 3/(80π)` and after the second one the vertical line `u = 3/2 + 3/(80π)`. -/
def kinkArc (x : ℝ) : ℝ × ℝ :=
  crossing kinkSweep x + crossing kinkSweepBack (x - 1) - (3 / 2 - 3 / (80 * π), x - 1 / 2)

/-- One period of the curve is smooth. -/
theorem contDiff_kinkArc : ContDiff ℝ ∞ kinkArc := by
  have h1 : ContDiff ℝ ∞ fun x : ℝ => crossing kinkSweepBack (x - 1) :=
    (contDiff_crossing contDiff_kinkSweepBack).comp (contDiff_id.sub contDiff_const)
  exact ((contDiff_crossing contDiff_kinkSweep).add h1).sub
    (contDiff_const.prodMk (contDiff_id.sub contDiff_const))

/-- Up to the second crossing, the arc is the first crossing. -/
theorem kinkArc_of_le {x : ℝ} (h : x ≤ 1 - 7 / 400) : kinkArc x = crossing kinkSweep x := by
  have hpi := pi_ne_zero
  rw [kinkArc, crossing_of_le (fun y hy => kinkSweepBack_of_le hy) (x := x - 1) (by linarith)]
  ext
  · simp only [Prod.fst_add, Prod.fst_sub]
    field_simp
    ring
  · simp only [Prod.snd_add, Prod.snd_sub]
    ring

/-- From the first crossing on, the arc is the second crossing, one unit higher. -/
theorem kinkArc_of_ge {x : ℝ} (h : 7 / 400 ≤ x) :
    kinkArc x = crossing kinkSweepBack (x - 1) + (0, 1) := by
  have hpi := pi_ne_zero
  rw [kinkArc, crossing_of_ge (fun y hy => kinkSweep_of_ge hy) h]
  ext
  · simp only [Prod.fst_add, Prod.fst_sub]
    field_simp
    ring
  · simp only [Prod.snd_add, Prod.snd_sub]
    ring

/-- Between the two crossings the arc is the vertical line `u = 3/2 - 3/(80π)`. -/
theorem kinkArc_of_mem_Icc {x : ℝ} (h : 7 / 400 ≤ x) (h' : x ≤ 1 - 7 / 400) :
    kinkArc x = (3 / 2 - 3 / (80 * π), 1 / 2 + x) := by
  have hpi := pi_ne_zero
  rw [kinkArc_of_le h', crossing_of_ge (fun y hy => kinkSweep_of_ge hy) h]
  congr 1
  field_simp
  ring

/-- Before the first crossing the arc is the vertical line `u = 1/2 + 3/(80π)`. -/
theorem kinkArc_of_le_neg {x : ℝ} (h : x ≤ -(7 / 400)) :
    kinkArc x = (1 / 2 + 3 / (80 * π), 1 / 2 + x) := by
  have hpi := pi_ne_zero
  rw [kinkArc_of_le (by linarith), crossing_of_le (fun y hy => kinkSweep_of_le hy) h]
  congr 1
  field_simp
  ring

/-- After the second crossing the arc is the vertical line `u = 3/2 + 3/(80π)`. -/
theorem kinkArc_of_ge_one {x : ℝ} (h : 1 + 7 / 400 ≤ x) :
    kinkArc x = (3 / 2 + 3 / (80 * π), 1 / 2 + x) := by
  have hpi := pi_ne_zero
  rw [kinkArc_of_ge (by linarith),
    crossing_of_ge (fun y hy => kinkSweepBack_of_ge hy) (x := x - 1) (by linarith)]
  ext
  · simp only [Prod.fst_add]
    field_simp
    ring
  · simp only [Prod.snd_add]
    ring

/-- The arc obeys the rule of continuation by the vector `(1, 2)` with period `2`. -/
theorem kinkArc_add_two {x : ℝ} (h : -1 + 7 / 400 ≤ x) (h' : x ≤ -(7 / 400)) :
    kinkArc (x + 2) = kinkArc x + (1, 2) := by
  rw [kinkArc_of_le_neg h', kinkArc_of_ge_one (by linarith)]
  ext
  · simp only [Prod.fst_add]
    ring
  · simp only [Prod.snd_add]
    ring

/-! ### The curve of slope `(1, 2)` and its image -/

/-- The curve of slope `(1, 2)` in the plane: the lift of a simple closed curve of the punctured
torus which crosses the band twice in a period, about the parameters `t ∈ ℤ` and `t ∈ ℤ + 1/2`,
and runs up the two vertical lines at distance `3/(80π)` from the centre line of the strip in
between. -/
def kinkPath (t : ℝ) : ℝ × ℝ :=
  periodize (fun y => kinkArc (2 * y + 1 / 2)) (1, 2) (t - 1 / 4)

/-- The rule of continuation of one period of the curve. -/
theorem kinkArc_continuation (y : ℝ) (h : -1 + 207 / 800 < y) (h' : y < -(207 / 800)) :
    kinkArc (2 * (y + 1) + 1 / 2) = kinkArc (2 * y + 1 / 2) + (1, 2) := by
  rw [show 2 * (y + 1) + 1 / 2 = 2 * y + 1 / 2 + 2 by ring]
  exact kinkArc_add_two (by linarith) (by linarith)

/-- The curve advances by `(1, 2)` in a period. -/
theorem kinkPath_add_one (t : ℝ) : kinkPath (t + 1) = kinkPath t + (1, 2) := by
  rw [kinkPath, kinkPath, show t + 1 - 1 / 4 = t - 1 / 4 + 1 by ring, periodize_add_one]

/-- For `-1/2 + 7/800 < t < 1 - 7/800` the curve is the arc at twice the parameter. -/
theorem kinkPath_eq {t : ℝ} (h : -(1 / 2) + 7 / 800 < t) (h' : t < 1 - 7 / 800) :
    kinkPath t = kinkArc (2 * t) := by
  have key := periodize_eq (c := fun y => kinkArc (2 * y + 1 / 2)) (w := (1, 2))
    (r := 207 / 800) (by norm_num) kinkArc_continuation (s := t - 1 / 4) (n := 0) (by
      rw [Int.cast_zero, sub_zero, abs_lt]
      constructor <;> linarith)
  rw [kinkPath, key, Int.cast_zero, zero_smul, add_zero, sub_zero]
  congr 1
  ring

/-- The curve of slope `(1, 2)` is smooth. -/
theorem contDiff_kinkPath : ContDiff ℝ ∞ kinkPath := by
  have h1 : ContDiff ℝ ∞ fun y : ℝ => kinkArc (2 * y + 1 / 2) :=
    contDiff_kinkArc.comp ((contDiff_const.mul contDiff_id).add contDiff_const)
  exact (contDiff_periodize (by norm_num) (by norm_num) kinkArc_continuation h1).comp
    (contDiff_id.sub contDiff_const)

/-- The image of the curve of slope `(1, 2)` under the map of the plane: a closed curve in the
interior of the twice-punctured disc with one double point, the kinked loop around the two
holes. -/
def kinkCurve (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  planeMap (kinkPath t)

/-- The kinked loop has period `1`. -/
theorem kinkCurve_add_one (t : ℝ) : kinkCurve (t + 1) = kinkCurve t := by
  have := planeMap_add (kinkPath t) 1 2
  rw [kinkCurve, kinkPath_add_one, kinkCurve]
  simpa using this

/-- **The kinked loop near the double point, upper sheet.**  For `|t| < 1/8` the point of
parameter `t` is the fold of the point of the cylinder with the angle `kinkSweep (2 t)` and the
transverse coordinate `sin (kinkSweep (2 t)) + 1/40 sin (π rise (2 t))`. -/
theorem kinkCurve_of_abs_lt {t : ℝ} (h : |t| < 1 / 8) :
    kinkCurve t =
      !₂[foldX (sin (kinkSweep (2 * t)) + 1 / 40 * sin (π * rise (2 * t))) (kinkSweep (2 * t)),
        foldY (sin (kinkSweep (2 * t)) + 1 / 40 * sin (π * rise (2 * t))) (kinkSweep (2 * t))] := by
  have h1 := abs_lt.1 h
  rw [kinkCurve, kinkPath_eq (by linarith [h1.1]) (by linarith [h1.2]),
    kinkArc_of_le (by linarith [h1.2]), planeMap_crossing kinkSweep (by
      rw [abs_mul, abs_two]
      linarith)]

/-- **The kinked loop on the inner arch.**  For `7/800 < t < 1/2 - 7/800` the point of parameter
`t` is the fold of the point of the cylinder with the transverse coordinate
`sin (13/40) + 1/40 cos (π w)` and the angle `-(13/40) turn (sin (π w))`, `w = 2 t - 1/2`. -/
theorem kinkCurve_of_mem_Ioo_left {t : ℝ} (h : 7 / 800 < t) (h' : t < 1 / 2 - 7 / 800) :
    kinkCurve t =
      !₂[foldX (sin (13 / 40) + 1 / 40 * cos (π * (2 * t - 1 / 2)))
          (-(13 / 40 * turn (sin (π * (2 * t - 1 / 2))))),
        foldY (sin (13 / 40) + 1 / 40 * cos (π * (2 * t - 1 / 2)))
          (-(13 / 40 * turn (sin (π * (2 * t - 1 / 2)))))] := by
  have hpi := pi_gt_three
  have e : kinkArc (2 * t) =
      (((1 : ℤ) : ℝ) + 1 / 2 + -(3 / (80 * π)), ((1 : ℤ) : ℝ) + (2 * t - 1 / 2)) := by
    rw [kinkArc_of_mem_Icc (by linarith) (by linarith)]
    ext
    · push_cast
      ring
    · push_cast
      ring
  have ha : |(-(3 / (80 * π)) : ℝ)| < 1 / 30 := by
    rw [abs_neg, abs_of_pos (by positivity), div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have e2 : 2 * π * -(3 / (80 * π)) + 2 / 5 = 13 / 40 := by
    field_simp
    ring
  rw [kinkCurve, kinkPath_eq (by linarith) (by linarith), e,
    planeMap_vertical 1 1 ha (abs_le.2 ⟨by linarith, by linarith⟩), e2]

/-- **The kinked loop near the double point, lower sheet.**  For `|t - 1/2| < 1/8` the point of
parameter `t` is the fold of the point of the cylinder with the angle `kinkSweepBack (2 t - 1)`
and the transverse coordinate `sin (kinkSweepBack (2 t - 1)) + 1/40 sin (π rise (2 t - 1))`. -/
theorem kinkCurve_of_abs_sub_lt {t : ℝ} (h : |t - 1 / 2| < 1 / 8) :
    kinkCurve t =
      !₂[foldX (sin (kinkSweepBack (2 * t - 1)) + 1 / 40 * sin (π * rise (2 * t - 1)))
          (kinkSweepBack (2 * t - 1)),
        foldY (sin (kinkSweepBack (2 * t - 1)) + 1 / 40 * sin (π * rise (2 * t - 1)))
          (kinkSweepBack (2 * t - 1))] := by
  have h1 := abs_lt.1 h
  have h2 := planeMap_add (crossing kinkSweepBack (2 * t - 1)) 0 1
  rw [Int.cast_zero, Int.cast_one] at h2
  rw [kinkCurve, kinkPath_eq (by linarith [h1.1]) (by linarith [h1.2]),
    kinkArc_of_ge (by linarith [h1.1]), h2, planeMap_crossing kinkSweepBack (by
      rw [abs_lt]
      constructor <;> linarith [h1.1, h1.2])]

/-- **The kinked loop on the outer arch.**  For `1/2 + 7/800 < t < 1 - 7/800` the point of
parameter `t` is the fold of the point of the cylinder with the transverse coordinate
`sin (19/40) + 1/40 cos (π w)` and the angle `-(19/40) turn (sin (π w))`, `w = 2 t - 3/2`. -/
theorem kinkCurve_of_mem_Ioo_right {t : ℝ} (h : 1 / 2 + 7 / 800 < t) (h' : t < 1 - 7 / 800) :
    kinkCurve t =
      !₂[foldX (sin (19 / 40) + 1 / 40 * cos (π * (2 * t - 3 / 2)))
          (-(19 / 40 * turn (sin (π * (2 * t - 3 / 2))))),
        foldY (sin (19 / 40) + 1 / 40 * cos (π * (2 * t - 3 / 2)))
          (-(19 / 40 * turn (sin (π * (2 * t - 3 / 2)))))] := by
  have hpi := pi_gt_three
  have e : kinkArc (2 * t) =
      (((1 : ℤ) : ℝ) + 1 / 2 + 3 / (80 * π), ((2 : ℤ) : ℝ) + (2 * t - 3 / 2)) := by
    rw [kinkArc_of_ge_one (by linarith)]
    ext
    · push_cast
      ring
    · push_cast
      ring
  have ha : |(3 / (80 * π) : ℝ)| < 1 / 30 := by
    rw [abs_of_pos (by positivity), div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have e2 : 2 * π * (3 / (80 * π)) + 2 / 5 = 19 / 40 := by
    field_simp
    ring
  rw [kinkCurve, kinkPath_eq (by linarith) (by linarith), e,
    planeMap_vertical 1 2 ha (abs_le.2 ⟨by linarith, by linarith⟩), e2]

end Skein.TwicePuncturedDisc.Plumbing
