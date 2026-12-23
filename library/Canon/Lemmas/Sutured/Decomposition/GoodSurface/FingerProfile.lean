/-
The profiles of the finger moves.
-/
import Canon.Lemmas.Sutured.Decomposition.GoodSurface.Window
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Finger profiles

A finger profile is made of ramps which are linear where the moved levels cross the heights
`-1`, `0` and `1`.  The skew is the inverse slope on each ramp, so a skewed fibre that starts at
one of these heights keeps it, and one that starts elsewhere stays away from all three.

## Main definitions

* `Sutured.GoodSurface.rise`: a step from `0` to `4`, linear in between.
* `Sutured.GoodSurface.dipHeight`: the profile taking the level `2` below `-1`.
* `Sutured.GoodSurface.swingHeight`: the profile taking a level in `[1/4, 3/4]` above `1`, then
  below `-1`.

## Main results

* `Sutured.GoodSurface.dip_stable`, `Sutured.GoodSurface.swing_stable`: the skewed fibres keep
  their position relative to the three heights.
-/

open scoped ContDiff Topology
open Set Function Filter

noncomputable section

namespace Sutured.GoodSurface

/-- The bump of the rise. -/
def riseBump : ContDiffBump (0 : ℝ) :=
  ⟨15 / 8, 2, by norm_num, by norm_num⟩

/-- A smooth step from `0` to `4` which is `x + 2` on `[-15/8, 15/8]`. -/
def rise (x : ℝ) : ℝ :=
  riseBump x * x + 2 * (1 - riseBump x) * (Real.smoothTransition x - Real.smoothTransition (-x)) + 2

theorem contDiff_rise : ContDiff ℝ ∞ rise := by
  have h : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  exact (((riseBump.contDiff).mul contDiff_id).add
    ((contDiff_const.mul (contDiff_const.sub riseBump.contDiff)).mul
      (h.sub (h.comp contDiff_neg)))).add contDiff_const

theorem rise_of_abs_le {x : ℝ} (h : |x| ≤ 15 / 8) : rise x = x + 2 := by
  have : riseBump x = 1 :=
    riseBump.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, riseBump] using h)
  simp [rise, this]

theorem riseBump_eq_zero {x : ℝ} (h : 2 ≤ |x|) : riseBump x = 0 :=
  riseBump.zero_of_le_dist (by simpa [riseBump] using h)

theorem rise_of_le {x : ℝ} (h : x ≤ -2) : rise x = 0 := by
  rw [rise, riseBump_eq_zero (le_abs.2 (Or.inr (by linarith))),
    Real.smoothTransition.zero_of_nonpos (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith)]
  ring

theorem rise_of_ge {x : ℝ} (h : 2 ≤ x) : rise x = 4 := by
  rw [rise, riseBump_eq_zero (le_abs.2 (Or.inl h)),
    Real.smoothTransition.zero_of_nonpos (x := -x) (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith)]
  ring

theorem rise_le_of_le {x : ℝ} (h : x ≤ -15 / 8) : 0 ≤ rise x ∧ rise x ≤ 1 / 8 := by
  rcases le_or_gt x (-2) with h' | h'
  · rw [rise_of_le h']; norm_num
  have h0 : 0 ≤ riseBump x := riseBump.nonneg
  have h1 : riseBump x ≤ 1 := riseBump.le_one
  rw [rise, Real.smoothTransition.zero_of_nonpos (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith)]
  constructor <;> nlinarith

theorem le_rise_of_le {x : ℝ} (h : 15 / 8 ≤ x) : 31 / 8 ≤ rise x ∧ rise x ≤ 4 := by
  rcases le_or_gt 2 x with h' | h'
  · rw [rise_of_ge h']; norm_num
  have h0 : 0 ≤ riseBump x := riseBump.nonneg
  have h1 : riseBump x ≤ 1 := riseBump.le_one
  rw [rise, Real.smoothTransition.zero_of_nonpos (x := -x) (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith)]
  constructor <;> nlinarith

theorem rise_mem (x : ℝ) : rise x ∈ Icc (0 : ℝ) 4 := by
  rcases le_or_gt x (-15 / 8) with h | h
  · obtain ⟨a, b⟩ := rise_le_of_le h; exact ⟨a, by linarith⟩
  rcases le_or_gt (15 / 8) x with h' | h'
  · obtain ⟨a, b⟩ := le_rise_of_le h'; exact ⟨by linarith, b⟩
  rw [rise_of_abs_le (abs_le.2 ⟨by linarith, h'.le⟩)]
  constructor <;> linarith

/-- Where the step is linear: everywhere it takes values strictly between `1/8` and `31/8`. -/
theorem rise_eq_of_mem {x : ℝ} (h : rise x ∈ Ioo (1 / 8 : ℝ) (31 / 8)) :
    rise x = x + 2 ∧ |x| < 15 / 8 := by
  have h1 : -15 / 8 < x := not_le.1 fun hx => by linarith [(rise_le_of_le hx).2, h.1]
  have h2 : x < 15 / 8 := not_le.1 fun hx => by linarith [(le_rise_of_le hx).1, h.2]
  exact ⟨rise_of_abs_le (abs_le.2 ⟨by linarith, h2.le⟩), abs_lt.2 ⟨by linarith, h2⟩⟩

theorem hasDerivAt_rise {x : ℝ} (h : |x| < 15 / 8) : HasDerivAt rise 1 x := by
  refine ((hasDerivAt_id x).add_const 2).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds h] with y hy
  exact rise_of_abs_le (le_of_lt hy)

/-- The weight of the skew on a ramp: one where the rise is not constant. -/
def rampWeight (x : ℝ) : ℝ :=
  cutoff (x / 2)

/-- A small shift by the weight is exact on the linear part and stays near the plateaus
elsewhere. -/
theorem rise_shift {x d : ℝ} (hd : |d| ≤ 1 / 32) :
    (rampWeight x = 1 ∧ rise (x - rampWeight x * d) = rise x - d) ∨
      (rise x ≤ 3 / 16 ∧ rise (x - rampWeight x * d) ≤ 3 / 16) ∨
      (61 / 16 ≤ rise x ∧ 61 / 16 ≤ rise (x - rampWeight x * d)) := by
  have he : |rampWeight x * d| ≤ 1 / 32 := by
    rw [abs_mul, rampWeight, abs_of_nonneg (cutoff_nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (cutoff_le_one _)).trans hd
  obtain ⟨he1, he2⟩ := abs_le.1 he
  have low : ∀ y, y ≤ -15 / 8 + 1 / 16 → rise y ≤ 3 / 16 := fun y hy => by
    rcases le_or_gt y (-15 / 8) with h | h
    · linarith [(rise_le_of_le h).2]
    · rw [rise_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩)]; linarith
  have high : ∀ y, 15 / 8 - 1 / 16 ≤ y → 61 / 16 ≤ rise y := fun y hy => by
    rcases le_or_gt (15 / 8) y with h | h
    · linarith [(le_rise_of_le h).1]
    · rw [rise_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩)]; linarith
  rcases le_or_gt x (-15 / 8 + 1 / 32) with h | h
  · exact Or.inr (Or.inl ⟨low x (by linarith), low _ (by linarith)⟩)
  rcases le_or_gt (15 / 8 - 1 / 32) x with h' | h'
  · exact Or.inr (Or.inr ⟨high x (by linarith), high _ (by linarith)⟩)
  have hw : rampWeight x = 1 :=
    cutoff_eq_one (by rw [abs_le]; constructor <;> linarith)
  refine Or.inl ⟨hw, ?_⟩
  rw [hw, one_mul] at he1 he2 ⊢
  rw [rise_of_abs_le (abs_le.2 ⟨by linarith, h'.le.trans (by norm_num)⟩),
    rise_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩)]
  ring

/-- The profile taking the level `2` down to `-2` and back. -/
def dipHeight (u : ℝ) : ℝ :=
  rise (8 * u - 4) - rise (8 * u + 4)

/-- The skew of the dip. -/
def dipSkew (u : ℝ) : ℝ :=
  (rampWeight (8 * u - 4) - rampWeight (8 * u + 4)) / 8

/-- The profile taking a level in `[1/4, 3/4]` above `1`, below `-1` and back. -/
def swingHeight (u : ℝ) : ℝ :=
  rise (16 * u + 8) - 2 * rise (16 * u) + rise (16 * u - 8)

/-- The skew of the swing. -/
def swingSkew (u : ℝ) : ℝ :=
  (rampWeight (16 * u + 8) - rampWeight (16 * u) / 2 + rampWeight (16 * u - 8)) / 16

theorem dipHeight_of_nonpos {u : ℝ} (h : u ≤ 1 / 4) : dipHeight u = -rise (8 * u + 4) := by
  rw [dipHeight, rise_of_le (x := 8 * u - 4) (by linarith), zero_sub]

theorem dipHeight_of_nonneg {u : ℝ} (h : -1 / 4 ≤ u) : dipHeight u = rise (8 * u - 4) - 4 := by
  rw [dipHeight, rise_of_ge (x := 8 * u + 4) (by linarith)]

theorem swingHeight_left {u : ℝ} (h : u ≤ -1 / 8) : swingHeight u = rise (16 * u + 8) := by
  rw [swingHeight, rise_of_le (x := 16 * u) (by linarith),
    rise_of_le (x := 16 * u - 8) (by linarith)]
  ring

theorem swingHeight_middle {u : ℝ} (h : |u| ≤ 3 / 8) :
    swingHeight u = 4 - 2 * rise (16 * u) := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [swingHeight, rise_of_ge (x := 16 * u + 8) (by linarith),
    rise_of_le (x := 16 * u - 8) (by linarith)]
  ring

theorem swingHeight_right {u : ℝ} (h : 1 / 8 ≤ u) :
    swingHeight u = rise (16 * u - 8) - 4 := by
  rw [swingHeight, rise_of_ge (x := 16 * u + 8) (by linarith),
    rise_of_ge (x := 16 * u) (by linarith)]
  ring

theorem rampWeight_eq_zero {x : ℝ} (h : 4 ≤ |x|) : rampWeight x = 0 :=
  cutoff_eq_zero (by rw [abs_div, abs_two]; linarith)

theorem dipSkew_of_nonpos {u : ℝ} (h : u ≤ 0) : dipSkew u = -rampWeight (8 * u + 4) / 8 := by
  rw [dipSkew, rampWeight_eq_zero (x := 8 * u - 4) (le_abs.2 (Or.inr (by linarith))), zero_sub]

theorem dipSkew_of_nonneg {u : ℝ} (h : 0 ≤ u) : dipSkew u = rampWeight (8 * u - 4) / 8 := by
  rw [dipSkew, rampWeight_eq_zero (x := 8 * u + 4) (le_abs.2 (Or.inl (by linarith))), sub_zero]

theorem swingSkew_left {u : ℝ} (h : u ≤ -1 / 4) :
    swingSkew u = rampWeight (16 * u + 8) / 16 := by
  rw [swingSkew, rampWeight_eq_zero (x := 16 * u) (le_abs.2 (Or.inr (by linarith))),
    rampWeight_eq_zero (x := 16 * u - 8) (le_abs.2 (Or.inr (by linarith)))]
  ring

theorem swingSkew_middle {u : ℝ} (h : |u| ≤ 1 / 4) :
    swingSkew u = -rampWeight (16 * u) / 32 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [swingSkew, rampWeight_eq_zero (x := 16 * u + 8) (le_abs.2 (Or.inl (by linarith))),
    rampWeight_eq_zero (x := 16 * u - 8) (le_abs.2 (Or.inr (by linarith)))]
  ring

theorem swingSkew_right {u : ℝ} (h : 1 / 4 ≤ u) :
    swingSkew u = rampWeight (16 * u - 8) / 16 := by
  rw [swingSkew, rampWeight_eq_zero (x := 16 * u + 8) (le_abs.2 (Or.inl (by linarith))),
    rampWeight_eq_zero (x := 16 * u) (le_abs.2 (Or.inl (by linarith)))]
  ring

theorem contDiff_rampWeight : ContDiff ℝ ∞ rampWeight :=
  contDiff_cutoff.comp (contDiff_id.div_const 2)

theorem contDiff_dipHeight : ContDiff ℝ ∞ dipHeight :=
  (contDiff_rise.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).sub
    (contDiff_rise.comp ((contDiff_const.mul contDiff_id).add contDiff_const))

theorem contDiff_dipSkew : ContDiff ℝ ∞ dipSkew :=
  ((contDiff_rampWeight.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).sub
    (contDiff_rampWeight.comp ((contDiff_const.mul contDiff_id).add contDiff_const))).div_const 8

theorem contDiff_swingHeight : ContDiff ℝ ∞ swingHeight :=
  ((contDiff_rise.comp ((contDiff_const.mul contDiff_id).add contDiff_const)).sub
    (contDiff_const.mul (contDiff_rise.comp (contDiff_const.mul contDiff_id)))).add
      (contDiff_rise.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))

theorem contDiff_swingSkew : ContDiff ℝ ∞ swingSkew :=
  (((contDiff_rampWeight.comp ((contDiff_const.mul contDiff_id).add contDiff_const)).sub
    ((contDiff_rampWeight.comp (contDiff_const.mul contDiff_id)).div_const 2)).add
      (contDiff_rampWeight.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))).div_const 16

theorem dipHeight_eq_zero {u : ℝ} (h : 1 ≤ |u|) : dipHeight u = 0 := by
  rcases le_abs.1 h with h | h
  · rw [dipHeight_of_nonneg (by linarith), rise_of_ge (by linarith), sub_self]
  · rw [dipHeight_of_nonpos (by linarith), rise_of_le (by linarith), neg_zero]

theorem dipSkew_eq_zero {u : ℝ} (h : 1 ≤ |u|) : dipSkew u = 0 := by
  rcases le_abs.1 h with h | h
  · rw [dipSkew_of_nonneg (by linarith),
      rampWeight_eq_zero (le_abs.2 (Or.inl (by linarith))), zero_div]
  · rw [dipSkew_of_nonpos (by linarith),
      rampWeight_eq_zero (le_abs.2 (Or.inr (by linarith))), neg_zero, zero_div]

theorem swingHeight_eq_zero {u : ℝ} (h : 1 ≤ |u|) : swingHeight u = 0 := by
  rcases le_abs.1 h with h | h
  · rw [swingHeight_right (by linarith), rise_of_ge (by linarith), sub_self]
  · rw [swingHeight_left (by linarith), rise_of_le (by linarith)]

theorem swingSkew_eq_zero {u : ℝ} (h : 1 ≤ |u|) : swingSkew u = 0 := by
  rcases le_abs.1 h with h | h
  · rw [swingSkew_right (by linarith),
      rampWeight_eq_zero (le_abs.2 (Or.inl (by linarith))), zero_div]
  · rw [swingSkew_left (by linarith),
      rampWeight_eq_zero (le_abs.2 (Or.inr (by linarith))), zero_div]

theorem dipHeight_mem (u : ℝ) : dipHeight u ∈ Icc (-4 : ℝ) 0 := by
  rcases le_total u 0 with h | h
  · rw [dipHeight_of_nonpos (by linarith)]
    obtain ⟨a, b⟩ := rise_mem (8 * u + 4)
    constructor <;> linarith
  · rw [dipHeight_of_nonneg (by linarith)]
    obtain ⟨a, b⟩ := rise_mem (8 * u - 4)
    constructor <;> linarith

theorem swingHeight_mem (u : ℝ) : swingHeight u ∈ Icc (-4 : ℝ) 4 := by
  rcases le_or_gt u (-1 / 4) with h | h
  · rw [swingHeight_left (by linarith)]
    obtain ⟨a, b⟩ := rise_mem (16 * u + 8)
    constructor <;> linarith
  rcases le_or_gt (1 / 4) u with h' | h'
  · rw [swingHeight_right (by linarith)]
    obtain ⟨a, b⟩ := rise_mem (16 * u - 8)
    constructor <;> linarith
  · rw [swingHeight_middle (abs_le.2 ⟨by linarith, by linarith⟩)]
    obtain ⟨a, b⟩ := rise_mem (16 * u)
    constructor <;> linarith

/-- The width up to which the two profiles serve. -/
def fingerWidth : ℝ :=
  1 / (64 * (1 + cutoffSlope))

theorem fingerWidth_pos : 0 < fingerWidth := by
  have := cutoffSlope_nonneg
  unfold fingerWidth
  positivity

theorem fingerWidth_le : fingerWidth ≤ 1 / 64 := by
  have := cutoffSlope_nonneg
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

/-- The slope of a skew made of weights is at most that of the cutoff. -/
theorem abs_deriv_rampWeight_le (x : ℝ) : |deriv rampWeight x| ≤ cutoffSlope := by
  have h : HasDerivAt rampWeight (deriv cutoff (x / 2) * (1 / 2)) x :=
    ((contDiff_cutoff.differentiable (by simp)) _).hasDerivAt.comp x
      ((hasDerivAt_id x).div_const 2)
  rw [h.deriv, abs_mul]
  have := abs_deriv_cutoff_le (x / 2)
  have h2 : |(1 : ℝ) / 2| ≤ 1 := by norm_num
  exact (mul_le_of_le_one_right (abs_nonneg _) h2).trans this

theorem hasDerivAt_rampWeight_affine (a b u : ℝ) :
    HasDerivAt (fun u => rampWeight (a * u + b)) (deriv rampWeight (a * u + b) * a) u := by
  have h : HasDerivAt (fun u => a * u + b) a u := by
    simpa using ((hasDerivAt_id u).const_mul a).add_const b
  exact ((contDiff_rampWeight.differentiable (by simp)) _).hasDerivAt.comp u h

theorem skew_small_of_slope {w D : ℝ} (hw0 : 0 < w) (hw : w ≤ fingerWidth)
    (hD : |D| ≤ 4 * cutoffSlope) : 2 * w * |D| < 1 := by
  have hc := cutoffSlope_nonneg
  have hw' : 64 * (1 + cutoffSlope) * w ≤ 1 := by
    rw [fingerWidth, le_div_iff₀ (by positivity)] at hw
    linarith
  nlinarith [mul_le_mul_of_nonneg_left hD hw0.le]

theorem dipSkew_small {w : ℝ} (hw0 : 0 < w) (hw : w ≤ fingerWidth) (u : ℝ) :
    2 * w * |deriv dipSkew u| < 1 := by
  have h := ((hasDerivAt_rampWeight_affine 8 (-4) u).fun_sub
    (hasDerivAt_rampWeight_affine 8 4 u)).div_const 8
  refine skew_small_of_slope hw0 hw ?_
  rw [show dipSkew = fun u => (rampWeight (8 * u + -4) - rampWeight (8 * u + 4)) / 8 from
    funext fun u => by simp [dipSkew, sub_eq_add_neg], h.deriv]
  have a := abs_le.1 (abs_deriv_rampWeight_le (8 * u + -4))
  have b := abs_le.1 (abs_deriv_rampWeight_le (8 * u + 4))
  rw [abs_le]
  constructor <;> nlinarith [cutoffSlope_nonneg]

theorem swingSkew_small {w : ℝ} (hw0 : 0 < w) (hw : w ≤ fingerWidth) (u : ℝ) :
    2 * w * |deriv swingSkew u| < 1 := by
  have h := (((hasDerivAt_rampWeight_affine 16 8 u).fun_sub
    ((hasDerivAt_rampWeight_affine 16 0 u).div_const 2)).fun_add
      (hasDerivAt_rampWeight_affine 16 (-8) u)).div_const 16
  refine skew_small_of_slope hw0 hw ?_
  rw [show swingSkew = fun u => (rampWeight (16 * u + 8) - rampWeight (16 * u + 0) / 2 +
      rampWeight (16 * u + -8)) / 16 from funext fun u => by simp [swingSkew, sub_eq_add_neg],
    h.deriv]
  have a := abs_le.1 (abs_deriv_rampWeight_le (16 * u + 8))
  have b := abs_le.1 (abs_deriv_rampWeight_le (16 * u + 0))
  have c := abs_le.1 (abs_deriv_rampWeight_le (16 * u + -8))
  rw [abs_le]
  constructor <;> nlinarith [cutoffSlope_nonneg]

/-- Two numbers lie alike with respect to the heights `-1`, `0`, `1`: they are equal, or strictly
on the same side of each. -/
def AlikeAtWalls (a b : ℝ) : Prop :=
  a = b ∨ ∀ h ∈ ({-1, 0, 1} : Set ℝ), (a < h ∧ b < h) ∨ (h < a ∧ h < b)

theorem alikeAtWalls_of_gt {a b : ℝ} (ha : 1 < a) (hb : 1 < b) : AlikeAtWalls a b :=
  Or.inr fun h hh => Or.inr (by
    rcases hh with rfl | rfl | rfl <;> constructor <;> linarith)

theorem alikeAtWalls_of_lt {a b : ℝ} (ha : a < -1) (hb : b < -1) : AlikeAtWalls a b :=
  Or.inr fun h hh => Or.inl (by
    rcases hh with rfl | rfl | rfl <;> constructor <;> linarith)

theorem alikeAtWalls_of_mem {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) :
    AlikeAtWalls a b :=
  Or.inr fun h hh => by
    rcases hh with rfl | rfl | rfl
    · exact Or.inr ⟨by linarith [ha.1], by linarith [hb.1]⟩
    · exact Or.inr ⟨ha.1, hb.1⟩
    · exact Or.inl ⟨ha.2, hb.2⟩

theorem AlikeAtWalls.neg {a b : ℝ} (h : AlikeAtWalls a b) : AlikeAtWalls (-a) (-b) := by
  rcases h with rfl | h
  · exact Or.inl rfl
  refine Or.inr fun k hk => ?_
  have hk' : -k ∈ ({-1, 0, 1} : Set ℝ) := by rcases hk with rfl | rfl | rfl <;> simp
  rcases h _ hk' with ⟨p, q⟩ | ⟨p, q⟩
  · exact Or.inr ⟨by linarith, by linarith⟩
  · exact Or.inl ⟨by linarith, by linarith⟩

theorem dip_stable (u : ℝ) {s : ℝ} (hs : |s| ≤ 1 / 64) :
    AlikeAtWalls (2 + s + dipHeight (u - dipSkew u * s)) (2 + dipHeight u) := by
  obtain ⟨hs1, hs2⟩ := abs_le.1 hs
  have hw : ∀ x, |rampWeight x * s| ≤ 1 / 64 := fun x => by
    rw [abs_mul, rampWeight, abs_of_nonneg (cutoff_nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (cutoff_le_one _)).trans hs
  rcases le_total u 0 with hu | hu
  · obtain ⟨w1, w2⟩ := abs_le.1 (hw (8 * u + 4))
    rw [dipSkew_of_nonpos hu, dipHeight_of_nonpos (u := u) (by linarith),
      dipHeight_of_nonpos (by linarith),
      show 8 * (u - -rampWeight (8 * u + 4) / 8 * s) + 4 =
        8 * u + 4 - rampWeight (8 * u + 4) * -s by ring]
    rcases rise_shift (x := 8 * u + 4) (d := -s) (by rw [abs_neg]; linarith) with
      ⟨-, h⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · left; rw [h]; ring
    · exact alikeAtWalls_of_gt (by linarith) (by linarith)
    · exact alikeAtWalls_of_lt (by linarith) (by linarith)
  · obtain ⟨w1, w2⟩ := abs_le.1 (hw (8 * u - 4))
    rw [dipSkew_of_nonneg hu, dipHeight_of_nonneg (u := u) (by linarith),
      dipHeight_of_nonneg (by linarith),
      show 8 * (u - rampWeight (8 * u - 4) / 8 * s) - 4 =
        8 * u - 4 - rampWeight (8 * u - 4) * s by ring]
    rcases rise_shift (x := 8 * u - 4) (d := s) (by linarith) with ⟨-, h⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · left; rw [h]; ring
    · exact alikeAtWalls_of_lt (by linarith) (by linarith)
    · exact alikeAtWalls_of_gt (by linarith) (by linarith)

theorem swing_stable {c : ℝ} (hc : c ∈ Icc (1 / 4 : ℝ) (3 / 4)) (u : ℝ) {s : ℝ}
    (hs : |s| ≤ 1 / 64) :
    AlikeAtWalls (c + s + swingHeight (u - swingSkew u * s)) (c + swingHeight u) := by
  obtain ⟨hs1, hs2⟩ := abs_le.1 hs
  have hw : ∀ x, |rampWeight x * s| ≤ 1 / 64 := fun x => by
    rw [abs_mul, rampWeight, abs_of_nonneg (cutoff_nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (cutoff_le_one _)).trans hs
  rcases le_or_gt u (-1 / 4) with hu | hu
  · obtain ⟨w1, w2⟩ := abs_le.1 (hw (16 * u + 8))
    rw [swingSkew_left hu, swingHeight_left (u := u) (by linarith),
      swingHeight_left (by linarith),
      show 16 * (u - rampWeight (16 * u + 8) / 16 * s) + 8 =
        16 * u + 8 - rampWeight (16 * u + 8) * s by ring]
    have m1 := rise_mem (16 * u + 8)
    have m2 := rise_mem (16 * u + 8 - rampWeight (16 * u + 8) * s)
    rcases rise_shift (x := 16 * u + 8) (d := s) (by linarith) with ⟨-, h⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · left; rw [h]; ring
    · exact alikeAtWalls_of_mem ⟨by linarith [hc.1, m2.1], by linarith [hc.2]⟩
        ⟨by linarith [hc.1, m1.1], by linarith [hc.2]⟩
    · exact alikeAtWalls_of_gt (by linarith [hc.1]) (by linarith [hc.1])
  rcases le_or_gt (1 / 4) u with hu' | hu'
  · obtain ⟨w1, w2⟩ := abs_le.1 (hw (16 * u - 8))
    rw [swingSkew_right hu', swingHeight_right (u := u) (by linarith),
      swingHeight_right (by linarith),
      show 16 * (u - rampWeight (16 * u - 8) / 16 * s) - 8 =
        16 * u - 8 - rampWeight (16 * u - 8) * s by ring]
    have m1 := rise_mem (16 * u - 8)
    have m2 := rise_mem (16 * u - 8 - rampWeight (16 * u - 8) * s)
    rcases rise_shift (x := 16 * u - 8) (d := s) (by linarith) with ⟨-, h⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · left; rw [h]; ring
    · exact alikeAtWalls_of_lt (by linarith [hc.2]) (by linarith [hc.2])
    · exact alikeAtWalls_of_mem ⟨by linarith [hc.1], by linarith [hc.2, m2.2]⟩
        ⟨by linarith [hc.1], by linarith [hc.2, m1.2]⟩
  · obtain ⟨w1, w2⟩ := abs_le.1 (hw (16 * u))
    rw [swingSkew_middle (abs_le.2 ⟨by linarith, hu'.le⟩),
      swingHeight_middle (u := u) (abs_le.2 ⟨by linarith, by linarith⟩),
      swingHeight_middle (abs_le.2 ⟨by linarith, by linarith⟩),
      show 16 * (u - -rampWeight (16 * u) / 32 * s) =
        16 * u - rampWeight (16 * u) * (-s / 2) by ring]
    rcases rise_shift (x := 16 * u) (d := -s / 2) (by rw [abs_le]; constructor <;> linarith) with
      ⟨-, h⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · left; rw [h]; ring
    · exact alikeAtWalls_of_gt (by linarith [hc.1]) (by linarith [hc.1])
    · exact alikeAtWalls_of_lt (by linarith [hc.2]) (by linarith [hc.2])

theorem hasDerivAt_rise_affine {a b u : ℝ} (h : |a * u + b| < 15 / 8) :
    HasDerivAt (fun u => rise (a * u + b)) a u := by
  have h' : HasDerivAt (fun u => a * u + b) a u := by
    simpa using ((hasDerivAt_id u).const_mul a).add_const b
  simpa [Function.comp_def] using (hasDerivAt_rise h).comp u h'

/-- The dip is not stationary near the walls. -/
theorem dip_deriv_ne_zero {u s : ℝ} (hs : |s| ≤ 1 / 64)
    (h : 2 + s + dipHeight u ∈ ({-1, 0, 1} : Set ℝ)) : deriv dipHeight u ≠ 0 := by
  obtain ⟨hs1, hs2⟩ := abs_le.1 hs
  simp only [mem_insert_iff, mem_singleton_iff] at h
  have hI : dipHeight u + s + 2 ∈ Icc (-1 : ℝ) 1 := by
    rcases h with h | h | h <;> constructor <;> linarith [h]
  rcases le_total u 0 with hu | hu
  · have e := dipHeight_of_nonpos (u := u) (by linarith)
    obtain ⟨-, hx⟩ := rise_eq_of_mem (x := 8 * u + 4) ⟨by linarith [hI.2], by linarith [hI.1]⟩
    have hev : dipHeight =ᶠ[𝓝 u] fun u => -rise (8 * u + 4) := by
      filter_upwards [Iio_mem_nhds (show u < 1 / 4 by linarith)] with v hv
      exact dipHeight_of_nonpos hv.le
    rw [hev.deriv_eq, (hasDerivAt_rise_affine hx).fun_neg.deriv]
    norm_num
  · have e := dipHeight_of_nonneg (u := u) (by linarith)
    obtain ⟨-, hx⟩ := rise_eq_of_mem (x := 8 * u - 4) ⟨by linarith [hI.1], by linarith [hI.2]⟩
    have hev : dipHeight =ᶠ[𝓝 u] fun u => rise (8 * u + -4) - 4 := by
      filter_upwards [Ioi_mem_nhds (show -1 / 4 < u by linarith)] with v hv
      rw [dipHeight_of_nonneg hv.le, sub_eq_add_neg (8 * v)]
    rw [hev.deriv_eq,
      ((hasDerivAt_rise_affine (by rwa [← sub_eq_add_neg])).sub_const 4).deriv]
    norm_num

/-- The swing is not stationary near the walls. -/
theorem swing_deriv_ne_zero {c : ℝ} (hc : c ∈ Icc (1 / 4 : ℝ) (3 / 4)) {u s : ℝ}
    (hs : |s| ≤ 1 / 64) (h : c + s + swingHeight u ∈ ({-1, 0, 1} : Set ℝ)) :
    deriv swingHeight u ≠ 0 := by
  obtain ⟨hs1, hs2⟩ := abs_le.1 hs
  obtain ⟨hc1, hc2⟩ := hc
  simp only [mem_insert_iff, mem_singleton_iff] at h
  rcases le_or_gt u (-1 / 4) with hu | hu
  · have e := swingHeight_left (u := u) (by linarith)
    have m := rise_mem (16 * u + 8)
    have h1 : c + s + swingHeight u = 1 := by
      rcases h with h | h | h
      · linarith [m.1]
      · linarith [m.1]
      · exact h
    obtain ⟨-, hx⟩ := rise_eq_of_mem (x := 16 * u + 8) ⟨by linarith, by linarith⟩
    have hev : swingHeight =ᶠ[𝓝 u] fun u => rise (16 * u + 8) := by
      filter_upwards [Iio_mem_nhds (show u < -1 / 8 by linarith)] with v hv
      exact swingHeight_left hv.le
    rw [hev.deriv_eq, (hasDerivAt_rise_affine hx).deriv]
    norm_num
  rcases le_or_gt (1 / 4) u with hu' | hu'
  · have e := swingHeight_right (u := u) (by linarith)
    have m := rise_mem (16 * u - 8)
    have h1 : c + s + swingHeight u ∈ Icc (-1 : ℝ) 0 := by
      rcases h with h | h | h
      · constructor <;> linarith [h]
      · constructor <;> linarith [h]
      · exact absurd h (by linarith [m.2] : c + s + swingHeight u < 1).ne
    obtain ⟨-, hx⟩ := rise_eq_of_mem (x := 16 * u - 8)
      ⟨by linarith [h1.1], by linarith [h1.2]⟩
    have hev : swingHeight =ᶠ[𝓝 u] fun u => rise (16 * u + -8) - 4 := by
      filter_upwards [Ioi_mem_nhds (show 1 / 8 < u by linarith)] with v hv
      rw [swingHeight_right hv.le, sub_eq_add_neg (16 * v)]
    rw [hev.deriv_eq,
      ((hasDerivAt_rise_affine (by rwa [← sub_eq_add_neg])).sub_const 4).deriv]
    norm_num
  · have e := swingHeight_middle (u := u) (abs_le.2 ⟨by linarith, by linarith⟩)
    have h1 : c + s + swingHeight u ∈ Icc (-1 : ℝ) 1 := by
      rcases h with h | h | h <;> constructor <;> linarith [h]
    obtain ⟨-, hx⟩ := rise_eq_of_mem (x := 16 * u) ⟨by linarith [h1.2], by linarith [h1.1]⟩
    have hev : swingHeight =ᶠ[𝓝 u] fun u => 4 - 2 * rise (16 * u + 0) := by
      filter_upwards [Ioo_mem_nhds (show -3 / 8 < u by linarith) (show u < 3 / 8 by linarith)]
        with v hv
      rw [swingHeight_middle (abs_le.2 ⟨by linarith [hv.1], hv.2.le⟩), add_zero]
    rw [hev.deriv_eq,
      (((hasDerivAt_rise_affine (by rwa [add_zero])).const_mul 2).const_sub 4).deriv]
    norm_num

/-- Where the dipped level is inside the annuli it is linear. -/
theorem dip_mem_iff (u : ℝ) : 2 + dipHeight u ∈ Icc (-1 : ℝ) 1 ↔
    (u ∈ Icc (-5 / 8 : ℝ) (-3 / 8) ∧ 2 + dipHeight u = -(8 * u + 4)) ∨
      (u ∈ Icc (3 / 8 : ℝ) (5 / 8) ∧ 2 + dipHeight u = 8 * u - 4) := by
  constructor
  · rintro ⟨h1, h2⟩
    rcases le_total u 0 with hu | hu
    · have e := dipHeight_of_nonpos (u := u) (by linarith)
      obtain ⟨hr, -⟩ := rise_eq_of_mem (x := 8 * u + 4) ⟨by linarith, by linarith⟩
      exact Or.inl ⟨⟨by linarith, by linarith⟩, by linarith⟩
    · have e := dipHeight_of_nonneg (u := u) (by linarith)
      obtain ⟨hr, -⟩ := rise_eq_of_mem (x := 8 * u - 4) ⟨by linarith, by linarith⟩
      exact Or.inr ⟨⟨by linarith, by linarith⟩, by linarith⟩
  · rintro (⟨⟨a, b⟩, e⟩ | ⟨⟨a, b⟩, e⟩) <;> rw [e] <;> constructor <;> linarith

theorem dip_eq_left {u : ℝ} (h : u ∈ Icc (-5 / 8 : ℝ) (-3 / 8)) :
    2 + dipHeight u = -(8 * u + 4) := by
  rw [dipHeight_of_nonpos (by linarith [h.2]),
    rise_of_abs_le (abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩)]
  ring

theorem dip_eq_right {u : ℝ} (h : u ∈ Icc (3 / 8 : ℝ) (5 / 8)) :
    2 + dipHeight u = 8 * u - 4 := by
  rw [dipHeight_of_nonneg (by linarith [h.1]),
    rise_of_abs_le (abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩)]
  ring

/-- Where the swung level is inside the annuli. -/
theorem swing_mem_iff {c : ℝ} (hc : c ∈ Icc (1 / 4 : ℝ) (3 / 4)) (u : ℝ) :
    c + swingHeight u ∈ Icc (-1 : ℝ) 1 ↔ u ≤ (-9 - c) / 16 ∨
      u ∈ Icc ((c - 1) / 32) ((c + 1) / 32) ∨ (9 - c) / 16 ≤ u := by
  obtain ⟨hc1, hc2⟩ := hc
  constructor
  · rintro ⟨h1, h2⟩
    rcases le_or_gt u (-1 / 4) with hu | hu
    · have e := swingHeight_left (u := u) (by linarith)
      refine Or.inl ?_
      by_contra hn
      rw [not_le] at hn
      rcases le_or_gt (16 * u + 8) (15 / 8) with hx | hx
      · rw [rise_of_abs_le (abs_le.2 ⟨by linarith, hx⟩)] at e
        linarith
      · linarith [(le_rise_of_le hx.le).1]
    rcases le_or_gt (1 / 4) u with hu' | hu'
    · have e := swingHeight_right (u := u) (by linarith)
      refine Or.inr (Or.inr ?_)
      by_contra hn
      rw [not_le] at hn
      rcases le_or_gt (16 * u - 8) (-15 / 8) with hx | hx
      · linarith [(rise_le_of_le hx).2]
      · rw [rise_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩)] at e
        linarith
    · have e := swingHeight_middle (u := u) (abs_le.2 ⟨by linarith, by linarith⟩)
      obtain ⟨hr, -⟩ := rise_eq_of_mem (x := 16 * u) ⟨by linarith, by linarith⟩
      exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
  · rintro (hu | ⟨hu, hu'⟩ | hu)
    · rw [swingHeight_left (by linarith)]
      rcases le_or_gt (16 * u + 8) (-15 / 8) with hx | hx
      · obtain ⟨a, b⟩ := rise_le_of_le hx
        constructor <;> linarith
      · rw [rise_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩)]
        constructor <;> linarith
    · rw [swingHeight_middle (abs_le.2 ⟨by linarith, by linarith⟩),
        rise_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩)]
      constructor <;> linarith
    · rw [swingHeight_right (by linarith)]
      rcases le_or_gt (15 / 8) (16 * u - 8) with hx | hx
      · obtain ⟨a, b⟩ := le_rise_of_le hx
        constructor <;> linarith
      · rw [rise_of_abs_le (abs_le.2 ⟨by linarith, hx.le⟩)]
        constructor <;> linarith

/-- The only zero of the swung level before the middle and after it. -/
theorem swing_eq_zero_iff {c : ℝ} (hc : c ∈ Icc (1 / 4 : ℝ) (3 / 4)) (u : ℝ) :
    c + swingHeight u = 0 ↔ u = c / 32 ∨ u = (10 - c) / 16 := by
  obtain ⟨hc1, hc2⟩ := hc
  constructor
  · intro h
    rcases le_or_gt u (-1 / 4) with hu | hu
    · have e := swingHeight_left (u := u) (by linarith)
      linarith [(rise_mem (16 * u + 8)).1]
    rcases le_or_gt (1 / 4) u with hu' | hu'
    · have e := swingHeight_right (u := u) (by linarith)
      obtain ⟨hr, -⟩ := rise_eq_of_mem (x := 16 * u - 8) ⟨by linarith, by linarith⟩
      exact Or.inr (by linarith)
    · have e := swingHeight_middle (u := u) (abs_le.2 ⟨by linarith, by linarith⟩)
      obtain ⟨hr, -⟩ := rise_eq_of_mem (x := 16 * u) ⟨by linarith, by linarith⟩
      exact Or.inl (by linarith)
  · rintro (rfl | rfl)
    · rw [swingHeight_middle (abs_le.2 ⟨by linarith, by linarith⟩),
        rise_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩)]
      ring
    · rw [swingHeight_right (by linarith),
        rise_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩)]
      ring

theorem swing_eq_middle {c : ℝ} {u : ℝ} (h : |16 * u| ≤ 15 / 8) :
    c + swingHeight u = c - 32 * u := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [swingHeight_middle (abs_le.2 ⟨by linarith, by linarith⟩), rise_of_abs_le h]
  ring

theorem swing_eq_left_end (c : ℝ) (hc : c ∈ Icc (1 / 4 : ℝ) (3 / 4)) :
    c + swingHeight ((-9 - c) / 16) = 1 := by
  rw [swingHeight_left (by linarith [hc.1]),
    rise_of_abs_le (abs_le.2 ⟨by linarith [hc.2], by linarith [hc.1]⟩)]
  ring

theorem swing_eq_right_end (c : ℝ) (hc : c ∈ Icc (1 / 4 : ℝ) (3 / 4)) :
    c + swingHeight ((9 - c) / 16) = -1 := by
  rw [swingHeight_right (by linarith [hc.2]),
    rise_of_abs_le (abs_le.2 ⟨by linarith [hc.2], by linarith [hc.1]⟩)]
  ring

end Sutured.GoodSurface
