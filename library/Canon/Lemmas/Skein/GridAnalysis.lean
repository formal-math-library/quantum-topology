import Canon.Skein.Module
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Order.Round

/-!
# Real analysis behind the standard crossing pictures

The standard crossing of the Kauffman bracket skein module and its two smoothings are drawn with
the functions `Skein.hill` and `Skein.smoothAbs`.  This file collects their elementary
properties, a lemma for gluing smooth functions along the integers, and the periodic functions
built from them: a smoothed triangle wave (the centre line of a staircase curve on a torus) and a
periodic train of hills.

## Main results

* `Skein.contDiff_glue_round`: functions `f k` which agree near the level `k + 1/2` of a
  continuous coordinate glue to a smooth function `y ↦ f (round (c y)) y`.
* `Skein.contDiff_hill`, `Skein.hill_pos_iff`, `Skein.contDiff_smoothAbs`,
  `Skein.smoothAbs_eq_abs`, `Skein.one_le_smoothAbs`, `Skein.abs_le_smoothAbs`.
* `Skein.corner l U = l * smoothAbs (U / l)`, the rounded corner at scale `l`.
* `Skein.triWave l`, the smoothed triangle wave of period `2`, and `Skein.hillWave l`, the hills
  of width `l` at the integers.
-/

open scoped ContDiff Topology

noncomputable section

namespace Skein

section Glue

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- A real number at distance less than `1/2` from an integer rounds to that integer. -/
theorem round_eq_of_abs_sub_lt {x : ℝ} {k : ℤ} (h : |x - k| < 1 / 2) : round x = k := by
  rw [abs_lt] at h
  rw [round_eq, Int.floor_eq_iff]
  constructor <;> linarith [h.1, h.2]

/-- The distance from a real number to its rounding is less than `1/2` unless the number is a
half-integer. -/
theorem abs_sub_round_lt {x : ℝ} (h : ∀ k : ℤ, x ≠ k + 1 / 2) : |x - round x| < 1 / 2 := by
  rcases (abs_sub_round x).lt_or_eq with h1 | h1
  · exact h1
  · exfalso
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.1 h1 with h2 | h2
    · exact h (round x) (by linarith)
    · exact h (round x - 1) (by push_cast; linarith)

/-- Gluing along the integers: if the smooth functions `f k`, `k : ℤ`, are such that `f k` and
`f (k + 1)` agree near every point where the continuous coordinate `c` takes the value
`k + 1/2`, then the function `y ↦ f (round (c y)) y` is smooth. -/
theorem contDiff_glue_round {n : WithTop ℕ∞} {c : X → ℝ} (hc : Continuous c) {f : ℤ → X → E}
    (hf : ∀ k, ContDiff ℝ n (f k))
    (h : ∀ (k : ℤ) (y : X), c y = k + 1 / 2 → ∀ᶠ z in 𝓝 y, f k z = f (k + 1) z) :
    ContDiff ℝ n (fun y => f (round (c y)) y) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : ∃ k : ℤ, c y = k + 1 / 2
  · obtain ⟨k, hk⟩ := hy
    have h1 : ∀ᶠ z in 𝓝 y, |c z - (k + 1 / 2)| < 1 / 2 := by
      have hcont : ContinuousAt (fun z => |c z - (k + 1 / 2)|) y :=
        (hc.continuousAt.sub continuousAt_const).abs
      have h0 : |c y - (k + 1 / 2)| < 1 / 2 := by
        rw [hk]
        norm_num
      exact hcont.eventually_lt continuousAt_const h0
    have h2 : ∀ᶠ z in 𝓝 y, f (round (c z)) z = f k z := by
      filter_upwards [h1, h k y hk] with z hz1 hz2
      rw [abs_lt] at hz1
      rcases lt_or_ge (c z) (k + 1 / 2) with hlt | hge
      · have hr : round (c z) = k := by
          rw [round_eq, Int.floor_eq_iff]
          constructor <;> linarith [hz1.1, hz1.2]
        rw [hr]
      · have hr : round (c z) = k + 1 := by
          rw [round_eq, Int.floor_eq_iff]
          push_cast
          constructor <;> linarith [hz1.1, hz1.2]
        rw [hr, hz2]
    exact (hf k).contDiffAt.congr_of_eventuallyEq h2
  · have h0 : |c y - round (c y)| < 1 / 2 := abs_sub_round_lt fun k hk => hy ⟨k, hk⟩
    have h1 : ∀ᶠ z in 𝓝 y, |c z - round (c y)| < 1 / 2 := by
      have hcont : ContinuousAt (fun z => |c z - round (c y)|) y :=
        (hc.continuousAt.sub continuousAt_const).abs
      exact hcont.eventually_lt continuousAt_const h0
    have h2 : ∀ᶠ z in 𝓝 y, f (round (c z)) z = f (round (c y)) z := by
      filter_upwards [h1] with z hz
      rw [round_eq_of_abs_sub_lt hz]
    exact (hf _).contDiffAt.congr_of_eventuallyEq h2

end Glue

section Hill

/-- The hill function is smooth. -/
theorem contDiff_hill : ContDiff ℝ ∞ hill := by
  have h : ContDiff ℝ ∞ (fun x : ℝ => Real.smoothTransition (1 - x * x)) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.mul contDiff_id))
  exact h

/-- The hill function is nonnegative. -/
theorem hill_nonneg (x : ℝ) : 0 ≤ hill x :=
  Real.smoothTransition.nonneg _

/-- The hill function is at most `1`. -/
theorem hill_le_one (x : ℝ) : hill x ≤ 1 :=
  Real.smoothTransition.le_one _

/-- The hill function is even. -/
theorem hill_neg (x : ℝ) : hill (-x) = hill x := by
  simp [hill]

/-- The hill function vanishes exactly outside the open interval `(-1, 1)`. -/
theorem hill_eq_zero_iff {x : ℝ} : hill x = 0 ↔ 1 ≤ |x| := by
  unfold hill
  rw [Real.smoothTransition.zero_iff_nonpos, ← one_le_sq_iff_one_le_abs]
  constructor <;> intro h <;> nlinarith

/-- The hill function is positive exactly on the open interval `(-1, 1)`. -/
theorem hill_pos_iff {x : ℝ} : 0 < hill x ↔ |x| < 1 := by
  rw [(hill_nonneg x).lt_iff_ne, ne_comm, Ne, hill_eq_zero_iff, not_le]

/-- The hill function vanishes at the points of absolute value at least `1`. -/
theorem hill_of_one_le {x : ℝ} (h : 1 ≤ |x|) : hill x = 0 :=
  hill_eq_zero_iff.2 h

/-- The top of the hill has height `1`. -/
theorem hill_zero : hill 0 = 1 := by
  simp [hill, Real.smoothTransition.one_of_one_le]

end Hill

section SmoothAbs

/-- The function under the square root in `smoothAbs` is at least `1`. -/
theorem one_le_smoothAbs_radicand (u : ℝ) : 1 ≤ u * u + Real.smoothTransition (2 - u * u) := by
  rcases le_total (u * u) 1 with h | h
  · rw [Real.smoothTransition.one_of_one_le (by linarith)]
    nlinarith [mul_self_nonneg u]
  · linarith [Real.smoothTransition.nonneg (2 - u * u)]

/-- The rounded absolute value is smooth. -/
theorem contDiff_smoothAbs : ContDiff ℝ ∞ smoothAbs := by
  have h1 : ContDiff ℝ ∞ (fun u : ℝ => u * u + Real.smoothTransition (2 - u * u)) :=
    (contDiff_id.mul contDiff_id).add
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.mul contDiff_id)))
  exact h1.sqrt fun u => (lt_of_lt_of_le one_pos (one_le_smoothAbs_radicand u)).ne'

/-- The square of the rounded absolute value. -/
theorem smoothAbs_mul_self (u : ℝ) :
    smoothAbs u * smoothAbs u = u * u + Real.smoothTransition (2 - u * u) :=
  Real.mul_self_sqrt (le_trans zero_le_one (one_le_smoothAbs_radicand u))

/-- The rounded absolute value is at least `1`. -/
theorem one_le_smoothAbs (u : ℝ) : 1 ≤ smoothAbs u := by
  unfold smoothAbs
  rw [show (1 : ℝ) = Real.sqrt 1 by simp]
  exact Real.sqrt_le_sqrt (one_le_smoothAbs_radicand u)

/-- The rounded absolute value is positive. -/
theorem smoothAbs_pos (u : ℝ) : 0 < smoothAbs u :=
  lt_of_lt_of_le one_pos (one_le_smoothAbs u)

/-- The rounded absolute value is even. -/
theorem smoothAbs_neg (u : ℝ) : smoothAbs (-u) = smoothAbs u := by
  simp [smoothAbs]

/-- The rounded absolute value is at least the absolute value. -/
theorem abs_le_smoothAbs (u : ℝ) : |u| ≤ smoothAbs u := by
  unfold smoothAbs
  rw [← Real.sqrt_mul_self (abs_nonneg u), abs_mul_abs_self]
  exact Real.sqrt_le_sqrt (by linarith [Real.smoothTransition.nonneg (2 - u * u)])

/-- The rounded absolute value is the absolute value away from the corner. -/
theorem smoothAbs_eq_abs {u : ℝ} (h : 2 ≤ u * u) : smoothAbs u = |u| := by
  unfold smoothAbs
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), add_zero, Real.sqrt_mul_self_eq_abs]

/-- The rounded absolute value is the absolute value at the points of absolute value at least
`3/2`. -/
theorem smoothAbs_eq_abs_of_le {u : ℝ} (h : 3 / 2 ≤ |u|) : smoothAbs u = |u| := by
  refine smoothAbs_eq_abs ?_
  rw [← abs_mul_abs_self]
  nlinarith

/-- The rounded absolute value exceeds the absolute value by at most `1`. -/
theorem smoothAbs_le (u : ℝ) : smoothAbs u ≤ |u| + 1 := by
  unfold smoothAbs
  rw [Real.sqrt_le_left (by positivity)]
  have h1 := Real.smoothTransition.le_one (2 - u * u)
  have h2 : u * u = |u| * |u| := (abs_mul_abs_self u).symm
  nlinarith [abs_nonneg u]

end SmoothAbs

section Corner

/-- The rounded corner at scale `l`: the function `U ↦ l * smoothAbs (U / l)`, which equals `|U|`
for `|U| ≥ 3 l / 2` and is at least `l` everywhere.  In the standard smoothings scaled by `l` the
centre lines of the bands are graphs of this function. -/
def corner (l U : ℝ) : ℝ :=
  l * smoothAbs (U / l)

/-- The rounded corner is smooth. -/
theorem contDiff_corner (l : ℝ) : ContDiff ℝ ∞ (corner l) :=
  contDiff_const.mul (contDiff_smoothAbs.comp (contDiff_id.div_const l))

/-- The rounded corner is even. -/
theorem corner_neg (l U : ℝ) : corner l (-U) = corner l U := by
  unfold corner
  rw [neg_div, smoothAbs_neg]

/-- The rounded corner at scale `l` is at least `l`. -/
theorem le_corner {l : ℝ} (hl : 0 < l) (U : ℝ) : l ≤ corner l U := by
  unfold corner
  nlinarith [one_le_smoothAbs (U / l)]

/-- The rounded corner is at least the absolute value. -/
theorem abs_le_corner {l : ℝ} (hl : 0 < l) (U : ℝ) : |U| ≤ corner l U := by
  unfold corner
  have h := abs_le_smoothAbs (U / l)
  rw [abs_div, abs_of_pos hl, div_le_iff₀ hl] at h
  linarith

/-- The rounded corner at scale `l` exceeds the absolute value by at most `l`. -/
theorem corner_le {l : ℝ} (hl : 0 < l) (U : ℝ) : corner l U ≤ |U| + l := by
  unfold corner
  have h := smoothAbs_le (U / l)
  rw [abs_div, abs_of_pos hl] at h
  calc l * smoothAbs (U / l) ≤ l * (|U| / l + 1) := mul_le_mul_of_nonneg_left h hl.le
    _ = |U| + l := by field_simp

/-- The rounded corner at scale `l` is the absolute value at distance at least `3 l / 2` from
the origin. -/
theorem corner_eq_abs {l : ℝ} (hl : 0 < l) {U : ℝ} (h : 3 / 2 * l ≤ |U|) : corner l U = |U| := by
  unfold corner
  rw [smoothAbs_eq_abs_of_le, abs_div, abs_of_pos hl]
  · field_simp
  · rw [abs_div, abs_of_pos hl, le_div_iff₀ hl]
    exact h

end Corner

section TriWave

/-- One period of the smoothed triangle wave: the function equal to the rounded corner near `0`,
to `1` minus the rounded corner near `1` and near `-1`, and to `|U|` in between. -/
def triBase (l U : ℝ) : ℝ :=
  corner l U - corner l (U - 1) - corner l (U + 1) + 2

/-- One period of the smoothed triangle wave is smooth. -/
theorem contDiff_triBase (l : ℝ) : ContDiff ℝ ∞ (triBase l) :=
  (((contDiff_corner l).sub ((contDiff_corner l).comp (contDiff_id.sub contDiff_const))).sub
    ((contDiff_corner l).comp (contDiff_id.add contDiff_const))).add contDiff_const

/-- Near the origin the smoothed triangle wave is the rounded corner. -/
theorem triBase_of_abs_le {l : ℝ} (hl : 0 < l) {U : ℝ} (h : |U| ≤ 1 - 3 / 2 * l) :
    triBase l U = corner l U := by
  have h' := abs_le.1 h
  unfold triBase
  rw [corner_eq_abs hl (U := U - 1) (by rw [abs_of_nonpos (by linarith)]; linarith),
    corner_eq_abs hl (U := U + 1) (by rw [abs_of_nonneg (by linarith)]; linarith),
    abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
  ring

/-- Near `1` the smoothed triangle wave is `1` minus the rounded corner. -/
theorem triBase_near_one {l : ℝ} (hl : 0 < l) {U : ℝ} (h : |U - 1| ≤ 1 - 3 / 2 * l) :
    triBase l U = 1 - corner l (U - 1) := by
  have h' := abs_le.1 h
  unfold triBase
  rw [corner_eq_abs hl (U := U) (by rw [abs_of_nonneg (by linarith)]; linarith),
    corner_eq_abs hl (U := U + 1) (by rw [abs_of_nonneg (by linarith)]; linarith),
    abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  ring

/-- Near `-1` the smoothed triangle wave is `1` minus the rounded corner. -/
theorem triBase_near_neg_one {l : ℝ} (hl : 0 < l) {U : ℝ} (h : |U + 1| ≤ 1 - 3 / 2 * l) :
    triBase l U = 1 - corner l (U + 1) := by
  have h' := abs_le.1 h
  unfold triBase
  rw [corner_eq_abs hl (U := U) (by rw [abs_of_nonpos (by linarith)]; linarith),
    corner_eq_abs hl (U := U - 1) (by rw [abs_of_nonpos (by linarith)]; linarith),
    abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
  ring

/-- The two ends of one period of the smoothed triangle wave match. -/
theorem triBase_sub_two {l : ℝ} (hl : 0 < l) {U : ℝ} (h : |U - 1| ≤ 1 - 3 / 2 * l) :
    triBase l (U - 2) = triBase l U := by
  rw [triBase_near_one hl h, triBase_near_neg_one hl (U := U - 2)
    (by rw [show U - 2 + 1 = U - 1 by ring]; exact h), show U - 2 + 1 = U - 1 by ring]

/-- The smoothed triangle wave of period `2` at scale `l`: it equals the rounded corner
`corner l` near the even integers, `1` minus the rounded corner near the odd integers, and has
slope `±1` in between.  Its graph is the centre line of a staircase curve. -/
def triWave (l U : ℝ) : ℝ :=
  triBase l (U - 2 * round (U / 2))

/-- The smoothed triangle wave is smooth. -/
theorem contDiff_triWave {l : ℝ} (hl : 0 < l) (hl' : l < 2 / 3) : ContDiff ℝ ∞ (triWave l) := by
  have key := contDiff_glue_round (n := ∞) (c := fun U : ℝ => U / 2) (continuous_id.div_const 2)
    (f := fun (k : ℤ) (U : ℝ) => triBase l (U - 2 * k))
    (fun k => (contDiff_triBase l).comp (contDiff_id.sub contDiff_const)) ?_
  · exact key
  · intro k y hy
    have hy' : y = 2 * k + 1 := by
      have : y / 2 = k + 1 / 2 := hy
      linarith
    have hev : ∀ᶠ z : ℝ in 𝓝 y, |z - 2 * (k : ℝ) - 1| < 1 - 3 / 2 * l := by
      have hcont : ContinuousAt (fun z : ℝ => |z - 2 * k - 1|) y :=
        ((continuousAt_id.sub continuousAt_const).sub continuousAt_const).abs
      have h0 : |y - 2 * k - 1| < 1 - 3 / 2 * l := by
        rw [hy']
        simp only [add_sub_cancel_left, sub_self, abs_zero]
        linarith
      exact hcont.eventually_lt continuousAt_const h0
    filter_upwards [hev] with z hz
    show triBase l (z - 2 * k) = triBase l (z - 2 * ((k + 1 : ℤ) : ℝ))
    rw [show z - 2 * ((k + 1 : ℤ) : ℝ) = z - 2 * k - 2 by push_cast; ring]
    exact (triBase_sub_two hl hz.le).symm

/-- Within distance `1` of the even integer `2 k` the smoothed triangle wave is the translate by
`2 k` of its first period. -/
theorem triWave_eq_triBase {l : ℝ} (hl : 0 < l) (hl' : l ≤ 2 / 3) (k : ℤ) {U : ℝ}
    (h : |U - 2 * k| ≤ 1) : triWave l U = triBase l (U - 2 * k) := by
  unfold triWave
  have h1 := abs_le.1 (abs_sub_round (U / 2))
  have h2 := abs_le.1 h
  have h3 : (round (U / 2) : ℝ) - k ≤ 1 := by linarith [h1.1, h1.2, h2.1, h2.2]
  have h4 : -1 ≤ (round (U / 2) : ℝ) - k := by linarith [h1.1, h1.2, h2.1, h2.2]
  have h5 : round (U / 2) - k ≤ 1 := by exact_mod_cast h3
  have h6 : -1 ≤ round (U / 2) - k := by exact_mod_cast h4
  have hcases : round (U / 2) = k - 1 ∨ round (U / 2) = k ∨ round (U / 2) = k + 1 := by omega
  rcases hcases with hm | hm | hm
  · rw [hm] at h1 ⊢
    push_cast at h1 ⊢
    have hU : U - 2 * k = -1 := by linarith [h1.1, h1.2, h2.1, h2.2]
    rw [show U - 2 * ((k : ℝ) - 1) = U - 2 * k + 2 by ring]
    have := triBase_sub_two hl (U := U - 2 * k + 2) (by rw [hU]; norm_num; linarith)
    rw [← this]
    ring_nf
  · rw [hm]
  · rw [hm] at h1 ⊢
    push_cast at h1 ⊢
    have hU : U - 2 * k = 1 := by linarith [h1.1, h1.2, h2.1, h2.2]
    rw [show U - 2 * ((k : ℝ) + 1) = U - 2 * k - 2 by ring]
    exact triBase_sub_two hl (by rw [hU]; norm_num; linarith)

/-- Near the even integer `2 k` the smoothed triangle wave is the rounded corner. -/
theorem triWave_near_even {l : ℝ} (hl : 0 < l) (hl' : l ≤ 2 / 3) (k : ℤ) {U : ℝ}
    (h : |U - 2 * k| ≤ 1 - 3 / 2 * l) : triWave l U = corner l (U - 2 * k) := by
  rw [triWave_eq_triBase hl hl' k (h.trans (by linarith)), triBase_of_abs_le hl h]

/-- Near the odd integer `2 k + 1` the smoothed triangle wave is `1` minus the rounded corner. -/
theorem triWave_near_odd {l : ℝ} (hl : 0 < l) (hl' : l ≤ 2 / 3) (k : ℤ) {U : ℝ}
    (h : |U - (2 * k + 1)| ≤ 1 - 3 / 2 * l) : triWave l U = 1 - corner l (U - (2 * k + 1)) := by
  have h' := abs_le.1 h
  rcases le_or_gt (U - 2 * k) 1 with h1 | h1
  · rw [triWave_eq_triBase hl hl' k (abs_le.2 ⟨by linarith, h1⟩),
      triBase_near_one hl (by rw [show U - 2 * k - 1 = U - (2 * k + 1) by ring]; exact h)]
    ring_nf
  · have h2 : |U - 2 * ((k + 1 : ℤ) : ℝ)| ≤ 1 := by
      push_cast
      exact abs_le.2 ⟨by linarith, by linarith⟩
    rw [triWave_eq_triBase hl hl' (k + 1) h2, triBase_near_neg_one hl
      (by push_cast; rw [show U - 2 * ((k : ℝ) + 1) + 1 = U - (2 * k + 1) by ring]; exact h)]
    push_cast
    ring_nf

/-- The smoothed triangle wave has period `2`. -/
theorem triWave_add_two_mul_int (l U : ℝ) (n : ℤ) : triWave l (U + 2 * n) = triWave l U := by
  unfold triWave
  rw [show (U + 2 * n) / 2 = U / 2 + n by ring, round_add_intCast]
  push_cast
  ring_nf

/-- The smoothed triangle wave has period `2`. -/
theorem triWave_add_two (l U : ℝ) : triWave l (U + 2) = triWave l U := by
  have := triWave_add_two_mul_int l U 1
  simpa using this

/-- The smoothed triangle wave at scale `l` takes values between `l` and `1 - l`. -/
theorem triWave_mem {l : ℝ} (hl : 0 < l) (hl' : l ≤ 1 / 4) (U : ℝ) :
    l ≤ triWave l U ∧ triWave l U ≤ 1 - l := by
  have h1 := abs_sub_round U
  rcases Int.even_or_odd' (round U) with ⟨k, hk | hk⟩
  · rw [hk] at h1
    push_cast at h1
    rw [triWave_near_even hl (by linarith) k (h1.trans (by linarith))]
    exact ⟨le_corner hl _, (corner_le hl _).trans (by linarith)⟩
  · rw [hk] at h1
    push_cast at h1
    rw [triWave_near_odd hl (by linarith) k (h1.trans (by linarith))]
    have h2 := le_corner hl (U - (2 * k + 1))
    have h3 := corner_le hl (U - (2 * k + 1))
    exact ⟨by linarith, by linarith⟩

/-- Shifting the smoothed triangle wave by half a period reflects it. -/
theorem triWave_add_one {l : ℝ} (hl : 0 < l) (hl' : l ≤ 1 / 4) (U : ℝ) :
    triWave l (U + 1) = 1 - triWave l U := by
  have h1 := abs_sub_round U
  rcases Int.even_or_odd' (round U) with ⟨k, hk | hk⟩
  · rw [hk] at h1
    push_cast at h1
    rw [triWave_near_even hl (by linarith) k (h1.trans (by linarith)),
      triWave_near_odd hl (by linarith) k (U := U + 1)
        (by rw [show U + 1 - (2 * (k : ℝ) + 1) = U - 2 * k by ring]; exact h1.trans (by linarith))]
    ring_nf
  · rw [hk] at h1
    push_cast at h1
    rw [triWave_near_odd hl (by linarith) k (h1.trans (by linarith)),
      triWave_near_even hl (by linarith) (k + 1) (U := U + 1)
        (by push_cast; rw [show U + 1 - 2 * ((k : ℝ) + 1) = U - (2 * k + 1) by ring];
            exact h1.trans (by linarith))]
    push_cast
    ring_nf

end TriWave

section HillWave

/-- The periodic train of hills of width `l`: a hill `hill ((x - k) / l)` at every integer `k`.
It gives the height of a band which crosses over, or under, a band at every integer. -/
def hillWave (l x : ℝ) : ℝ :=
  hill ((x - round x) / l)

/-- The train of hills is the hill at `k` within distance `1/2` of the integer `k`. -/
theorem hillWave_eq {l : ℝ} (hl : 0 < l) (hl' : l ≤ 1 / 2) (k : ℤ) {x : ℝ} (h : |x - k| ≤ 1 / 2) :
    hillWave l x = hill ((x - k) / l) := by
  unfold hillWave
  have h1 := abs_le.1 (abs_sub_round x)
  have h2 := abs_le.1 h
  have h3 : (round x : ℝ) - k ≤ 1 := by linarith [h1.1, h1.2, h2.1, h2.2]
  have h4 : -1 ≤ (round x : ℝ) - k := by linarith [h1.1, h1.2, h2.1, h2.2]
  have h5 : round x - k ≤ 1 := by exact_mod_cast h3
  have h6 : -1 ≤ round x - k := by exact_mod_cast h4
  have hcases : round x = k - 1 ∨ round x = k ∨ round x = k + 1 := by omega
  have hzero : ∀ y : ℝ, 1 / 2 ≤ |y| → hill (y / l) = 0 := by
    intro y hy
    refine hill_of_one_le ?_
    rw [abs_div, abs_of_pos hl, le_div_iff₀ hl]
    linarith
  rcases hcases with hm | hm | hm
  · rw [hm] at h1 ⊢
    push_cast at h1 ⊢
    have hx : x - k = -(1 / 2) := by linarith [h1.1, h1.2, h2.1, h2.2]
    rw [hzero (x - (k - 1)) (by rw [show x - ((k : ℝ) - 1) = 1 / 2 by linarith]; norm_num),
      hzero (x - k) (by rw [hx]; norm_num)]
  · rw [hm]
  · rw [hm] at h1 ⊢
    push_cast at h1 ⊢
    have hx : x - k = 1 / 2 := by linarith [h1.1, h1.2, h2.1, h2.2]
    rw [hzero (x - (k + 1)) (by rw [show x - ((k : ℝ) + 1) = -(1 / 2) by linarith]; norm_num),
      hzero (x - k) (by rw [hx]; norm_num)]

/-- The train of hills is smooth. -/
theorem contDiff_hillWave {l : ℝ} (hl : 0 < l) (hl' : l < 1 / 2) : ContDiff ℝ ∞ (hillWave l) := by
  have key := contDiff_glue_round (n := ∞) (c := fun x : ℝ => x) continuous_id
    (f := fun (k : ℤ) (x : ℝ) => hill ((x - k) / l))
    (fun k => contDiff_hill.comp ((contDiff_id.sub contDiff_const).div_const l)) ?_
  · exact key
  · intro k y hy
    have hy' : y = k + 1 / 2 := hy
    have hev : ∀ᶠ z : ℝ in 𝓝 y, |z - ((k : ℝ) + 1 / 2)| < 1 / 2 - l := by
      have hcont : ContinuousAt (fun z : ℝ => |z - (k + 1 / 2)|) y :=
        (continuousAt_id.sub continuousAt_const).abs
      have h0 : |y - (k + 1 / 2)| < 1 / 2 - l := by
        rw [hy']
        simp only [sub_self, abs_zero]
        linarith
      exact hcont.eventually_lt continuousAt_const h0
    filter_upwards [hev] with z hz
    have hz' := abs_lt.1 hz
    show hill ((z - k) / l) = hill ((z - ((k + 1 : ℤ) : ℝ)) / l)
    rw [hill_of_one_le, hill_of_one_le]
    · rw [abs_div, abs_of_pos hl, le_div_iff₀ hl, one_mul]
      push_cast
      rw [abs_of_nonpos (by linarith)]
      linarith
    · rw [abs_div, abs_of_pos hl, le_div_iff₀ hl, one_mul, abs_of_nonneg (by linarith)]
      linarith

/-- The train of hills has period `1`. -/
theorem hillWave_add_int (l x : ℝ) (n : ℤ) : hillWave l (x + n) = hillWave l x := by
  unfold hillWave
  rw [round_add_intCast]
  push_cast
  ring_nf

/-- The train of hills is nonnegative. -/
theorem hillWave_nonneg (l x : ℝ) : 0 ≤ hillWave l x :=
  hill_nonneg _

/-- The train of hills at scale `l` is positive within distance less than `l` of an integer. -/
theorem hillWave_pos {l : ℝ} (hl : 0 < l) (hl' : l ≤ 1 / 2) (k : ℤ) {x : ℝ} (h : |x - k| < l) :
    0 < hillWave l x := by
  rw [hillWave_eq hl hl' k (h.le.trans hl'), hill_pos_iff, abs_div, abs_of_pos hl, div_lt_one hl]
  exact h

/-- The train of hills at scale `l` vanishes at distance at least `l` from the integers. -/
theorem hillWave_eq_zero {l : ℝ} (hl : 0 < l) {x : ℝ} (h : l ≤ |x - round x|) :
    hillWave l x = 0 := by
  unfold hillWave
  refine hill_of_one_le ?_
  rw [abs_div, abs_of_pos hl, le_div_iff₀ hl, one_mul]
  exact h

end HillWave

end Skein
