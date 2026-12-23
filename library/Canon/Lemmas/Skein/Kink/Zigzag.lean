/-
The zigzag of the kink: a smooth triangle wave at the scale `96`.
-/
import Canon.Lemmas.Analysis.SmoothWave

/-!
# The zigzag of the kink

In the source of the exponential polar covering a closed curve with one kink is the graph of a
zigzag function: `Skein.Kink.zig` is the smooth triangle wave at the scale `96`, a straight line
of slope `1` within `64` of the multiples of `384` and a straight line of slope `-1` within `64`
of the other multiples of `192`, and `Skein.Kink.sgn` is its slope.

## Main results

* `Skein.Kink.zig_of_abs_sub_le`, `Skein.Kink.sgn_of_abs_sub_le`: the straight pieces.
* `Skein.Kink.zig_add_int`, `Skein.Kink.sgn_add_int`: the change under the shifts by `192 k`.
* `Skein.Kink.exists_int_zig`, `Skein.Kink.exists_int_of_abs_zig_lt`: away from its straight
  pieces through its zeros the zigzag is at least `64` in absolute value.
-/

open scoped ContDiff
open Set Real

noncomputable section

namespace Skein.Kink

/-- The zigzag of the kink: the smooth triangle wave at the scale `96`.  It is a smooth function
of period `384` which is `v ↦ v - 384 k` within `64` of `384 k` and `v ↦ -(v - 384 k - 192)`
within `64` of `384 k + 192`. -/
def zig (v : ℝ) : ℝ :=
  96 * triangleWave (v / 96)

/-- The slope of the zigzag of the kink: the smooth square wave at the scale `96`, the
derivative of `Skein.Kink.zig`. -/
def sgn (v : ℝ) : ℝ :=
  squareWave (v / 96)

/-- The zigzag is smooth. -/
theorem contDiff_zig : ContDiff ℝ ∞ zig :=
  contDiff_const.mul (contDiff_triangleWave.comp (contDiff_id.div_const 96))

/-- The slope of the zigzag is smooth. -/
theorem contDiff_sgn : ContDiff ℝ ∞ sgn :=
  contDiff_squareWave.comp (contDiff_id.div_const 96)

/-- The derivative of the zigzag is its slope. -/
theorem hasDerivAt_zig (v : ℝ) : HasDerivAt zig (sgn v) v := by
  have h1 : HasDerivAt (fun v : ℝ => v / 96) (1 / 96) v := (hasDerivAt_id v).div_const 96
  have h2 := ((hasDerivAt_triangleWave (v / 96)).comp v h1).const_mul 96
  have e : 96 * (squareWave (v / 96) * (1 / 96)) = sgn v := by unfold sgn; ring
  rw [e] at h2
  exact h2

/-- The slope of the zigzag has values in `[-1, 1]`. -/
theorem abs_sgn_le_one (v : ℝ) : |sgn v| ≤ 1 :=
  abs_squareWave_le_one _

/-- The zigzag is bounded by the absolute value of its argument. -/
theorem abs_zig_le (v : ℝ) : |zig v| ≤ |v| := by
  unfold zig
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 96)]
  have h := abs_triangleWave_le (v / 96)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 96)] at h
  linarith

/-- The zigzag is multiplied by `(-1) ^ k` under the shift by `192 k`. -/
theorem zig_add_int (v : ℝ) (k : ℤ) : zig (v + 192 * k) = (-1) ^ k * zig v := by
  unfold zig
  have h : (v + 192 * k) / 96 = v / 96 + 2 * k := by ring
  rw [h, triangleWave_add_int]
  ring

/-- The slope of the zigzag is multiplied by `(-1) ^ k` under the shift by `192 k`. -/
theorem sgn_add_int (v : ℝ) (k : ℤ) : sgn (v + 192 * k) = (-1) ^ k * sgn v := by
  unfold sgn
  have h : (v + 192 * k) / 96 = v / 96 + 2 * k := by ring
  rw [h, squareWave_add_int]

/-- Within `64` of `192 k` the zigzag is `v ↦ (-1) ^ k (v - 192 k)`. -/
theorem zig_of_abs_sub_le {v : ℝ} {k : ℤ} (h : |v - 192 * k| ≤ 64) :
    zig v = (-1) ^ k * (v - 192 * k) := by
  unfold zig
  have h' : |v / 96 - 2 * k| ≤ 2 / 3 := by
    have e : v / 96 - 2 * k = (v - 192 * k) / 96 := by ring
    rw [e, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 96)]
    rw [div_le_iff₀ (by norm_num)]
    linarith
  rw [triangleWave_of_abs_sub_le h']
  ring

/-- Within `64` of `192 k` the slope of the zigzag is `(-1) ^ k`. -/
theorem sgn_of_abs_sub_le {v : ℝ} {k : ℤ} (h : |v - 192 * k| ≤ 64) : sgn v = (-1) ^ k := by
  unfold sgn
  have h' : |v / 96 - 2 * k| ≤ 2 / 3 := by
    have e : v / 96 - 2 * k = (v - 192 * k) / 96 := by ring
    rw [e, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 96)]
    rw [div_le_iff₀ (by norm_num)]
    linarith
  exact squareWave_of_abs_sub_le h'

/-- On `[-64, 64]` the zigzag is the identity. -/
theorem zig_of_abs_le {v : ℝ} (h : |v| ≤ 64) : zig v = v := by
  have := zig_of_abs_sub_le (v := v) (k := 0) (by simpa using h)
  simpa using this

/-- On `[-64, 64]` the slope of the zigzag is `1`. -/
theorem sgn_of_abs_le {v : ℝ} (h : |v| ≤ 64) : sgn v = 1 := by
  have := sgn_of_abs_sub_le (v := v) (k := 0) (by simpa using h)
  simpa using this

/-- The slope of the zigzag is nonnegative on `[-96, 96]`. -/
theorem sgn_nonneg {v : ℝ} (h : |v| ≤ 96) : 0 ≤ sgn v := by
  apply squareWave_nonneg
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 96), div_le_iff₀ (by norm_num)]
  linarith

/-- The slope of the zigzag is nonpositive on `[96, 288]`. -/
theorem sgn_nonpos {v : ℝ} (h : |v - 192| ≤ 96) : sgn v ≤ 0 := by
  apply squareWave_nonpos
  have e : v / 96 - 2 = (v - 192) / 96 := by ring
  rw [e, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 96), div_le_iff₀ (by norm_num)]
  linarith

/-- The zigzag is monotone on `[-96, 96]`. -/
theorem monotoneOn_zig : MonotoneOn zig (Icc (-96) 96) := by
  intro a ha b hb hab
  unfold zig
  have h := monotoneOn_triangleWave (a := a / 96) (b := b / 96)
    ⟨by rw [le_div_iff₀ (by norm_num)]; linarith [ha.1],
      by rw [div_le_iff₀ (by norm_num)]; linarith [ha.2]⟩
    ⟨by rw [le_div_iff₀ (by norm_num)]; linarith [hb.1],
      by rw [div_le_iff₀ (by norm_num)]; linarith [hb.2]⟩
    (by rw [div_le_div_iff_of_pos_right (by norm_num)]; exact hab)
  linarith

/-- Every real `v` is within `96` of some `192 k`, and then either it is within `64` of it, where
the zigzag is a straight line, or the zigzag is at least `64` in absolute value at `v`. -/
theorem exists_int_zig (v : ℝ) :
    ∃ k : ℤ, |v - 192 * k| ≤ 96 ∧ (|v - 192 * k| ≤ 64 ∨ 64 ≤ |zig v|) := by
  obtain ⟨k, hk, hk'⟩ := exists_int_abs_sub_le_abs_triangleWave (v / 96)
  have e : v / 96 - 2 * k = (v - 192 * k) / 96 := by ring
  rw [e, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 96)] at hk hk'
  rw [div_le_iff₀ (by norm_num)] at hk
  refine ⟨k, by linarith, ?_⟩
  rcases hk' with h | h
  · left
    rw [div_le_iff₀ (by norm_num)] at h
    linarith
  · right
    unfold zig
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 96)]
    linarith

/-- If the zigzag is less than `64` in absolute value at `v`, then `v` is within `64` of some
`192 k`, where the zigzag is the straight line `v ↦ (-1) ^ k (v - 192 k)` with slope
`(-1) ^ k`. -/
theorem exists_int_of_abs_zig_lt {v : ℝ} (h : |zig v| < 64) :
    ∃ k : ℤ, |v - 192 * k| ≤ 64 ∧ zig v = (-1) ^ k * (v - 192 * k) ∧ sgn v = (-1) ^ k := by
  obtain ⟨k, -, hk⟩ := exists_int_zig v
  rcases hk with hk | hk
  · exact ⟨k, hk, zig_of_abs_sub_le hk, sgn_of_abs_sub_le hk⟩
  · exact absurd hk (not_le.2 h)

/-- The absolute value of the zigzag at `v` is `|v - 192 k|` when `v` is within `64` of
`192 k`. -/
theorem abs_zig_of_abs_sub_le {v : ℝ} {k : ℤ} (h : |v - 192 * k| ≤ 64) :
    |zig v| = |v - 192 * k| := by
  rw [zig_of_abs_sub_le h, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]

/-- The zigzag is at most `96` in absolute value. -/
theorem abs_zig_le_period (v : ℝ) : |zig v| ≤ 96 := by
  obtain ⟨k, hk, -⟩ := exists_int_zig v
  have h := zig_add_int (v - 192 * k) k
  rw [sub_add_cancel] at h
  rw [h, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  exact (abs_zig_le _).trans hk

end Skein.Kink
