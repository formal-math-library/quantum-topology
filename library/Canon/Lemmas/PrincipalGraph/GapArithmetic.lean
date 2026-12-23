import Mathlib.Data.Real.Basic
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Arithmetic for the gap above index four

Real arithmetic for graphs of norm `d` with `4 < d ^ 2 < (5 + √13) / 2`, the range in which
Haagerup's theorem has no subfactor of finite depth.

* The weights `1, d, d ^ 2 - 1, …` along a chain that starts at the base point are the values at
  `d` of the Chebyshev polynomials `S`.
* A polynomial inequality for `s = d ^ 2` with `s ^ 2 - 5 * s + 3 < 0`, which says that
  `s < (5 + √13) / 2`.

## Main definitions

* `GapArithmetic.cheb d k`: the value at `d` of the Chebyshev polynomial `S k`.

## Main results

* `GapArithmetic.cheb_add_two`: the recursion of the weights along a chain.
* `GapArithmetic.mul_sub_four_lt_one`: `d * (d ^ 2 - 4) < 1` below `(5 + √13) / 2`.
-/

open Polynomial

namespace GapArithmetic

/-! ### The weights along a chain -/

/-- The value at `d` of the Chebyshev polynomial `S k`: the sequence `1, d, d ^ 2 - 1, …` with
`cheb d (k + 2) = d * cheb d (k + 1) - cheb d k`. -/
noncomputable def cheb (d : ℝ) (k : ℕ) : ℝ :=
  (Chebyshev.S ℝ (k : ℤ)).eval d

/-- The first weight is `1`. -/
@[simp]
theorem cheb_zero (d : ℝ) : cheb d 0 = 1 := by
  simp [cheb]

/-- The second weight is `d`. -/
@[simp]
theorem cheb_one (d : ℝ) : cheb d 1 = d := by
  simp [cheb]

/-- The recursion of the weights: `cheb d (k + 2) = d * cheb d (k + 1) - cheb d k`. -/
theorem cheb_add_two (d : ℝ) (k : ℕ) : cheb d (k + 2) = d * cheb d (k + 1) - cheb d k := by
  simp only [cheb]
  push_cast
  rw [Chebyshev.S_add_two]
  simp

/-- The third weight is `d ^ 2 - 1`. -/
theorem cheb_two (d : ℝ) : cheb d 2 = d ^ 2 - 1 := by
  have h := cheb_add_two d 0
  simp only [zero_add, cheb_one, cheb_zero] at h
  rw [h]
  ring

/-! ### A polynomial inequality below `(5 + √13) / 2` -/

section Gap

variable {d s : ℝ}

/-- For `2 < d` the square `s = d ^ 2` exceeds `4`. -/
theorem sub_four_pos (hd : 2 < d) (hs : s = d ^ 2) : 0 < s - 4 := by
  nlinarith

/-- A number `s` with `s ^ 2 - 5 * s + 3 < 0` is less than `4.31`. -/
theorem lt_of_gap (hgap : s ^ 2 - 5 * s + 3 < 0) : s < 4.31 := by
  by_contra h
  rw [not_lt] at h
  nlinarith

/-- For `2 < d` and `s = d ^ 2` with `s ^ 2 - 5 * s + 3 < 0`, the product `d * (s - 4)` is less
than `1`. -/
theorem mul_sub_four_lt_one (hd : 2 < d) (hs : s = d ^ 2) (hgap : s ^ 2 - 5 * s + 3 < 0) :
    d * (s - 4) < 1 := by
  have h1 := lt_of_gap hgap
  have h2 := sub_four_pos hd hs
  have h3 : d < 2.1 := by
    by_contra h
    rw [not_lt] at h
    nlinarith
  nlinarith

end Gap

end GapArithmetic
