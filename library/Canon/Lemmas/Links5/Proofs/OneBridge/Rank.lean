/-
The order on the circle of the first multiples of a number.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Round

/-!
# The order on the circle of the first multiples of a number

The multiples `0, c, …, (w - 1) c` of a real number have distinct places on the circle of the
reals modulo `1`.  The rank of a number `x` counts these places from `0` to `x`, so it carries the
multiples, in their order on the circle, to the integers modulo `w`.

## Main definitions

* `Links5.rank w c x`: the number of places from `0` to `x`.

## Main results

* `Links5.mul_lt_rank_sub`, `Links5.rank_sub_lt_mul`: the ranks are in the order of the multiples.
* `Links5.rank_succ`: from one multiple to the next the rank grows by `⌊w c⌋` or by one more.
-/

open Finset

namespace Links5

variable (w : ℕ) (c : ℝ)

/-- The number of translates of `0, c, …, (w - 1) c` by integers that lie from `0` to before `x`. -/
noncomputable def rank (x : ℝ) : ℤ := ∑ j ∈ range w, (⌈x - j * c⌉ - ⌈-(j * c)⌉)

/-- The rank of `0`. -/
theorem rank_zero : rank w c 0 = 0 := by simp [rank]

variable {w c}

/-- The rank grows with the number. -/
theorem rank_mono : Monotone (rank w c) := fun _ _ h =>
  sum_le_sum fun _ _ => sub_le_sub_right (Int.ceil_mono (sub_le_sub_right h _)) _

/-- A turn adds `w` to the rank. -/
theorem rank_add_int (x : ℝ) (q : ℤ) : rank w c (x + q) = rank w c x + w * q := by
  have h : ∀ j ∈ range w, ⌈x + q - j * c⌉ - ⌈-(j * c)⌉ = ⌈x - j * c⌉ - ⌈-(j * c)⌉ + q :=
    fun j _ => by
      rw [add_sub_right_comm, Int.ceil_add_intCast]
      ring
  rw [rank, rank, sum_congr rfl h, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]

/-- After the place of a multiple the rank is larger. -/
theorem rank_lt {i : ℕ} (hi : i < w) {y : ℝ} (h : i * c < y) : rank w c (i * c) < rank w c y := by
  refine sum_lt_sum (fun _ _ => sub_le_sub_right (Int.ceil_mono (sub_le_sub_right h.le _)) _)
    ⟨i, mem_range.2 hi, sub_lt_sub_right ?_ _⟩
  rw [sub_self, Int.ceil_zero]
  exact Int.ceil_pos.2 (sub_pos.2 h)

/-- The rank keeps the order of a multiple and a number up to turns. -/
theorem mul_lt_rank_sub {j : ℕ} (hj : j < w) {x : ℝ} {q : ℤ} (h : q < x - j * c) :
    w * q < rank w c x - rank w c (j * c) := by
  have h1 := rank_lt hj (y := x + (-q : ℤ)) (by push_cast; linarith)
  rw [rank_add_int] at h1
  linarith

/-- The rank keeps the order of a multiple and a number up to turns. -/
theorem rank_sub_lt_mul {i : ℕ} (hi : i < w) {x : ℝ} {q : ℤ} (h : i * c - x < q) :
    rank w c (i * c) - rank w c x < w * q := by
  have h1 := rank_lt (c := c) hi (y := x + q) (by linarith)
  rw [rank_add_int] at h1
  linarith

/-- The rank of the next multiple. -/
theorem rank_succ (i : ℕ) :
    rank w c ((i + 1 : ℕ) * c) = rank w c (i * c) + ⌈((i + 1 : ℕ) : ℝ) * c⌉ -
      ⌈((i + 1 : ℕ) : ℝ) * c - w * c⌉ := by
  have h := sum_range_sub (fun j : ℕ => -⌈((i + 1 : ℕ) : ℝ) * c - j * c⌉) w
  have e : ∀ j ∈ range w, (⌈((i + 1 : ℕ) : ℝ) * c - j * c⌉ - ⌈-(j * c)⌉) =
      (⌈(i : ℝ) * c - j * c⌉ - ⌈-(j * c)⌉) + (-⌈((i + 1 : ℕ) : ℝ) * c - (j + 1 : ℕ) * c⌉ -
        -⌈((i + 1 : ℕ) : ℝ) * c - j * c⌉) := fun j _ => by
    rw [show ((i + 1 : ℕ) : ℝ) * c - (j + 1 : ℕ) * c = i * c - j * c by push_cast; ring]
    ring
  rw [rank, sum_congr rfl e, sum_add_distrib, h, rank]
  simp
  ring

/-- From one multiple to the next the rank grows by `⌊w c⌋` or by one more. -/
theorem rank_succ_mem (i : ℕ) :
    rank w c (i * c) + ⌊w * c⌋ ≤ rank w c ((i + 1 : ℕ) * c) ∧
      rank w c ((i + 1 : ℕ) * c) ≤ rank w c (i * c) + ⌊w * c⌋ + 1 := by
  rw [rank_succ]
  set x := ((i + 1 : ℕ) : ℝ) * c
  have h1 : ⌈x - w * c⌉ ≤ ⌈x⌉ - ⌊w * c⌋ := by
    rw [← Int.ceil_sub_intCast]
    exact Int.ceil_mono (sub_le_sub_left (Int.floor_le _) _)
  have h2 : ⌈x⌉ - ⌊w * c⌋ - 1 ≤ ⌈x - w * c⌉ := by
    rw [← Int.ceil_sub_intCast, ← Int.ceil_sub_one]
    exact Int.ceil_mono (by linarith [Int.lt_floor_add_one (w * c)])
  constructor <;> linarith

/-- At the end the rank has grown by one more. -/
theorem rank_last {m : ℕ} (h : Int.fract ((m + 1 : ℕ) * c) ≠ 0) :
    rank (m + 1) c ((m + 1 : ℕ) * c) = rank (m + 1) c (m * c) + ⌊(m + 1 : ℕ) * c⌋ + 1 := by
  rw [rank_succ, sub_self, Int.ceil_zero, sub_zero, add_assoc,
    (Int.ceil_eq_floor_add_one_iff_notMem _).2 fun ⟨q, hq⟩ => h (by rw [← hq, Int.fract_intCast])]

/-- The rank of a number within the first turn counts the multiples before it. -/
theorem rank_eq_card {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    rank w c x = ((range w).filter fun j : ℕ => Int.fract (j * c) < x).card := by
  rw [card_filter, Nat.cast_sum, rank]
  refine sum_congr rfl fun j _ => ?_
  have h := Int.floor_add_fract (j * c)
  have h0 := Int.fract_nonneg (j * c)
  have h1 := Int.fract_lt_one (j * c)
  have e : x - j * c = (x - Int.fract (j * c)) + ((-⌊j * c⌋ : ℤ) : ℝ) := by push_cast; linarith
  have e' : -(j * c) = -Int.fract (j * c) + ((-⌊j * c⌋ : ℤ) : ℝ) := by push_cast; linarith
  rw [e, e', Int.ceil_add_intCast, Int.ceil_add_intCast, add_sub_add_right_eq_sub,
    (Int.ceil_eq_zero_iff.2 ⟨by linarith, by linarith⟩ : ⌈-Int.fract (j * c)⌉ = 0), sub_zero]
  split_ifs with hj
  · exact Int.ceil_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
  · exact Int.ceil_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩

end Links5
