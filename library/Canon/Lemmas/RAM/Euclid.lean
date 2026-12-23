import Canon.Computability.RAM
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Two programs for a random access machine: division with remainder and Euclid's algorithm

Two programs for the machine of `Canon.Computability.RAM` with their runs:

* `RAM.divisionProgram` reads `a` and `b ≠ 0` from the cells 0 and 1 and halts with `q` in the
  cell 2 and `r` in the cell 3, where `a = b * q + r` and `0 ≤ r < |b|`
  (`RAM.haltsIn_divisionProgram`); on `b = 0` its first instruction has no result
  (`RAM.not_haltsIn_divisionProgram`).
* `RAM.gcdProgram` reads `a` and `b` from the cells 0 and 1 and halts with the greatest common
  divisor of `a` and `b` in the cell 0 (`RAM.haltsIn_gcdProgram`); it is a loop, which ends
  because the remainders decrease in absolute value.

The file begins with the run of a program that has come back to its first instruction, and
with the uniqueness of the halting time and of the output.
-/

namespace RAM

/-! ### Runs -/

/-- A program that is back at its first instruction goes on as if it had been started on the
memory that it has then. -/
theorem exec_add_of_exec_eq_zero {P : List (Σ f, Instruction f)} {m m₁ : ℕ → ℤ} {j : ℕ}
    (h : exec P m j = some (0, m₁)) (k : ℕ) : exec P m (j + k) = exec P m₁ k := by
  induction k with
  | zero => exact h
  | succ k ih =>
    change (exec P m (j + k)).bind (step P) = (exec P m₁ k).bind (step P)
    rw [ih]

/-- If a program is back at its first instruction after `j` instructions and halts from there
after `t` instructions, it halts after `j + t` instructions, with the same memory. -/
theorem HaltsIn.of_exec_eq_zero {P : List (Σ f, Instruction f)} {m m₁ m' : ℕ → ℤ} {j t : ℕ}
    (h : exec P m j = some (0, m₁)) (ht : HaltsIn P m₁ t m') : HaltsIn P m (j + t) m' := by
  obtain ⟨k, pc, rfl, hk, hpc⟩ := ht
  exact ⟨j + k, pc, rfl, by rw [exec_add_of_exec_eq_zero h, hk], hpc⟩

/-- When the machine has no state, it has none later. -/
theorem exec_eq_none_of_exec_eq_none {P : List (Σ f, Instruction f)} {m : ℕ → ℤ} {j k : ℕ}
    (hjk : j ≤ k) (h : exec P m j = none) : exec P m k = none := by
  induction k, hjk using Nat.le_induction with
  | base => exact h
  | succ k _ ih =>
    change (exec P m k).bind (step P) = none
    rw [ih]
    rfl

/-- The time after which a program halts on a memory, and the memory that it leaves, are
determined by the program and the memory. -/
theorem HaltsIn.eq_of_haltsIn {P : List (Σ f, Instruction f)} {m m₁ m₂ : ℕ → ℤ} {t₁ t₂ : ℕ}
    (h₁ : HaltsIn P m t₁ m₁) (h₂ : HaltsIn P m t₂ m₂) : t₁ = t₂ ∧ m₁ = m₂ := by
  obtain ⟨k₁, pc₁, rfl, hk₁, hpc₁⟩ := h₁
  obtain ⟨k₂, pc₂, rfl, hk₂, hpc₂⟩ := h₂
  have none_after : ∀ {k pc : ℕ} {m' : ℕ → ℤ}, exec P m k = some (pc, m') →
      P[pc]? = some ⟨_, Instruction.halt⟩ → ∀ j, k < j → exec P m j = none := by
    intro k pc m' hk hpc j hj
    refine exec_eq_none_of_exec_eq_none (Nat.succ_le_of_lt hj) ?_
    change (exec P m k).bind (step P) = none
    rw [hk]
    simp [step, hpc]
  have hk : k₁ = k₂ := by
    rcases Nat.lt_trichotomy k₁ k₂ with hlt | heq | hgt
    · rw [none_after hk₁ hpc₁ k₂ hlt] at hk₂
      cases hk₂
    · exact heq
    · rw [none_after hk₂ hpc₂ k₁ hgt] at hk₁
      cases hk₁
  subst hk
  rw [hk₁] at hk₂
  exact ⟨rfl, (Prod.mk.inj (Option.some.inj hk₂)).2⟩

/-! ### Floor division -/

/-- The remainder of the floor division by a positive number. -/
theorem sub_fdiv_mul_of_pos (a : ℤ) {b : ℤ} (hb : 0 < b) :
    0 ≤ a - a.fdiv b * b ∧ a - a.fdiv b * b < b := by
  have h := Int.fmod_def a b
  rw [mul_comm] at h
  rw [← h]
  exact ⟨Int.fmod_nonneg_of_pos a hb, Int.fmod_lt_of_pos a hb⟩

/-- The remainder of the floor division by a negative number. -/
theorem sub_fdiv_mul_of_neg (a : ℤ) {b : ℤ} (hb : b < 0) :
    b < a - a.fdiv b * b ∧ a - a.fdiv b * b ≤ 0 := by
  have h := Int.fmod_def a b
  rw [mul_comm] at h
  rw [← h, Int.fmod_eq_emod]
  have h1 := Int.emod_nonneg a hb.ne
  have h2 := Int.emod_lt_abs a hb.ne
  rw [abs_of_neg hb] at h2
  split_ifs with hd
  · rcases hd with hd | hd
    · exact absurd hd (not_le.mpr hb)
    · rw [Int.emod_eq_zero_of_dvd hd]
      exact ⟨by linarith, by linarith⟩
  · have h3 : a % b ≠ 0 := fun e => hd (Or.inr (Int.dvd_of_emod_eq_zero e))
    have h4 : 0 < a % b := lt_of_le_of_ne h1 (Ne.symm h3)
    exact ⟨by linarith, by linarith⟩

/-- The remainder of the floor division is smaller than the divisor in absolute value. -/
theorem natAbs_sub_fdiv_mul_lt (a : ℤ) {b : ℤ} (hb : b ≠ 0) :
    (a - a.fdiv b * b).natAbs < b.natAbs := by
  rcases lt_or_gt_of_ne hb with h | h
  · obtain ⟨h1, h2⟩ := sub_fdiv_mul_of_neg a h
    omega
  · obtain ⟨h1, h2⟩ := sub_fdiv_mul_of_pos a h
    omega

/-! ### Division with remainder -/

/-- A program that divides with remainder: it reads `a` from the cell 0 and `b` from the
cell 1, and leaves the quotient in the cell 2 and the remainder in the cell 3. The floor
quotient and its remainder are computed first; a negative remainder, which occurs only for
a negative divisor, is then made positive. -/
def divisionProgram : List (Σ f, Instruction f) :=
  [⟨_, Instruction.div (2, false) (Sum.inr (0, false)) (Sum.inr (1, false))⟩,
   ⟨_, Instruction.mul (3, false) (Sum.inr (2, false)) (Sum.inr (1, false))⟩,
   ⟨_, Instruction.sub (3, false) (Sum.inr (0, false)) (Sum.inr (3, false))⟩,
   ⟨_, Instruction.ifGe (Sum.inr (3, false)) (Sum.inl 0) 6⟩,
   ⟨_, Instruction.add (2, false) (Sum.inr (2, false)) (Sum.inl 1)⟩,
   ⟨_, Instruction.sub (3, false) (Sum.inr (3, false)) (Sum.inr (1, false))⟩,
   ⟨_, Instruction.halt⟩]

theorem step_divisionProgram_zero (m : ℕ → ℤ) (hb : m 1 ≠ 0) :
    step divisionProgram (0, m) = some (1, write m 2 ((m 0).fdiv (m 1))) := by
  simp [step, divisionProgram, arith, value, address, hb]

theorem step_divisionProgram_one (m : ℕ → ℤ) :
    step divisionProgram (1, m) = some (2, write m 3 (m 2 * m 1)) := by
  simp [step, divisionProgram, arith, value, address]

theorem step_divisionProgram_two (m : ℕ → ℤ) :
    step divisionProgram (2, m) = some (3, write m 3 (m 0 - m 3)) := by
  simp [step, divisionProgram, arith, value, address]

theorem step_divisionProgram_three (m : ℕ → ℤ) :
    step divisionProgram (3, m) = some (if 0 ≤ m 3 then 6 else 4, m) := by
  simp [step, divisionProgram, branch, value, address]

theorem step_divisionProgram_four (m : ℕ → ℤ) :
    step divisionProgram (4, m) = some (5, write m 2 (m 2 + 1)) := by
  simp [step, divisionProgram, arith, value, address]

theorem step_divisionProgram_five (m : ℕ → ℤ) :
    step divisionProgram (5, m) = some (6, write m 3 (m 3 - m 1)) := by
  simp [step, divisionProgram, arith, value, address]

/-- On a divisor `b ≠ 0` the division program halts, after five or seven instructions, with a
quotient `q` in the cell 2 and a remainder `r` in the cell 3 such that `a = b * q + r` and
`0 ≤ r < |b|`. -/
theorem haltsIn_divisionProgram (m : ℕ → ℤ) (hb : m 1 ≠ 0) :
    ∃ (t : ℕ) (m' : ℕ → ℤ), HaltsIn divisionProgram m t m' ∧
      m 0 = m 1 * m' 2 + m' 3 ∧ 0 ≤ m' 3 ∧ m' 3 < |m 1| := by
  obtain ⟨m₃, e3, h1, h2, h3⟩ : ∃ m₃ : ℕ → ℤ, exec divisionProgram m 3 = some (3, m₃) ∧
      m₃ 1 = m 1 ∧ m₃ 2 = (m 0).fdiv (m 1) ∧ m₃ 3 = m 0 - (m 0).fdiv (m 1) * m 1 := by
    refine ⟨write (write (write m 2 ((m 0).fdiv (m 1))) 3
        (write m 2 ((m 0).fdiv (m 1)) 2 * write m 2 ((m 0).fdiv (m 1)) 1)) 3
      (write (write m 2 ((m 0).fdiv (m 1))) 3
          (write m 2 ((m 0).fdiv (m 1)) 2 * write m 2 ((m 0).fdiv (m 1)) 1) 0 -
        write (write m 2 ((m 0).fdiv (m 1))) 3
          (write m 2 ((m 0).fdiv (m 1)) 2 * write m 2 ((m 0).fdiv (m 1)) 1) 3), ?_,
      by simp [write], by simp [write], by simp [write]⟩
    simp only [exec, Option.bind_some, step_divisionProgram_zero m hb,
      step_divisionProgram_one, step_divisionProgram_two]
  by_cases hr : 0 ≤ m₃ 3
  · have e4 : exec divisionProgram m 4 = some (6, m₃) := by
      change (exec divisionProgram m 3).bind (step divisionProgram) = _
      rw [e3, Option.bind_some, step_divisionProgram_three, if_pos hr]
    refine ⟨5, m₃, ⟨4, 6, rfl, e4, rfl⟩, ?_, hr, ?_⟩
    · rw [h2, h3]; ring
    · rw [h3] at hr ⊢
      rcases lt_or_gt_of_ne hb with hneg | hpos
      · have := sub_fdiv_mul_of_neg (m 0) hneg
        rw [abs_of_neg hneg]
        linarith [this.2]
      · rw [abs_of_pos hpos]
        exact (sub_fdiv_mul_of_pos (m 0) hpos).2
  · obtain ⟨m₅, e6, h52, h53⟩ : ∃ m₅ : ℕ → ℤ, exec divisionProgram m 6 = some (6, m₅) ∧
        m₅ 2 = m₃ 2 + 1 ∧ m₅ 3 = m₃ 3 - m₃ 1 := by
      refine ⟨write (write m₃ 2 (m₃ 2 + 1)) 3 (write m₃ 2 (m₃ 2 + 1) 3 -
        write m₃ 2 (m₃ 2 + 1) 1), ?_, by simp [write], by simp [write]⟩
      change (((exec divisionProgram m 3).bind (step divisionProgram)).bind
        (step divisionProgram)).bind (step divisionProgram) = _
      rw [e3, Option.bind_some, step_divisionProgram_three, if_neg hr, Option.bind_some,
        step_divisionProgram_four, Option.bind_some, step_divisionProgram_five]
    have hneg : m 1 < 0 := by
      by_contra hpos
      have hpos' : 0 < m 1 := lt_of_le_of_ne (not_lt.mp hpos) (Ne.symm hb)
      exact hr (by rw [h3]; exact (sub_fdiv_mul_of_pos (m 0) hpos').1)
    have hlt := (sub_fdiv_mul_of_neg (m 0) hneg).1
    rw [h3] at hr
    refine ⟨7, m₅, ⟨6, 6, rfl, e6, rfl⟩, ?_, ?_, ?_⟩
    · rw [h52, h53, h1, h2, h3]; ring
    · rw [h53, h1, h3]; linarith
    · rw [h53, h1, h3, abs_of_neg hneg]; linarith

/-- On the divisor `0` the division program does not halt: its first instruction, a division
by zero, has no result. -/
theorem not_haltsIn_divisionProgram (m : ℕ → ℤ) (hb : m 1 = 0) (t : ℕ) (m' : ℕ → ℤ) :
    ¬ HaltsIn divisionProgram m t m' := by
  rintro ⟨k, pc, -, hk, hpc⟩
  have h1 : exec divisionProgram m 1 = none := by
    change (some (0, m) : Option (ℕ × (ℕ → ℤ))).bind (step divisionProgram) = none
    simp [step, divisionProgram, arith, value, address, hb]
  cases k with
  | zero =>
    obtain rfl : 0 = pc := congrArg Prod.fst (Option.some.inj hk)
    have hne : ∀ {f : ℕ × (ℕ → ℤ) → Option (ℕ × (ℕ → ℤ))} (I : Instruction f),
        (⟨f, I⟩ : Σ f, Instruction f) = ⟨_, Instruction.halt⟩ →
          (match I with | Instruction.halt => True | _ => False) := by
      intro f I e
      cases e
      trivial
    exact hne _ (Option.some.inj hpc)
  | succ k =>
    rw [exec_eq_none_of_exec_eq_none (Nat.succ_le_succ (Nat.zero_le k)) h1] at hk
    cases hk

/-! ### Euclid's algorithm -/

/-- Euclid's algorithm: the program reads `a` from the cell 0 and `b` from the cell 1. While
the cell 1 is not zero, it replaces the pair in the cells 0 and 1 by the divisor and the
remainder of the floor division, with the cell 2 for the remainder; when the cell 1 is zero it
makes the cell 0 non-negative and halts. -/
def gcdProgram : List (Σ f, Instruction f) :=
  [⟨_, Instruction.ifEq (Sum.inr (1, false)) (Sum.inl 0) 7⟩,
   ⟨_, Instruction.div (2, false) (Sum.inr (0, false)) (Sum.inr (1, false))⟩,
   ⟨_, Instruction.mul (2, false) (Sum.inr (2, false)) (Sum.inr (1, false))⟩,
   ⟨_, Instruction.sub (2, false) (Sum.inr (0, false)) (Sum.inr (2, false))⟩,
   ⟨_, Instruction.add (0, false) (Sum.inr (1, false)) (Sum.inl 0)⟩,
   ⟨_, Instruction.add (1, false) (Sum.inr (2, false)) (Sum.inl 0)⟩,
   ⟨_, Instruction.ifEq (Sum.inl 0) (Sum.inl 0) 0⟩,
   ⟨_, Instruction.ifGe (Sum.inr (0, false)) (Sum.inl 0) 9⟩,
   ⟨_, Instruction.sub (0, false) (Sum.inl 0) (Sum.inr (0, false))⟩,
   ⟨_, Instruction.halt⟩]

theorem step_gcdProgram_zero (m : ℕ → ℤ) :
    step gcdProgram (0, m) = some (if m 1 = 0 then 7 else 1, m) := by
  simp [step, gcdProgram, branch, value, address]

theorem step_gcdProgram_one (m : ℕ → ℤ) (hb : m 1 ≠ 0) :
    step gcdProgram (1, m) = some (2, write m 2 ((m 0).fdiv (m 1))) := by
  simp [step, gcdProgram, arith, value, address, hb]

theorem step_gcdProgram_two (m : ℕ → ℤ) :
    step gcdProgram (2, m) = some (3, write m 2 (m 2 * m 1)) := by
  simp [step, gcdProgram, arith, value, address]

theorem step_gcdProgram_three (m : ℕ → ℤ) :
    step gcdProgram (3, m) = some (4, write m 2 (m 0 - m 2)) := by
  simp [step, gcdProgram, arith, value, address]

theorem step_gcdProgram_four (m : ℕ → ℤ) :
    step gcdProgram (4, m) = some (5, write m 0 (m 1 + 0)) := by
  simp [step, gcdProgram, arith, value, address]

theorem step_gcdProgram_five (m : ℕ → ℤ) :
    step gcdProgram (5, m) = some (6, write m 1 (m 2 + 0)) := by
  simp [step, gcdProgram, arith, value, address]

theorem step_gcdProgram_six (m : ℕ → ℤ) : step gcdProgram (6, m) = some (0, m) := by
  simp [step, gcdProgram, branch, value]

theorem step_gcdProgram_seven (m : ℕ → ℤ) :
    step gcdProgram (7, m) = some (if 0 ≤ m 0 then 9 else 8, m) := by
  simp [step, gcdProgram, branch, value, address]

theorem step_gcdProgram_eight (m : ℕ → ℤ) :
    step gcdProgram (8, m) = some (9, write m 0 (0 - m 0)) := by
  simp [step, gcdProgram, arith, value, address]

/-- One round of Euclid's algorithm: on a divisor `b ≠ 0` the program is back at its first
instruction after seven instructions, with `b` in the cell 0 and the remainder of the floor
division of `a` by `b` in the cell 1. -/
theorem exec_gcdProgram_round (m : ℕ → ℤ) (hb : m 1 ≠ 0) :
    ∃ m₁ : ℕ → ℤ, exec gcdProgram m 7 = some (0, m₁) ∧ m₁ 0 = m 1 ∧
      m₁ 1 = m 0 - (m 0).fdiv (m 1) * m 1 := by
  refine ⟨?w, ?e, ?h0, ?h1⟩
  case e =>
    simp only [exec, Option.bind_some, step_gcdProgram_zero, if_neg hb,
      step_gcdProgram_one m hb, step_gcdProgram_two, step_gcdProgram_three,
      step_gcdProgram_four, step_gcdProgram_five, step_gcdProgram_six]
    rfl
  case h0 => simp [write]
  case h1 => simp [write]

/-- Euclid's algorithm halts on all integers `a` and `b`, with their greatest common divisor
in the cell 0. -/
theorem haltsIn_gcdProgram (m : ℕ → ℤ) :
    ∃ (t : ℕ) (m' : ℕ → ℤ), HaltsIn gcdProgram m t m' ∧ m' 0 = ((m 0).gcd (m 1) : ℤ) := by
  induction h : (m 1).natAbs using Nat.strong_induction_on generalizing m with
  | _ n ih =>
    by_cases hb : m 1 = 0
    · have e1 : exec gcdProgram m 1 = some (7, m) := by
        simp only [exec, Option.bind_some, step_gcdProgram_zero, if_pos hb]
      by_cases ha : 0 ≤ m 0
      · have e2 : exec gcdProgram m 2 = some (9, m) := by
          change (exec gcdProgram m 1).bind (step gcdProgram) = _
          rw [e1, Option.bind_some, step_gcdProgram_seven, if_pos ha]
        refine ⟨3, m, ⟨2, 9, rfl, e2, rfl⟩, ?_⟩
        rw [hb, Int.gcd_zero_right, Int.natAbs_of_nonneg ha]
      · have e3 : exec gcdProgram m 3 = some (9, write m 0 (0 - m 0)) := by
          change ((exec gcdProgram m 1).bind (step gcdProgram)).bind (step gcdProgram) = _
          rw [e1, Option.bind_some, step_gcdProgram_seven, if_neg ha, Option.bind_some,
            step_gcdProgram_eight]
        refine ⟨4, _, ⟨3, 9, rfl, e3, rfl⟩, ?_⟩
        rw [hb, Int.gcd_zero_right]
        simp only [write, if_true]
        omega
    · obtain ⟨m₁, e7, h0, h1⟩ := exec_gcdProgram_round m hb
      obtain ⟨t, m', ht, hm'⟩ := ih (m₁ 1).natAbs
        (by rw [h1, ← h]; exact natAbs_sub_fdiv_mul_lt (m 0) hb) m₁ rfl
      refine ⟨7 + t, m', HaltsIn.of_exec_eq_zero e7 ht, ?_⟩
      rw [hm', h0, h1, Int.gcd_sub_mul_right_right, Int.gcd_comm]

end RAM
