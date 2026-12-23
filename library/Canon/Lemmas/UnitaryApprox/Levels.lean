import Canon.Lemmas.Complexity.PolyTime.Finite
import Canon.Lemmas.Complexity.PolyTime.ListOps
import Mathlib.Data.Nat.Size

/-!
# Word lengths of the halved levels, and the inversion of words

The words of the level `j` of the greedy scheme with halved levels have length at most a
constant times `(4 K) ^ Nat.size j`, `Nat.size j` being the number of binary digits of `j`; such
a power is bounded by a polynomial in `j` (`pow_size_le`). The formal inverse of a word over a
finite alphabet is computed in polynomial time (`polyTime_map_reverse`).
-/

namespace UnitaryApprox

open Complexity PCode

/-- A power of `b` whose exponent is the number of binary digits of `n` is at most the `b`-th
power of `2 n + 1`. -/
theorem pow_size_le (b n : ℕ) : b ^ Nat.size n ≤ (2 * n + 1) ^ b := by
  have h1 : 2 ^ Nat.size n ≤ 2 * n + 1 := by
    rcases Nat.eq_zero_or_pos (Nat.size n) with h | h
    · rw [h]
      omega
    · have h2 : 2 ^ (Nat.size n - 1) ≤ n := Nat.lt_size.1 (Nat.sub_one_lt h.ne')
      have h3 : 2 ^ Nat.size n = 2 * 2 ^ (Nat.size n - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel h]
      omega
  calc b ^ Nat.size n ≤ (2 ^ b) ^ Nat.size n := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = (2 ^ Nat.size n) ^ b := by rw [← pow_mul, ← pow_mul, mul_comm]
    _ ≤ (2 * n + 1) ^ b := Nat.pow_le_pow_left h1 _

/-- The formal inverse of a word over a finite alphabet, the mirror image of the word of the
inverse letters, is computed in polynomial time. -/
theorem polyTime_map_reverse {α : Type} [PCode α] [Finite α] (inv : α → α) :
    PolyTime fun w : List α => (w.map inv).reverse :=
  (PolyTime.map (g := fun _ : List α => inv) ((PolyTime.of_finite inv).comp PolyTime.snd')
    polyTime_id).reverse

end UnitaryApprox
