import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The sign of a swap of two blocks
-/

namespace Canon

/-- Swapping a block of `m` with an adjacent block of `n` indices is a permutation of sign
`(-1) ^ (m * n)`. -/
theorem sign_finAddFlip (m n : ℕ) :
    Equiv.Perm.sign ((finAddFlip (m := m) (n := n)).trans (finCongr (Nat.add_comm n m))) =
      (-1) ^ (m * n) := by
  rcases Nat.eq_zero_or_pos (m + n) with h | h
  · obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.1 h
    rw [show (finAddFlip (m := 0) (n := 0)).trans (finCongr (Nat.add_comm 0 0)) = 1 from
      Equiv.ext fun x => x.elim0, map_one]
    rfl
  have key : ∀ (k : ℕ) (x : Fin (m + n)), ((finRotate (m + n) ^ k) x : ℕ) = (x + k) % (m + n) := by
    intro k x
    induction k with
    | zero => simp [Nat.mod_eq_of_lt x.2]
    | succ k ih =>
      have : NeZero (m + n) := ⟨h.ne'⟩
      rw [pow_succ', Equiv.Perm.mul_apply, finRotate_apply, Fin.val_add, ih, Fin.val_one']
      rw [← Nat.add_mod, Nat.add_assoc]
  have e : (finAddFlip (m := m) (n := n)).trans (finCongr (Nat.add_comm n m)) =
      finRotate (m + n) ^ n := by
    refine Equiv.ext fun x => Fin.ext ?_
    rw [key]
    obtain ⟨x, hx⟩ := x
    rcases lt_or_ge x m with hlt | hle
    · simp only [Equiv.trans_apply, finAddFlip_apply_mk_left hlt, finCongr_apply, Fin.val_cast]
      rw [Nat.mod_eq_of_lt (by omega), Nat.add_comm]
    · simp only [Equiv.trans_apply, finAddFlip_apply_mk_right hle, finCongr_apply, Fin.val_cast]
      rw [show x + n = (x - m) + (m + n) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [e, map_pow, sign_finRotate, ← pow_mul]
  rcases n with _ | n
  · simp
  rw [show (m + (n + 1) - 1) * (n + 1) = m * (n + 1) + n * (n + 1) by
    rw [← Nat.add_mul]; congr 1]
  rw [pow_add, (Nat.even_mul_succ_self n).neg_one_pow, mul_one]

end Canon
