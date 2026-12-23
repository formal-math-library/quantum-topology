import Canon.Other.Proofs.Braid.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.Sign

/-!
# The parity of a braid

The permutation of a braid has the parity of the exponent sum, so a braid closing to a knot has
as many strands as one more than its exponent sum, modulo two.
-/

namespace Canon.BraidGroup

variable {n : ℕ}

/-- The sign of the permutation of a braid is `-1` to the exponent sum. -/
lemma sign_toPerm (β : BraidGroup n) :
    Equiv.Perm.sign (toPerm β) = (-1) ^ (exponentSum β).toAdd := by
  obtain ⟨w, rfl⟩ := ofWord_surjective β
  induction w with
  | nil => simp
  | cons l w ih =>
    rcases l with ⟨i, b⟩
    have hne : left i ≠ right i := fun h => by simpa [left, right] using congrArg Fin.val h
    rw [ofWord_cons, map_mul, map_mul, map_mul, ih, toAdd_mul, zpow_add]
    cases b <;> simp [Equiv.Perm.sign_swap hne]

/-- A braid with one cycle has `(-1) ^ n = -(-1) ^ e`, `e` its exponent sum. -/
lemma neg_one_pow_strands (β : BraidGroup n) (hn : 0 < n)
    (h : ∀ p q, (toPerm β).SameCycle p q) :
    ((-1) ^ n : ℤˣ) = -(-1) ^ (exponentSum β).toAdd := by
  rw [← sign_toPerm]
  rcases Nat.lt_or_ge n 2 with h2 | h2
  · obtain rfl : n = 1 := by omega
    rw [Subsingleton.elim (toPerm β) 1]
    simp
  · have hmove : ∀ p, toPerm β p ≠ p := fun p hp => by
      obtain ⟨q, hq⟩ : ∃ q : Fin n, q ≠ p := by
        refine ⟨if p.val = 0 then ⟨1, h2⟩ else ⟨0, hn⟩, fun e => ?_⟩
        split_ifs at e with h0 <;> simp [Fin.ext_iff] at e <;> omega
      exact hq ((h p q).eq_of_left hp).symm
    have hc : (toPerm β).IsCycle := ⟨⟨0, hn⟩, hmove _, fun q _ => h _ q⟩
    rw [hc.sign, show (toPerm β).support = Finset.univ from
      Finset.eq_univ_of_forall fun p => Equiv.Perm.mem_support.2 (hmove p),
      Finset.card_univ, Fintype.card_fin, neg_neg]

end Canon.BraidGroup
