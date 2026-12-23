/-
Finite chains of steps of a relation, written as sequences.
-/
import Mathlib.Data.Nat.Notation
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Relation

/-!
# Chains of steps of a relation as sequences

Two elements are joined by finitely many steps of a relation `r`
(`Relation.ReflTransGen r a b`) exactly when there is a sequence `f 0 = a, f 1, ..., f n = b`
each term of which is related to the next one.  The sequence form is convenient in statements,
the inductive form in proofs: chains are composed by `Relation.ReflTransGen.trans` and carried
along a map by `Relation.ReflTransGen.lift`.
-/

namespace Relation

variable {α : Type*} {r : α → α → Prop} {a b : α}

/-- Two elements are joined by finitely many steps of a relation exactly when there is a
sequence `f 0 = a, ..., f n = b` each term of which is related to the next one. -/
theorem reflTransGen_iff_exists_nat :
    ReflTransGen r a b ↔
      ∃ (n : ℕ) (f : ℕ → α), f 0 = a ∧ f n = b ∧ ∀ i < n, r (f i) (f (i + 1)) := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, fun _ => a, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    | tail _ hbc ih =>
      obtain ⟨n, f, h0, hn, hf⟩ := ih
      refine ⟨n + 1, Function.update f (n + 1) _, ?_, Function.update_self .., fun i hi => ?_⟩
      · rw [Function.update_of_ne (Nat.succ_ne_zero n).symm, h0]
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact hf i hi
        · rw [Function.update_self, Function.update_of_ne (by omega), hn]
          exact hbc
  · rintro ⟨n, f, rfl, rfl, hf⟩
    induction n with
    | zero => exact ReflTransGen.refl
    | succ n ih => exact (ih fun i hi => hf i (by omega)).tail (hf n (Nat.lt_succ_self n))

end Relation
