import Canon.Other.Proofs.Lemmas.Complexity.Program.Arith
import Canon.Other.Proofs.Lemmas.Complexity.Program.CodedList

/-!
# Initial and final parts of lists by programs

## Main results

* `Canon.Complexity.IsPolyTimeFun.listDrop`, `listTake`: the parts at a computed index.
-/

namespace Canon.Complexity.IsPolyTimeFun

variable {W β : Type} [BitCoded W] [BitCoded β]

/-- A list without a number of first entries. -/
theorem listDrop {l : W → List β} {i : W → ℕ} (hl : IsPolyTimeFun l) (hi : IsPolyTimeFun i) :
    IsPolyTimeFun fun w => (l w).drop (i w) := by
  obtain ⟨c, hc⟩ := hl.exists_length_le
  have e : ∀ (m : List β) n, List.tail^[n] m = m.drop n := fun m n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, List.tail_drop]
  refine (iterateFrom (id (α := List β)).tail hl hi c fun a n _ => ?_).congr fun a => e _ _
  rw [e]
  exact (length_listCode_drop_le (code (α := β)) (l a) n).trans (hc a)

/-- The first entries of a list. -/
theorem listTake {l : W → List β} {i : W → ℕ} (hl : IsPolyTimeFun l) (hi : IsPolyTimeFun i) :
    IsPolyTimeFun fun w => (l w).take (i w) :=
  ((listDrop hl.reverse (hl.listLength.tsub hi)).reverse).congr fun w => by
    rw [List.drop_reverse, List.reverse_reverse]
    rcases le_total (i w) (l w).length with h | h
    · rw [Nat.sub_sub_self h]
    · rw [Nat.sub_eq_zero_of_le h, Nat.sub_zero, List.take_length, List.take_of_length_le h]

end Canon.Complexity.IsPolyTimeFun
