/-
Letters of the word of a row.
-/
import Canon.Lemmas.RefinedNotions.InvariantStates.Rows

/-!
# Letters of a row

The word of a row, cut at one letter or at two neighbours.

## Main results

* `RefinedNotions.InvariantStates.exists_rowWord_eq`: the word has the colour of the point `i` in its
  place.
* `RefinedNotions.InvariantStates.exists_rowWord_swap`: the words of two rows that differ by the
  exchange of two neighbours.
-/

open CategoryTheory MonoidalCategory Braid

universe v u

namespace RefinedNotions.InvariantStates

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] {n : ℕ}

/-- The letter of the point `i` in the word of a row. -/
theorem exists_rowWord_eq (X : Fin n → B) (i : Fin n) :
    ∃ A D : List B, rowWord X = A ++ X i :: D ∧ A.length = i := by
  have hi : (i : ℕ) < (List.ofFn X).length := by simp
  refine ⟨(List.ofFn X).take i, (List.ofFn X).drop (i + 1) ++ [𝟙_ B], ?_, by simp⟩
  have h := List.take_append_drop i (List.ofFn X)
  rw [List.drop_eq_getElem_cons hi, List.getElem_ofFn] at h
  rw [rowWord_eq, ← List.cons_append, ← List.append_assoc, h]

/-- The words of two rows that differ by the exchange of the neighbours `i` and `i + 1`. -/
theorem exists_rowWord_swap {X Y : Fin n → B} (i : Fin (n - 1))
    (h : ∀ k, Y (BraidGroup.adjSwap n i k) = X k) :
    ∃ (A : List B) (U V : B) (D : List B), rowWord X = A ++ U :: V :: D ∧
      A ++ V :: U :: D = rowWord Y ∧ A.length = i := by
  simp_rw [rowWord_eq]
  obtain _ | n := n
  · exact i.elim0
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    obtain ⟨x, r, rfl⟩ : ∃ x r, X = Fin.cons x r := ⟨X 0, Fin.tail X, (Fin.cons_self_tail X).symm⟩
    induction i using Fin.cases with
    | zero =>
      obtain ⟨y, r, rfl⟩ : ∃ y t, r = Fin.cons y t := ⟨r 0, Fin.tail r, (Fin.cons_self_tail r).symm⟩
      obtain rfl := eq_cons_of_adjSwap_zero h
      refine ⟨[], x, y, List.ofFn r ++ [𝟙_ B], ?_, ?_, rfl⟩ <;> simp [List.ofFn_succ]
    | succ j =>
      obtain ⟨x', r', rfl⟩ : ∃ x r, Y = Fin.cons x r :=
        ⟨Y 0, Fin.tail Y, (Fin.cons_self_tail Y).symm⟩
      have h₀ : BraidGroup.adjSwap (n + 1 + 1) (j.succ : Fin (n + 1)) 0 = 0 :=
        Fin.ext (adjSwap_val_other (n := n + 2) (j.succ : Fin (n + 1)) (k := 0) (by simp) (by simp))
      obtain rfl : x' = x :=
        (congrArg (Fin.cons (α := fun _ => B) x' r') h₀).symm.trans (h 0)
      have hr : ∀ k, r' (BraidGroup.adjSwap (n + 1) j k) = r k := fun k =>
        (congrArg (Fin.cons (α := fun _ => B) x' r') (adjSwap_succ_succ j k)).symm.trans (h k.succ)
      obtain ⟨A, U, V, D, h₁, h₂, h₃⟩ := ih j hr
      refine ⟨x' :: A, U, V, D, ?_, ?_, by simpa using h₃⟩
      · simpa [List.ofFn_succ] using h₁
      · simpa [List.ofFn_succ] using h₂

end RefinedNotions.InvariantStates
