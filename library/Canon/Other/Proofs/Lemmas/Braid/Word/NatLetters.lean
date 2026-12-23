import Canon.Other.Proofs.Lemmas.FiniteType.ShortCircuit
import Canon.Other.Proofs.Lemmas.KnotPolynomial.CableFormula.Words

/-!
# Braid words by the numbers of their letters

A braid word as a list of natural numbers with signs, which is the form in which blocks of
parallel strands are handled.

## Main definitions

* `Canon.CableFormula.natLetters`: the numbered letters of a word.
* `Canon.CableFormula.toWord`: numbered letters as a word.
-/

noncomputable section

namespace Canon.CableFormula

open BraidWord

/-- The letters of a word by their numbers. -/
def natLetters {n : ℕ} (w : BraidWord n) : List (ℕ × Bool) :=
  w.map (Prod.map Fin.val id)

/-- The number of a letter of a braid word on `n` strands is at most `n - 2`. -/
theorem add_two_le_of_mem_natLetters {n : ℕ} {w : BraidWord n} {a : ℕ × Bool}
    (ha : a ∈ natLetters w) : a.1 + 2 ≤ n := by
  obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha
  have := b.1.isLt
  simp only [Prod.map_fst]
  omega

/-- A list of numbered letters as a word, the letters out of range left out. -/
def toWord (n : ℕ) (v : List (ℕ × Bool)) : BraidWord n :=
  v.filterMap fun a => if h : a.1 < n - 1 then some (⟨a.1, h⟩, a.2) else none

/-- Numbered letters within range are those of their word. -/
theorem natLetters_toWord {n : ℕ} : ∀ {v : List (ℕ × Bool)}, (∀ a ∈ v, a.1 + 2 ≤ n) →
    natLetters (toWord n v) = v
  | [], _ => rfl
  | a :: v, h => by
    have ha := h a (by simp)
    have ih := natLetters_toWord (n := n) fun b hb => h b (List.mem_cons_of_mem a hb)
    simp only [natLetters, toWord] at ih
    simp only [natLetters, toWord, List.filterMap_cons]
    rw [dif_pos (by omega)]
    simp [ih]

/-- The permutation of a braid is that of its numbered letters. -/
theorem toPerm_ofWord_eq {n : ℕ} (w : BraidWord n) (p : Fin n) :
    ((BraidGroup.toPerm (BraidGroup.ofWord w) p : Fin n) : ℕ) =
      natPerm ((natLetters w).map Prod.fst) p := by
  induction w generalizing p with
  | nil => simp [natLetters, natPerm]
  | cons a v ih =>
    rw [BraidGroup.toPerm_ofWord_cons, natLetters, List.map_cons, List.map_cons, natPerm_cons,
      Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    simp only [natLetters] at ih
    rw [← ih]
    simp only [Equiv.swap_apply_def, BraidGroup.left, BraidGroup.right, Fin.ext_iff, Prod.map_fst]
    split_ifs <;> rfl

end Canon.CableFormula

end
