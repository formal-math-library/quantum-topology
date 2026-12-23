/-
Longest reduced words of a Cartan datum of rank one.
-/
import Canon.Lemmas.RootSystem.ReducedWord

/-!
# Longest reduced words in rank one

For a Cartan datum on an index set with one element the Weyl group has two elements, and the
one-letter word is its only longest reduced word.

* `QuantumGroup.CartanDatum.isLongestWord_singleton`: the one-letter word is a longest reduced
  word when the index set has at most one element.
* `QuantumGroup.CartanDatum.not_isLongestWord_nil`,
  `QuantumGroup.CartanDatum.not_isLongestWord_cons_cons_self`: the empty word, over a non-empty
  index set, and a word that starts with a repeated letter are not longest reduced words.
* `QuantumGroup.CartanDatum.IsLongestWord.eq_singleton`: the one-letter word is the only longest
  reduced word when the index set has at most one element.
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} (C : CartanDatum I)

/-- When the index set has at most one element, a one-letter word is a longest reduced word. -/
theorem isLongestWord_singleton [Subsingleton I] (i : I) : C.IsLongestWord [i] := by
  refine (C.isReducedWord_singleton i).isLongestWord _ fun u => ?_
  induction u with
  | nil => exact ⟨[], by simp, rfl⟩
  | cons j u ih =>
    obtain ⟨u', hlen, hprod⟩ := ih
    obtain rfl : j = i := Subsingleton.elim _ _
    rcases u' with _ | ⟨k, u'⟩
    · exact ⟨[j], by simp, by rw [wordProd_cons, wordProd_cons, hprod]⟩
    · obtain rfl : k = j := Subsingleton.elim _ _
      have hu' : u' = [] := by
        simp only [List.length_cons, List.length_nil] at hlen
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst hu'
      exact ⟨[], by simp, by
        rw [wordProd_cons, ← hprod, ← wordProd_cons, wordProd_cons_cons_self]⟩

/-- The empty word is not a longest reduced word when the index set is not empty. -/
theorem not_isLongestWord_nil [Nonempty I] : ¬ C.IsLongestWord [] := by
  intro h
  obtain ⟨i⟩ := ‹Nonempty I›
  have := h.2 [i] (C.isReducedWord_singleton i)
  simp at this

/-- A word that starts with a repeated letter is not a longest reduced word: it is not
reduced. -/
theorem not_isLongestWord_cons_cons_self (i : I) (w : List I) :
    ¬ C.IsLongestWord (i :: i :: w) :=
  fun h => C.not_isReducedWord_of_adjacent [] i w h.1

variable {C}

/-- When the index set has at most one element, the one-letter word is the only longest reduced
word. -/
theorem IsLongestWord.eq_singleton [Subsingleton I] {w : List I} (hw : C.IsLongestWord w)
    (i : I) : w = [i] := by
  rcases w with _ | ⟨j, _ | ⟨k, u⟩⟩
  · have : Nonempty I := ⟨i⟩
    exact absurd hw C.not_isLongestWord_nil
  · rw [Subsingleton.elim j i]
  · rw [Subsingleton.elim k j] at hw
    exact absurd hw (C.not_isLongestWord_cons_cons_self j u)

end CartanDatum

end QuantumGroup
