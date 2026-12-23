/-
Longest reduced words in rank zero and in types `A₁`, `A₂` and `B₂`.
-/
import Canon.Lemmas.RootSystem.ReducedWord
import Canon.Lemmas.QuantumGroup.CartanExamples

/-!
# Longest reduced words in small rank

* `QuantumGroup.CartanDatum.isLongestWord_nil_of_isEmpty`: for a Cartan datum on an empty index
  set the empty word is the longest reduced word.
* `QuantumGroup.CartanDatum.isLongestWord_typeA_one`: in type `A₁` the word `[0]`.
* `QuantumGroup.CartanDatum.isLongestWord_typeA_two`: in type `A₂` the word `[0, 1, 0]`.
* `QuantumGroup.CartanDatum.isLongestWord_typeA_two'`,
  `QuantumGroup.CartanDatum.isLongestWord_typeA_two_iff`: in type `A₂` the word `[1, 0, 1]` as
  well, and no other.
* `QuantumGroup.CartanDatum.isLongestWord_typeB2`: in type `B₂` the word `[0, 1, 0, 1]`.
-/

namespace QuantumGroup

namespace CartanDatum

/-- For a Cartan datum on an empty index set the only word is the empty word, which is the
longest reduced word. -/
theorem isLongestWord_nil_of_isEmpty {I : Type*} [IsEmpty I] (C : CartanDatum I) :
    C.IsLongestWord [] := by
  refine ⟨isReducedWord_nil C, fun w' _ => ?_⟩
  rcases w' with _ | ⟨i, w'⟩
  · exact le_rfl
  · exact isEmptyElim i

/-- In type `A₁` the one-letter word is the longest reduced word. -/
theorem isLongestWord_typeA_one : (typeA 1).IsLongestWord [0] := by
  refine (isReducedWord_singleton _ 0).isLongestWord _ fun u => ?_
  induction u with
  | nil => exact ⟨[], by simp, rfl⟩
  | cons i u ih =>
    obtain ⟨u', hlen, hprod⟩ := ih
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    rcases u' with _ | ⟨j, u'⟩
    · exact ⟨[0], by simp, by rw [wordProd_cons, wordProd_cons, hprod]⟩
    · have hj : j = 0 := Subsingleton.elim _ _
      subst hj
      have hu' : u' = [] := by
        simp only [List.length_cons, List.length_nil] at hlen
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst hu'
      exact ⟨[], by simp, by
        rw [wordProd_cons, ← hprod, ← wordProd_cons, wordProd_cons_cons_self]⟩

/-- In type `A₂` the word `[0, 1, 0]` is a longest reduced word. -/
theorem isLongestWord_typeA_two : (typeA 2).IsLongestWord [0, 1, 0] :=
  RankTwo.isLongestWord_of_forall _ _ (RankTwo.isReducedWord_of_forall _ _ (by decide)) (by decide)

/-- In type `A₂` the word `[1, 0, 1]` is a longest reduced word. -/
theorem isLongestWord_typeA_two' : (typeA 2).IsLongestWord [1, 0, 1] :=
  RankTwo.isLongestWord_of_forall _ _ (RankTwo.isReducedWord_of_forall _ _ (by decide)) (by decide)

/-- In type `A₂` the longest reduced words are exactly the two words `[0, 1, 0]` and
`[1, 0, 1]`. -/
theorem isLongestWord_typeA_two_iff (w : List (Fin 2)) :
    (typeA 2).IsLongestWord w ↔ w = [0, 1, 0] ∨ w = [1, 0, 1] := by
  constructor
  · intro hw
    have h1 : w.length ≤ 3 := isLongestWord_typeA_two.2 w hw.1
    have h2 : 3 ≤ w.length := hw.2 _ isLongestWord_typeA_two.1
    have h3 : w.length = 3 := le_antisymm h1 h2
    match w, h3 with
    | [a, b, c], _ =>
      by_cases hab : a = b
      · subst hab
        exact absurd hw.1 (not_isReducedWord_of_adjacent _ [] a [c])
      by_cases hbc : b = c
      · subst hbc
        exact absurd hw.1 (not_isReducedWord_of_adjacent _ [a] b [])
      fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all
  · rintro (rfl | rfl)
    · exact isLongestWord_typeA_two
    · exact isLongestWord_typeA_two'

/-- In type `B₂` the word `[0, 1, 0, 1]` is a longest reduced word. -/
theorem isLongestWord_typeB2 : typeB2.IsLongestWord [0, 1, 0, 1] :=
  RankTwo.isLongestWord_of_forall _ _ (RankTwo.isReducedWord_of_forall _ _ (by decide)) (by decide)

end CartanDatum

end QuantumGroup
