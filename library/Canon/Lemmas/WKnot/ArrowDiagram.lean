import Canon.WKnot.ArrowDiagram
import Canon.Lemmas.WKnot.Word
import Mathlib.Data.List.Permutation

/-!
# The arrow diagram of a word

The arrow diagram `ArrowDiagram.ofWord w` is defined on valid words by renumbering, does not
depend on the names of the arrows, and gives back every arrow diagram from its own word.
-/

namespace WKnot

open List

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- The renumbering of a word is an arrow word exactly when the word is valid. -/
theorem isArrowWord_renumber_iff {w : List (ι ⊕ ι)} : IsArrowWord (renumber w) ↔ Valid w :=
  renumber_isArrowWord_iff

namespace ArrowDiagram

theorem ext_word {D D' : ArrowDiagram} (h : D.word = D'.word) : D = D' := by
  cases D; cases D'; simp only [mk.injEq]; exact h

theorem word_ofWord {w : List (ι ⊕ ι)} (h : Valid w) : (ofWord w).word = renumber w := by
  simp [ofWord, isArrowWord_renumber_iff.2 h]

theorem ofWord_of_not_valid {w : List (ι ⊕ ι)} (h : ¬ Valid w) :
    ofWord w = ⟨[], by decide⟩ := by
  simp [ofWord, isArrowWord_renumber_iff, h]

/-- The arrow diagram of a word does not depend on the names of the arrows. -/
theorem ofWord_map (f : ι → κ) (w : List (ι ⊕ ι)) (hf : Set.InjOn f (arrows w)) :
    ofWord (w.map (Sum.map f f)) = ofWord w := by
  unfold ofWord
  simp only [renumber_map f w hf]

theorem valid_word (D : ArrowDiagram) : Valid D.word :=
  valid_of_tails_eq_range D.isArrowWord.1 D.isArrowWord.2

theorem renumber_word (D : ArrowDiagram) : renumber D.word = D.word :=
  renumber_eq_self D.isArrowWord.1 D.isArrowWord.2

/-- Every arrow diagram is the arrow diagram of its own word. -/
theorem ofWord_word (D : ArrowDiagram) : ofWord D.word = D :=
  ext_word (by rw [word_ofWord D.valid_word, renumber_word])

theorem degree_ofWord {w : List (ι ⊕ ι)} (h : Valid w) : (ofWord w).degree = (tails w).length := by
  rw [degree, word_ofWord h, tails_renumber, length_map]

theorem degree_ofWord_of_perm {u v : List (ι ⊕ ι)} (h : Valid u) (p : u ~ v) :
    (ofWord v).degree = (ofWord u).degree := by
  rw [degree_ofWord h, degree_ofWord (h.perm p), (Perm.tails p).length_eq]

/-- Exchanging two letters of the word of a diagram does not change the number of arrows. -/
theorem degree_ofWord_swapLetters (D : ArrowDiagram) {x y : ℕ ⊕ ℕ} (hx : x ∈ D.word)
    (hy : y ∈ D.word) : (ofWord (swapLetters x y D.word)).degree = D.degree := by
  rw [degree_ofWord_of_perm D.valid_word (swapLetters_perm hx hy D.valid_word.nodup).symm,
    ofWord_word]

/-- Deleting an arrow of a valid word lowers the number of arrows by one. -/
theorem degree_ofWord_deleteArrow {w : List (ι ⊕ ι)} (h : Valid w) {a : ι} (ha : a ∈ tails w) :
    (ofWord (deleteArrow a w)).degree + 1 = (tails w).length := by
  rw [degree_ofWord (h.deleteArrow a), tails_deleteArrow]
  have e : (tails w).filter (fun b => decide (b ≠ a)) = (tails w).erase a := by
    rw [h.1.erase_eq_filter]
    refine filter_congr fun b _ => ?_
    by_cases hb : b = a <;> simp [hb]
  rw [e, length_erase_of_mem ha]
  have : 0 < (tails w).length := length_pos_of_mem ha
  omega

/-- The word of a diagram with `n` arrows is a rearrangement of the tails and the heads of
the arrows `0, …, n - 1`. -/
theorem word_perm (D : ArrowDiagram) :
    D.word ~ (List.range D.degree).map Sum.inl ++ (List.range D.degree).map Sum.inr := by
  have h := perm_tails_heads D.word
  have h1 : tails D.word = List.range D.degree := D.isArrowWord.1
  have h2 : heads D.word ~ List.range D.degree := h1 ▸ D.isArrowWord.2
  rw [h1] at h
  exact h.trans (Perm.append_left _ (h2.map _))

/-- The only diagram without arrows is the empty one. -/
theorem word_eq_nil_of_degree_eq_zero {D : ArrowDiagram} (h : D.degree = 0) : D.word = [] := by
  have hp := word_perm D
  rw [h] at hp
  simpa using hp

/-- There are exactly two diagrams with one arrow. -/
theorem word_of_degree_eq_one {D : ArrowDiagram} (h : D.degree = 1) :
    D.word = [Sum.inl 0, Sum.inr 0] ∨ D.word = [Sum.inr 0, Sum.inl 0] := by
  have hp := word_perm D
  rw [h] at hp
  have key : ∀ w ∈ ([Sum.inl 0, Sum.inr 0] : List (ℕ ⊕ ℕ)).permutations',
      w = [Sum.inl 0, Sum.inr 0] ∨ w = [Sum.inr 0, Sum.inl 0] := by decide
  exact key D.word (mem_permutations'.2 hp)

end ArrowDiagram

end WKnot
