/-
Additive invariants of sliced tangle diagrams under local replacements.
-/
import Canon.Published3.Tangle.SlicedIsotopy
import Canon.Published3.Tangle.Writhe

/-!
# Additive invariants of sliced tangle diagrams

A quantity that is the sum of contributions of the elementary tangles of a diagram is invariant
under local replacements when both sides of each replacement have the same sum.  The signs of the
crossings are such contributions for the framed moves of Turaev.
-/

universe u v

namespace Published3

open Diagram.Layered Piece

variable {I : Type u} {K : Type v} {bot top : K → List (TangleEnd I)}
  {R : List (SimpleTangle I K) → List (SimpleTangle I K) → Prop}

/-- The sum of the contributions `f` of the elementary tangles of a word. -/
def wordSum {A : Type*} [AddCommMonoid A] (f : ElementaryTangle I K → A)
    (w : List (SimpleTangle I K)) : A :=
  (w.map fun l => f l.2.1).sum

section

variable {A : Type*} [AddCommMonoid A] (f : ElementaryTangle I K → A)

/-- The sum of a word that consists of two words. -/
theorem wordSum_append (w w' : List (SimpleTangle I K)) :
    wordSum f (w ++ w') = wordSum f w + wordSum f w' := by
  simp [wordSum]

/-- Vertical strands contribute nothing. -/
theorem wordSum_whisker (p q : List (TangleEnd I)) (w : List (SimpleTangle I K)) :
    wordSum f (w.map (Layer.whisker p q)) = wordSum f w := by
  rw [wordSum, List.map_map]
  rfl

/-- Equivalent diagrams have the same sum when the two sides of each replacement have. -/
theorem SlicedTangle.LocallyEquivalent.wordSum_eq
    (hf : ∀ M M', R M M' → wordSum f M = wordSum f M') {s t : List (TangleEnd I)}
    {T T' : SlicedTangle bot top s t} (h : LocallyEquivalent R T T') :
    wordSum f T.1 = wordSum f T'.1 := by
  induction h with
  | refl T => rfl
  | symm T T' _ ih => exact ih.symm
  | trans T T' T'' _ _ ih ih' => exact ih.trans ih'
  | rel T T' h =>
    obtain ⟨B, C, M, M', p, q, hM, e, e'⟩ := h
    rw [e, e', wordSum_append, wordSum_append, wordSum_append, wordSum_append, wordSum_whisker,
      wordSum_whisker, hf M M' hM]

end

/-- The two sides of a framed move of Turaev have the same sum of signs. -/
theorem FramedMove.wordSum_sign {M M' : List (SimpleTangle I K)} (h : FramedMove bot top M M') :
    wordSum ElementaryTangle.sign M = wordSum ElementaryTangle.sign M' := by
  simp only [wordSum]
  rcases h with ⟨hM, hs⟩ | ⟨a, o, rfl, rfl⟩
  · rcases hM with ⟨g, h, m, rfl, rfl⟩ | ⟨a, rfl, rfl⟩ | ⟨a, rfl, rfl⟩ |
      ⟨⟨i, b⟩, ⟨j, c⟩, o, rfl, rfl⟩ | ⟨⟨i, b⟩, ⟨j, c⟩, o, rfl, rfl⟩ |
      ⟨⟨i, b⟩, ⟨j, c⟩, o, rfl, rfl⟩ | ⟨a, b, c, o, rfl, rfl⟩ | ⟨z, k, o, h⟩
    · simp [add_comm]
    · simp [ElementaryTangle.sign, cup, cap]
    · simp [ElementaryTangle.sign, cup, cap]
    · cases b <;> cases c <;> cases o <;>
        simp [ElementaryTangle.sign, cap, cross, TangleEnd.flip]
    · cases b <;> cases c <;> cases o <;>
        simp [ElementaryTangle.sign, cup, cross, TangleEnd.flip]
    · cases b <;> cases c <;> cases o <;> simp [ElementaryTangle.sign, cross]
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      omega
    · exact absurd ⟨z, k, o, h⟩ hs
  · simp [ElementaryTangle.sign, cup, cap, cross]

end Published3
