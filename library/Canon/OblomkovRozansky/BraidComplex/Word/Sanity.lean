/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.AdjacentOrder
import Canon.Lemmas.OblomkovRozansky.InverseRelation
import Canon.Lemmas.StatementNotions.OblomkovRozansky.ClassesDistinct
import Canon.Lemmas.StatementNotions.OblomkovRozansky.WordClass
import Canon.OblomkovRozansky.BraidComplex.Word
import Canon.OblomkovRozansky.Generators.Sanity

/-!
# Tests of the product of the letters of a word

* A letter `σ i` has a positive crossing, its inverse a negative one.
* The product of `σ i` and its inverse is the unit; on two strands a single letter is not.
* A word has the class of the product of its letters closed by any unit, for any unit and
  crossings that satisfy their predicates.
* The class of a word depends only on its braid, and concatenation is convolution in the same order.
* The order of two adjacent crossings matters.
-/

noncomputable section

open CategoryTheory MatrixFactorization Braid

namespace OblomkovRozansky.WordFactorizationSanity

variable {n : ℕ}

/-- The letters read the crossings of their signs. -/
theorem letter_sign (i : Fin (n - 1)) :
    IsPositiveCrossing i (wordFactorization [(i, true)]) ∧
      IsNegativeCrossing i (wordFactorization [(i, false)]) :=
  ⟨isPositiveCrossing_positiveCrossingFactorization i,
    isNegativeCrossing_negativeCrossingFactorization i⟩

/-- A letter followed by its inverse is the unit. -/
theorem inverse_word (i : Fin (n - 1)) :
    Nonempty ((homotopyClass n).obj (wordFactorization [(i, true), (i, false)]) ≅
      (homotopyClass n).obj (wordFactorization ([] : List (Fin (n - 1) × Bool)))) :=
  nonempty_iso_convolutionObj_positive_negative (isUnitFactorization_unitMatrixFactorization n)
    (isPositiveCrossing_positiveCrossingFactorization i)
    (isNegativeCrossing_negativeCrossingFactorization i)

/-- On two strands a single letter does not have the class of the empty word. -/
theorem letter_not_unit (s : Bool) :
    IsEmpty ((homotopyClass 2).obj (wordFactorization [(⟨0, by decide⟩, s)]) ≅
      (homotopyClass 2).obj (wordFactorization ([] : List (Fin (2 - 1) × Bool)))) := by
  cases s
  · exact ClassesDistinct.isEmpty_iso_crossing_unit
      (Or.inl (isNegativeCrossing_negativeCrossingFactorization _))
      (isUnitFactorization_unitMatrixFactorization 2)
  · exact ClassesDistinct.isEmpty_iso_crossing_unit
      (Or.inr (isPositiveCrossing_positiveCrossingFactorization _))
      (isUnitFactorization_unitMatrixFactorization 2)

/-- A word has the class of the product of its letters followed by a unit, for any unit and
crossings with their predicates: neither the chosen generators nor the missing unit at the end
matter. -/
theorem word_eq_braidFactorization
    {U : MixedFactorization (configurationSpace n 2) (potential n)}
    {P N : Fin (n - 1) → MixedFactorization (configurationSpace n 2) (potential n)}
    (hU : IsUnitFactorization U) (hP : ∀ i, IsPositiveCrossing i (P i))
    (hN : ∀ i, IsNegativeCrossing i (N i)) :
    ∀ w, Nonempty ((homotopyClass n).obj (wordFactorization w) ≅
      (homotopyClass n).obj (braidFactorization U P N w)) := by
  have hl : ∀ a : Fin (n - 1) × Bool, Nonempty ((homotopyClass n).obj (letterFactorization a) ≅
      (homotopyClass n).obj (if a.2 then P a.1 else N a.1)) := fun a => by
    rcases a with ⟨i, _ | _⟩
    · exact GeneratorsSanity.negative_unique i
        (isNegativeCrossing_negativeCrossingFactorization i) (hN i)
    · exact GeneratorsSanity.positive_unique i
        (isPositiveCrossing_positiveCrossingFactorization i) (hP i)
  intro w
  induction w with
  | nil => exact GeneratorsSanity.unit_unique (isUnitFactorization_unitMatrixFactorization n) hU
  | cons a w ih =>
    obtain ⟨f⟩ := hl a
    cases w with
    | nil =>
      obtain ⟨r⟩ := hU.nonempty_rightUnitor
      exact ⟨f ≪≫ (r.app _).symm⟩
    | cons b w =>
      obtain ⟨e⟩ := ih
      exact ⟨(convolution n).mapIso (f.prod e)⟩

/-- The braid relations hold for words: the class of the product of the letters depends only on
the braid of the word. -/
theorem word_class_of_braid {w w' : List (Fin (n - 1) × Bool)}
    (h : BraidGroup.mk n (FreeGroup.mk w) = BraidGroup.mk n (FreeGroup.mk w')) :
    Nonempty ((homotopyClass n).obj (wordFactorization w) ≅
      (homotopyClass n).obj (wordFactorization w')) :=
  nonempty_wordFactorization_congr h

/-- Concatenation of words is convolution, the first word being the left factor. -/
theorem word_append (w w' : List (Fin (n - 1) × Bool)) :
    Nonempty ((homotopyClass n).obj (wordFactorization (w ++ w')) ≅
      (convolution n).obj ((homotopyClass n).obj (wordFactorization w),
        (homotopyClass n).obj (wordFactorization w'))) :=
  nonempty_wordFactorization_append w w'

/-- On three strands the words `σ₁⁻¹ σ₂⁻¹` and `σ₂⁻¹ σ₁⁻¹` have different classes. -/
theorem adjacent_letters_not_comm :
    IsEmpty ((homotopyClass 3).obj (wordFactorization [(0, false), (1, false)]) ≅
      (homotopyClass 3).obj (wordFactorization [(1, false), (0, false)])) :=
  isEmpty_iso_adjacent (isNegativeCrossing_negativeCrossingFactorization _)
    (isNegativeCrossing_negativeCrossingFactorization _)

end OblomkovRozansky.WordFactorizationSanity

end
