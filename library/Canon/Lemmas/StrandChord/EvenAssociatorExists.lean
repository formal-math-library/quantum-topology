/-
An associator without part of odd degree over the complex numbers.
-/
import Canon.Lemmas.KZAssociator.Rescale
import Canon.Lemmas.StrandChord.KZ
import Canon.Lemmas.StrandChord.DrinfeldSeries
import Canon.Lemmas.StrandChord.EvenAssociator

/-!
# Existence of an even associator over the complex numbers

Twisting a Drinfeld associator with parameter `1` gives an associator whose coproduct is its square
and which has no part of odd degree.

## Main results

* `StrandChord.exists_isAssociator_even_complex`: the even associator.
-/

open scoped TensorProduct

namespace StrandChord

open CompletedChordAlgebra Diagram

/-- Over the complex numbers there is an associator whose coproduct is its square and which has
no part of odd degree. -/
theorem exists_isAssociator_even_complex :
    ∃ Φ : CompletedChordAlgebra ℂ (Fin 3), IsAssociator ℂ Φ ∧ IsComulSquare ℂ Φ ∧
      ∀ d, (-1 : ℂ) ^ d • GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 3)) d Φ =
        GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 3)) d Φ := by
  obtain ⟨φ, hφ⟩ := Associator.exists_isDrinfeldAssociator_one
  exact exists_isAssociator_even ℂ (isAssociator_evalChords hφ)
    (isComulSquare_evalChords ℂ 1 hφ.groupLike)

end StrandChord
