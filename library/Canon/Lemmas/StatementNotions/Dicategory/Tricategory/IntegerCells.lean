/-
The tricategory whose 3-morphisms are the integers.
-/
import Canon.Lemmas.StatementNotions.Dicategory.Tricategory.IntegerScalars
import Canon.StatementNotions.Dicategory.Tricategory.Pentagonator
import Canon.StatementNotions.Dicategory.Tricategory.TwoUnitors

/-!
# The tricategory whose 3-morphisms are the integers

The dicategory object of the integers has one 1-morphism `loop`. Its pentagonator and its 2-unitors
are integers.

## Main results

* `StatementNotions.IntegerCells.integer_pentagonator`, `StatementNotions.IntegerCells.integer_left`,
  `StatementNotions.IntegerCells.integer_middle`, `StatementNotions.IntegerCells.integer_right`: the
  pentagonator and the 2-unitors are `-shift` and `shift`, for the integer `shift` of the chosen
  associator.
-/

noncomputable section

namespace StatementNotions.IntegerCells

open CategoryTheory FieldTheoryResults HomBicategory

theorem integer_pentagonator :
    integer ((pentagonator dicategory).app loop loop loop loop).hom = -shift := by
  have h₂ : turn (.twoAssociators loop loop loop loop) = shift + shift := turn_comp _ _
  have h₃ : turn (.threeAssociators loop loop loop loop) = shift + 0 + (shift + (0 + shift)) :=
    (turn_comp _ _).trans (congrArg₂ _ (turn_beside _ _)
      ((turn_comp _ _).trans (congrArg _ (turn_beside _ _))))
  refine (integer_compare (.threeAssociators loop loop loop loop)
    (.twoAssociators loop loop loop loop) (assocTight_pentagon loop loop loop loop)).trans ?_
  rw [h₂, h₃]
  ring

theorem integer_left : integer ((twoUnitors dicategory).left loop loop).hom = shift := by
  change 0 + (0 + (shift + 0)) = _
  ring

theorem integer_middle : integer ((twoUnitors dicategory).middle loop loop).hom = shift := by
  change 0 + (0 + (shift + 0) + (0 + 0)) = _
  ring

theorem integer_right : integer ((twoUnitors dicategory).right loop loop).hom = shift := by
  change 0 + (shift + 0) + (0 + 0) = _
  ring

end StatementNotions.IntegerCells

end
