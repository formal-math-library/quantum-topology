import Canon.Lyubashenko.Proofs.Contraction.Events
import Canon.Lyubashenko.Proofs.Contraction.Value
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CircleEvaluation

/-!
# The contraction of a circle with one kink

The value is kept apart from the invariance under Kirby moves, so that the files which only
compute it do not rest on the moves.

## Main definitions

* `Lyubashenko.Contraction.kinkVal`: the contraction of the circle with one kink of a given sign.
-/

open CategoryTheory MonoidalCategory
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat

noncomputable section

namespace Lyubashenko.Contraction

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] {F : C} (j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F)
  (α : 𝟙_ C ⟶ F)

/-- The contraction of the circle with one kink of the sign `o`. -/
abbrev kinkVal (o : Bool) : lineObj ([] : List (TangleEnd C)) ⟶ 𝟙_ C :=
  zv j α (evs (kinkCircleDiagram (0 : Fin 1) o).slices) []

end Lyubashenko.Contraction
