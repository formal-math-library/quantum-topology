/-
The coend algebra as an algebra object, in the two forms of the library.
-/
import Canon.Bridge.Proofs.FactorizationHomology.GluingAlgebra.CoendDictionary
import Canon.CategoryTheory.Monoidal.Module.MomentMap

/-!
# The coend algebra as an algebra object

The maps between the two forms of a coend algebra keep its algebra object: the same object with the
same unit and product.
-/

universe v u

open CategoryTheory MonoidalCategory FactorizationHomology.Bridge

namespace SharedLemmasB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- Read in the second form, a coend algebra has the same algebra object. -/
theorem toMon_coendToOther (F : BraidedCategory.CoendAlgebra C)
    [∀ X : C, (tensorLeft X).IsLeftAdjoint] : (coendToOther F).toMon = F.toMon :=
  rfl

/-- Read in the first form, a coend algebra has the same algebra object. -/
theorem toMon_coendOfOther (F : Canon.CoendAlgebra C) : (coendOfOther F).toMon = F.toMon :=
  rfl

end SharedLemmasB
