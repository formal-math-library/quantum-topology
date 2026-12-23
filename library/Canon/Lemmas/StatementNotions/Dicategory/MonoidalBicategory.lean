/-
The homotopy 2-category of a dicategory object is a monoidal bicategory.
-/
import Canon.StatementNotions.Dicategory.HomotopyTwoCategory.TwoUnitors

/-!
# The monoidal homotopy 2-category of a dicategory object

The homotopy 2-category of a dicategory object in symmetric monoidal categories is a monoidal
bicategory. Both sides of each axiom compare 1-morphisms that one isomorphism of 0-cells gives, and
there is only one such comparison.

## Main definitions

* `StatementNotions.HomotopyTwoCategory.monoidalBicategory C`: the homotopy 2-category of a dicategory
  object `C`, as a monoidal bicategory.
-/

universe u v

noncomputable section

open CategoryTheory Bicategory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory

namespace StatementNotions.HomotopyTwoCategory

attribute [local instance] Smc.monoidal Smc.symmetric Smc.braided

variable (C : Dicategory smc.{u, v})

/-- The unit of the tensor product, with its unitors and 2-unitors. -/
def monoidalUnit : Bicategory.TensorUnit (tensorAssociator C) (bundledPentagonator C) :=
  comparisonUnit (l := (leftTwoUnitor C).1) (m := (middleTwoUnitor C).1) (r := (rightTwoUnitor C).1)
    (fun _ _ => ⟨isCoherent_eqToIso (leftUnitor_tensorHom _ _) _ _⟩)
    (fun _ _ => ⟨isCoherent_eqToIso (triangle_tensorHom _ _) _ _⟩)
    fun _ _ => ⟨isCoherent_eqToIso_trans (rightUnitor_tensorHom _ _) _⟩

set_option synthInstance.maxSize 1000 in
/-- The homotopy 2-category is a monoidal bicategory. -/
def monoidalBicategory : MonoidalBicategory (HomotopyTwoCategory C) where
  __ := tensorAssociator C
  pentagonator := bundledPentagonator C
  associahedron _ _ _ _ _ := IsComparison.eq inferInstance inferInstance
  tensorUnit := (monoidalUnit C).toTensorUnit
  twoUnitors := (monoidalUnit C).twoUnitors
  unitPrism₂ := (monoidalUnit C).unitPrism₂
  unitPrism₃ := (monoidalUnit C).unitPrism₃

end StatementNotions.HomotopyTwoCategory
