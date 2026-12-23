/-
Tricategories with one monoidal bicategory as the morphisms between any two objects.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Defs.MonoidalBicategory
import Canon.Lemmas.StatementNotions.Tricategory.ConstantUnit

/-!
# Tricategories from a monoidal bicategory

* `StatementNotions.indiscreteTricategory ι M`: the tricategory with the objects `ι` in which the
  morphisms between any two objects are a monoidal bicategory `M`. With one object it is `M` as a
  tricategory.
-/

universe w v u u₀

open CategoryTheory Bicategory

namespace StatementNotions

variable {B : Type u} [Bicategory.{w, v} B]

/-- The tricategory with the objects `ι` in which the bicategory of morphisms between any two
objects is a monoidal bicategory `M`. The composite of two 1-morphisms is their tensor product, and
the identity 1-morphisms are the unit object. -/
def indiscreteTricategory (ι : Type u₀) (M : MonoidalBicategory B) :
    AlgebraicTricategory.{w, v, u, u₀} where
  Obj := ι
  Hom _ _ := B
  comp _ _ _ := M.tensor
  id _ := Pseudofunctor.constPt M.tensorUnit.unit
  associator _ _ _ _ := M.associator
  leftUnitor _ _ := constantLeft M.tensorUnit.leftUnitor
  rightUnitor _ _ := constantRight M.tensorUnit.rightUnitor
  pentagonator := M.pentagonator.app
  pentagonator_naturality := M.pentagonator.naturality
  middleUnit := M.twoUnitors.middleApp
  middleUnit_naturality := M.twoUnitors.middle_naturality
  leftUnit := M.twoUnitors.leftApp
  leftUnit_naturality := M.twoUnitors.left_naturality
  rightUnit := M.twoUnitors.rightApp
  rightUnit_naturality := M.twoUnitors.right_naturality
  associahedron := fun A B C D E => M.associahedron A B C D E
  unitPrisms := ⟨fun A C D => M.unitPrism₂ A C D, fun A A' D => M.unitPrism₃ A A' D⟩

end StatementNotions
