/-
The square of an identity cell.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.CellSquare
import Canon.Lemmas.TopologicalTheories.Fusion.TensorLift.AssocSquares

/-!
# The square of an identity cell

* `FarTopology.Fusion.cellSquare_idCell`: at an object the identity cell over a family of
  transformations is an identity square.
-/

universe w₀

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open HigherFusion OppEnd
open HigherFusion.LinearModuleEnd (cellApp cellIso)

variable {C : Type*} [Bicategory C] {MC : MonoidalBicategory C} {M : Type*} [Bicategory M]
  (k : Type w₀) [Field k] [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)]
  (A : ModuleTwoCategory MC M) {a : LinearModuleEnd k A}

/-- The square of the identity cell is the identity square. -/
theorem cellSquare_idCell (h : BraidFamily (OppEnd.monoidal k A).toTensorAssociator a)
    (X : LinearModuleEnd k A) (m : M) :
    cellSquare k A (idCell h) X m = X.1.toPseudofunctor.idOver ((h X).hom.trans.app m) :=
  Iso.ext (core_idSquare (D := M) (readRight k A (𝟙 a) X m) (readLeft k A X (𝟙 a) m)
    (X.1.mapId (a.1.obj m)) ((h X).hom.trans.app m)
    (cellIso k A ((tensorAssociator k A).tensorIdIso a X) m)
    (cellIso k A ((tensorAssociator k A).tensorIdIso X a) m)
    ((cellApp_tensorIdIso k A a X m).trans (core_unitRead (D := M) _).symm)
    (cellApp_tensorIdIso k A X a m))

end FarTopology.Fusion

end
