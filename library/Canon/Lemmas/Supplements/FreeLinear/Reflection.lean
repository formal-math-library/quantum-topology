/-
The laws of the Drinfeld centre pass from the free linearisation to the monoidal bicategory.
-/
import Canon.Lemmas.Supplements.DrinfeldCentre.UnitLaws
import Canon.Lemmas.Supplements.FreeLinear.UnitCells
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.Laws

/-!
# Laws of the Drinfeld centre that hold in the free linearisation

The laws of the Drinfeld centre are equations between 2-morphisms.  So a monoidal bicategory obeys
them when its free linearisation does.

* `Supplements.FreeLinear.unitLaws_of`: the laws of the unit.
* `Supplements.FreeLinear.tensorLaws_of`: the laws of the tensor product.
* `Supplements.FreeLinear.centreLaws_of`: all laws of the centre.
-/

universe w₀ w v u

open CategoryTheory Bicategory HigherFusion FurtherProofs.EmergentFermions
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace Supplements

/-- The half-braiding of the unit object that is made of the two unitors. -/
def UnitLaws.halfBraiding {B : Type u} [Bicategory.{w, v} B] {M : MonoidalBicategory B}
    (U : UnitLaws M) : TwoHalfBraiding M M.tensorUnit.unit where
  braid := unitBraid M
  isEquivalence x := by
    obtain ⟨g, ⟨u⟩, ⟨c⟩⟩ := Bicategory.IsEquivalence.comp
      (f := M.tensorUnit.lApp x) (g := M.rInv x)
      ⟨_, ⟨MonoidalBicategory.modIso M.tensorUnit.leftUnitor.unit x⟩, ⟨M.lInvHomId x⟩⟩
      ⟨_, ⟨(M.rInvHomId x).symm⟩, ⟨M.rHomInvId x⟩⟩
    exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit u c, rfl⟩
  monoidality := unitMonoidality M
  monoidality_naturality := U.natural
  cocycle := U.cocycle

/-- The unit of the centre, from its laws. -/
theorem UnitLaws.exists_centreUnit {B : Type u} [Bicategory.{w, v} B] {M : MonoidalBicategory B}
    (U : UnitLaws M) : Nonempty (CentreUnit M) :=
  ⟨{ braiding := U.halfBraiding
     left := fun g => leftUnitorCell M g.app
     left_natural := fun g => leftUnitorCell_cellNatural M g.squares
     left_monoidal := U.left
     left_square := fun f => cellCompatible_lNat M f.cell
     right := fun g => rightUnitorCell M g.app
     right_natural := fun g => rightUnitorCell_cellNatural M g.squares
     right_monoidal := U.right
     right_square := fun f => cellCompatible_rNat M f.cell
     mu := U.mu }⟩

namespace FreeLinear

variable (k : Type w₀) [Field k] {B : Type u} [Bicategory.{w, v} B] {M : MonoidalBicategory B}

set_option maxHeartbeats 400000 in
/-- A monoidal bicategory obeys the laws of the unit when its linearisation does. -/
theorem unitLaws_of (U : UnitLaws (monoidal k M)) : UnitLaws M where
  natural {x y x' y'} g g' := Combination.of_injective (k := k) <| by
    have H := U.natural g g'
    rw [unitMonoidality_of] at H
    exact H
  cocycle x y z := (cocycle_of k).1 <| by
    rw [← unitMonoidality_of]
    exact U.cocycle x y z
  left g := cellMonoidal_of k <| by
    erw [← tensorMonoidality_of, ← unitMonoidality_of, ← leftUnitorCell_of]
    exact U.left (halfBraiding k g)
  right g := cellMonoidal_of k <| by
    erw [← tensorMonoidality_of, ← unitMonoidality_of, ← rightUnitorCell_of]
    exact U.right (halfBraiding k g)
  mu h g := (cellCompatible_of k).1 <| by
    erw [← compCell_of, ← tensorCell_of, ← tensorCell_of, ← idCell_of, ← idCell_of,
      ← associatorCell_of, ← leftUnitorCell_of, ← rightUnitorCell_of]
    exact U.mu (halfBraiding k h) (halfBraiding k g)

set_option maxHeartbeats 400000 in
/-- A monoidal bicategory obeys the laws of the tensor product when its linearisation does. -/
theorem tensorLaws_of (L : TensorLaws (monoidal k M)) : TensorLaws M where
  cocycle h g x y z := (cocycle_of k).1 <| by
    rw [← tensorFamilySquares_of, ← tensorMonoidality_of]
    exact L.cocycle (halfBraiding k h) (halfBraiding k g) x y z
  associator h g l := cellMonoidal_of k <| by
    erw [← tensorMonoidality_of, ← tensorMonoidality_of, ← tensorMonoidality_of,
      ← tensorMonoidality_of, ← associatorCell_of]
    exact L.associator (halfBraiding k h) (halfBraiding k g) (halfBraiding k l)
  cellCompatible_pentagonator h g l m := (cellCompatible_of k).1 <| by
    erw [← compCell_of, ← compCell_of, ← compCell_of, ← tensorCell_of, ← tensorCell_of,
      ← idCell_of, ← idCell_of, ← associatorCell_of, ← associatorCell_of, ← associatorCell_of,
      ← associatorCell_of, ← associatorCell_of]
    exact L.cellCompatible_pentagonator (halfBraiding k h) (halfBraiding k g) (halfBraiding k l)
      (halfBraiding k m)

set_option maxHeartbeats 400000 in
/-- A monoidal bicategory obeys the laws of the centre when its linearisation does. -/
theorem centreLaws_of (U : UnitLaws (monoidal k M)) (L : CentreLaws (monoidal k M)) :
    CentreLaws M where
  toTensorLaws := tensorLaws_of k L.toTensorLaws
  exists_unit := (unitLaws_of k U).exists_centreUnit
  braiding h g := cellMonoidal_of k <| by
    erw [← tensorMonoidality_of, ← tensorMonoidality_of, ← braidingCell_of]
    exact L.braiding (halfBraiding k h) (halfBraiding k g)
  cellCompatible_monoidality h g l := (cellCompatible_of k).1 <| by
    erw [← compCell_of, ← compCell_of, ← compCell_of, ← compCell_of, ← tensorCell_of,
      ← tensorCell_of, ← idCell_of, ← idCell_of, ← associatorCell_of, ← associatorCell_of,
      ← associatorCell_of, ← braidingCell_of, ← braidingCell_of, ← braidingCell_of]
    exact L.cellCompatible_monoidality (halfBraiding k h) (halfBraiding k g) (halfBraiding k l)
  braidingCell_composite h g l γ hγ := cellOf_injective k <| by
    erw [← compCell_of, ← compCell_of, ← compCell_of, ← compCell_of, ← tensorCell_of,
      ← tensorCell_of, ← idCell_of, ← idCell_of, ← associatorCell_of, ← associatorCell_of,
      ← braidingCell_of, ← braidingCell_of, ← braidingCell_of, ← tensorFamilySquares_of,
      ← tensorMonoidality_of]
    refine L.braidingCell_composite (halfBraiding k h) (halfBraiding k g) (halfBraiding k l)
      (cellOf k γ) ?_
    have H := (cellCompatible_of k).2 hγ
    erw [← idCell_of, ← compCell_of, ← associatorCell_of] at H
    exact H

end FreeLinear

end Supplements
