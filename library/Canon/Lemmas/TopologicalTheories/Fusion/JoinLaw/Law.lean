/-
The module law of joining three.
-/
import Canon.Lemmas.Bicategory.OverUnder
import Canon.Lemmas.TopologicalTheories.Fusion.JoinLaw.Squares

/-!
# The module law of joining three

Joining three commutes with the comparisons of alpha induction: both sides lie over 2-cells of the
acting bicategory along the free module 2-functor, and those agree.

* `FarTopology.Fusion.legsComm_joinCellLaw`: the law.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion HigherFusion.Reduction
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open ModuleTwoCategory (regular)

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (A : ModuleTwoCategory MC M)
  {β : Braiding MC.toTensorAssociator} (H : Hexagonators β) (c x y z : C) (m : M)

/-- **Joining three commutes with the comparisons.** -/
theorem legsComm_joinCellLaw
    (hbase : LegsComm (baseSource H c x y z) (baseTarget H c x y z)
      (baseActJoin c x y z) (joinCell (regular MC) x y z c).hom) :
    LegsComm (joinSourceSquare A H c x y z m) (joinTargetSquare A H c x y z m)
      (actJoin A c x y z m).hom (joinCell A x y z (A.actObj c m)).hom := by
  let G := A.freeFunctor m
  let P := A.freePseudofunctor m
  have hj := overCell_of_eq_squares P (overCell_joinCell G x y z c)
    (congrArg (P.compOver (liftAt G x y (G.χApp z c)))
      (congrArg₂ P.compOver (liftCell_free A (MC.tensorObj x y) z c m)
        (passNat_free A (MC.assocApp x y z) c m)))
    (congrArg₂ P.compOver (congrArg (actSquare G (𝟙 x)) (liftCell_free A y z c m))
      (liftCell_free A x (MC.tensorObj y z) c m))
  have hl := (overCell_joinSource A H c x y z m).comp (hj.whiskerLeft (F := P) _)
  have hr := ((overCell_actJoin A c x y z m).whiskerRight (F := P) _).comp
    (overCell_joinTarget A H c x y z m)
  have he : Bicategory.IsEquivalence (actInvApp A (MC.tensorObj x (MC.tensorObj y z)) c m) :=
    ⟨_, ⟨(actCounit A (MC.tensorObj x (MC.tensorObj y z)) c m).symm⟩,
      ⟨(A.assocUnit (MC.tensorObj x (MC.tensorObj y z)) c m).symm⟩⟩
  exact Pseudofunctor.OverCell.unique_under (F := P) he hr hl hbase

end FarTopology.Fusion

end
