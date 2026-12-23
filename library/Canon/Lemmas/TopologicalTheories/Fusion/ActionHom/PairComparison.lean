/-
The comparison of two successive actions with the action of the tensor product.
-/
import Canon.Lemmas.Bicategory.WhiskerEquivalence
import Canon.Lemmas.TopologicalTheories.Fusion.CentralCell.PairPost

/-!
# Two successive actions and the action of a tensor product

For objects `x`, `y` the inverse associativities `x ▷ (y ▷ m) ⟶ (x ⊗ y) ▷ m` commute with the
composites `c ▷ - ⟶ - ▷ c` of alpha induction at `x`, `y` and at `x ⊗ y` up to the only cell that
lies over `pairPost` along the equivalence of an inverse associativity and an associator.

* `FarTopology.Fusion.actCancelMap`, `FarTopology.Fusion.actCancelMapInv`: associators
  cancelled under the action.
* `FarTopology.Fusion.pairEndInv`, `FarTopology.Fusion.pairEndUnit`,
  `FarTopology.Fusion.pairEndCounit`: the inverse of that equivalence.
* `FarTopology.Fusion.pairComparison`: the cell.
* `FarTopology.Fusion.pairComparison_whiskerRight`: its law.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open HigherFusion

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (A : ModuleTwoCategory MC M)

/-- The inverse of an inverse associativity followed by an associator. -/
abbrev pairEndInv (x y c : C) (m : M) :
    A.actObj (MC.tensorObj x (MC.tensorObj y c)) m ⟶
      A.actObj (MC.tensorObj x y) (A.actObj c m) :=
  A.actHom (MC.assocInvApp x y c) (𝟙 m) ≫ A.assocApp (MC.tensorObj x y) c m

/-- An associator of the tensor product cancelled against its inverse under the action. -/
def actCancelMap (x y c : C) (m : M) :
    A.actHom (MC.assocApp x y c) (𝟙 m) ≫ A.actHom (MC.assocInvApp x y c) (𝟙 m) ≅
      𝟙 (A.actObj (MC.tensorObj (MC.tensorObj x y) c) m) :=
  ((A.freePseudofunctor m).mapUnitIso (MC.assocUnitIso x y c)).symm

/-- The same in the other order. -/
def actCancelMapInv (x y c : C) (m : M) :
    A.actHom (MC.assocInvApp x y c) (𝟙 m) ≫ A.actHom (MC.assocApp x y c) (𝟙 m) ≅
      𝟙 (A.actObj (MC.tensorObj x (MC.tensorObj y c)) m) :=
  ((A.freePseudofunctor m).mapUnitIso (MC.assocCounitIso x y c).symm).symm

/-- Its unit. -/
def pairEndUnit (x y c : C) (m : M) :
    𝟙 (A.actObj (MC.tensorObj x y) (A.actObj c m)) ≅
      (actInvApp A (MC.tensorObj x y) c m ≫ A.actHom (MC.assocApp x y c) (𝟙 m)) ≫
        pairEndInv A x y c m :=
  (actCounit A (MC.tensorObj x y) c m).symm ≪⊗≫
    whiskerRightIso (whiskerLeftIso (actInvApp A (MC.tensorObj x y) c m)
      (actCancelMap A x y c m).symm)
      (A.assocApp (MC.tensorObj x y) c m) ≪⊗≫ Iso.refl _

/-- Its counit. -/
def pairEndCounit (x y c : C) (m : M) :
    pairEndInv A x y c m ≫
        actInvApp A (MC.tensorObj x y) c m ≫ A.actHom (MC.assocApp x y c) (𝟙 m) ≅
      𝟙 (A.actObj (MC.tensorObj x (MC.tensorObj y c)) m) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (A.actHom (MC.assocInvApp x y c) (𝟙 m))
      (whiskerRightIso (actCancel A (MC.tensorObj x y) c m)
        (A.actHom (MC.assocApp x y c) (𝟙 m))) ≪⊗≫
    actCancelMapInv A x y c m

variable {β : Braiding MC.toTensorAssociator} (H : Hexagonators β)

/-- **The comparison of alpha induction at `x` and `y` with alpha induction at `x ⊗ y`.** -/
def pairComparison (c x y : C) (m : M) :
    (moduleActApp A β x c (A.actObj y m) ≫ A.actHom (𝟙 x) (moduleActApp A β y c m)) ≫
        actInvApp A x y (A.actObj c m) ≅
      A.actHom (𝟙 c) (actInvApp A x y m) ≫ moduleActApp A β (MC.tensorObj x y) c m :=
  (whiskerRightIsoEquiv (pairEndUnit A x y c m) (pairEndCounit A x y c m) _ _).symm
    (pairPost A H c x y m)

/-- The comparison followed by an inverse associativity and an associator is `pairPost`. -/
theorem pairComparison_whiskerRight (c x y : C) (m : M) :
    whiskerRightIso (pairComparison A H c x y m)
        (actInvApp A (MC.tensorObj x y) c m ≫ A.actHom (MC.assocApp x y c) (𝟙 m)) =
      pairPost A H c x y m :=
  (whiskerRightIsoEquiv (pairEndUnit A x y c m) (pairEndCounit A x y c m) _ _).apply_symm_apply
    (pairPost A H c x y m)

end FarTopology.Fusion

end
