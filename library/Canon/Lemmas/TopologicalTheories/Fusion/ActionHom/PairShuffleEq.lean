/-
The shuffle of two past two in terms of the cells of the regular module.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaInduction.OmegaClosed
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.PairShuffle

/-!
# The shuffle at four objects

* `FarTopology.Fusion.shuffleSides_eq`: the two sides of the shuffle of two objects past two,
  with the images of hexagonators as images under the actions.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open ModuleTwoCategory (regular)

variable {B : Type u} [Bicategory.{w, v} B] {MB : MonoidalBicategory B}
  {β : Braiding MB.toTensorAssociator} (H : Hexagonators β)

/-- **The shuffle of `c`, `m` past `x`, `y`**, as two composites. -/
theorem shuffleSides_eq (hsh : H.ShuffleTwoTwo MB.pentagonator) (c m x y : B) :
    shuffleSideA (H.hexR (MB.tensorObj c m) x y) (MB.pentagonator.leftMate c m x y)
        (MB.pentagonator.rightMate x y c m) (H.hexS c m (MB.tensorObj x y)) =
      shuffleSideB
        (e := MB.tensorHom (MB.assocInvApp c m x) (𝟙 y))
        (bA := MB.tensorHom (β.bApp (MB.tensorObj c m) x) (𝟙 y))
        (Gi := MB.tensorHom (MB.assocInvApp x c m) (𝟙 y))
        (G := MB.tensorHom (MB.tensorHom (𝟙 c) (β.bApp m x)) (𝟙 y))
        (e₂ := MB.tensorHom (MB.assocInvApp c x m) (𝟙 y))
        (bB := MB.tensorHom (MB.tensorHom (β.bApp c x) (𝟙 m)) (𝟙 y))
        (Px := MB.tensorHom (𝟙 x) (MB.assocInvApp c m y))
        (b₀ := MB.tensorHom (𝟙 x) (β.bApp (MB.tensorObj c m) y))
        (Rx := MB.tensorHom (𝟙 x) (MB.assocInvApp y c m))
        (gt := MB.tensorHom (𝟙 x) (MB.tensorHom (𝟙 c) (β.bApp m y)))
        (Qc := MB.tensorHom (𝟙 x) (MB.assocInvApp c y m))
        (g₅ := MB.tensorHom (𝟙 x) (MB.tensorHom (β.bApp c y) (𝟙 m)))
        (F₃ := MB.tensorHom (MB.tensorHom (β.bApp c x) (𝟙 y)) (𝟙 m))
        (F₄ := MB.tensorHom (MB.assocApp x c y) (𝟙 m))
        (F₅ := MB.tensorHom (MB.tensorHom (𝟙 x) (β.bApp c y)) (𝟙 m))
        (a₀ := MB.tensorHom (MB.assocApp c x y) (𝟙 m))
        (bG := MB.tensorHom (β.bApp c (MB.tensorObj x y)) (𝟙 m))
        (aP := MB.tensorHom (MB.assocApp x y c) (𝟙 m))
        (g := MB.tensorHom (𝟙 c) (MB.tensorHom (β.bApp m x) (𝟙 y)))
        (a₆ := MB.tensorHom (𝟙 c) (MB.assocApp x m y))
        (g' := MB.tensorHom (𝟙 c) (MB.tensorHom (𝟙 x) (β.bApp m y)))
        (A₆ := MB.tensorHom (𝟙 c) (MB.assocApp m x y))
        (Bm := MB.tensorHom (𝟙 c) (β.bApp m (MB.tensorObj x y)))
        (J₂ := MB.tensorHom (𝟙 c) (MB.assocApp x y m))
        (mapIso3 ((regular MB).freePseudofunctor y) (H.hexS c m x))
        (MB.whiskerTensorRight (MB.assocCounitIso x c m).symm y).symm
        (MB.whiskerTensorLeft x (MB.assocUnitIso c m y))
        (MB.pentagonator.app x c m y)
        (mapIso3 ((regular MB).actBy x) (H.hexS c m y))
        (whiskerRightIso (MB.tensorHomIso (MB.tensorIdIso x c).symm (Iso.refl _)) _ ≪≫
          MB.assocNat (𝟙 x) (𝟙 c) (β.bApp m y)).inv
        (MB.assocNat (β.bApp c x) (𝟙 m) (𝟙 y) ≪≫ whiskerLeftIso _
          (MB.tensorHomIso (Iso.refl _) (MB.tensorIdIso m y)))
        (MB.tensorInterchange (β.bApp c x) (β.bApp m y)).hom
        (MB.pentagonator.leftMate c x m y)
        (MB.assocInvNat (𝟙 c) (𝟙 x) (β.bApp m y) ≪≫
          whiskerLeftIso _ (MB.tensorHomIso (MB.tensorIdIso c x) (Iso.refl _))).inv
        (MB.assocNat (𝟙 c) (β.bApp m x) (𝟙 y))
        (MB.pentagonator.rightMate x c y m) (MB.assocNat (𝟙 x) (β.bApp c y) (𝟙 m))
        (whiskerRightIso (MB.tensorHomIso (Iso.refl _) (MB.tensorIdIso y m).symm) _ ≪≫
          MB.assocInvNat (β.bApp c x) (𝟙 y) (𝟙 m)).hom
        (MB.pentagonator.conjApp c x y m).inv
        (mapIso3 ((regular MB).freePseudofunctor m) (H.hexR c x y)).inv
        (MB.whiskerTensorRight (MB.assocCounitIso c x y).symm m).inv
        (mapIso3 ((regular MB).actBy c) (H.hexR m x y)).inv
        (MB.whiskerTensorLeft c (MB.assocUnitIso x y m)) := by
  have h := hsh c m x y
  simp only [Hexagonators.shuffleTwoTwoA, Hexagonators.shuffleTwoTwoB, tensorLeftIso3_eq,
    tensorRightIso3_eq, mapIso3_symm, Iso.symm_hom, Iso.trans_hom, Iso.trans_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv] at h
  simp only [shuffleSideA, shuffleSideB, Iso.symm_inv, Iso.trans_hom, Iso.trans_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv]
  refine Eq.trans ?_ ((congrArg (fun z => 𝟙 _ ⊗≫ z ⊗≫ 𝟙 _) h).trans ?_)
  · bicategory
  · bicategory

end FarTopology.Fusion

end
