/-
The triangles between inverse associativities are natural.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaUnit.Cells
import Canon.Lemmas.TopologicalTheories.Fusion.TensorLift.LiftCell
import Canon.Lemmas.HigherFusion.FusionTwo.RegularEnd.FreeFunctor.Cells

/-!
# Naturality of the two cancellations

The cancellations by the triangles `lambda` and `mu` between inverse associativities are natural
in the acting object and in the point.

* `FarTopology.Fusion.unitLeftCell_naturality`, `FarTopology.Fusion.unitRightCell_naturality`:
  the laws.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open HigherFusion HigherFusion.Reduction

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (A : ModuleTwoCategory MC M)

/-- The naturality of the section of the unit. -/
abbrev unitSectionNat {y y' : M} (x : y ⟶ y') :
    x ≫ unitSection A y' ≅ unitSection A y ≫ A.actHom (𝟙 MC.tensorUnit.unit) x :=
  A.unit.inv.naturality x

/-- The counit of the unit is natural. -/
theorem unitCounit_squareComm {y y' : M} (x : y ⟶ y') :
    SquareComm (pasteNat (unitSectionNat A x) (A.unitNat x)) (idNat x)
      (unitCounit A y).hom (unitCounit A y').hom := by
  have h := squareComm_modAppIso A.unit.counit x
  rw [naturality_comp_eq_pasteNat, naturality_id_eq_idNat'] at h
  exact h

/-- The counit of the unit under an object is natural. -/
theorem actUnitCounit_squareComm {c c' : C} {y y' : M} (f : c ⟶ c') (x : y ⟶ y') :
    SquareComm
      (pasteNat (A.actNat (idNat f) (unitSectionNat A x)) (A.actNat (idNat f) (A.unitNat x)))
      (idNat (A.actHom f x)) (actUnitCounit A c y).hom (actUnitCounit A c' y').hom := by
  have h := ModuleTwoCategory.actNat_unit_squareComm A f (unitCounit A y).symm
    (unitCounit A y').symm (SquareComm.inv _ _ (unitCounit_squareComm A x))
  have he : ∀ (d : C) (z : M),
      ((A.actBy d).mapUnitIso (unitCounit A z).symm).symm = actUnitCounit A d z := by
    intro d z
    ext
    simp only [Pseudofunctor.mapUnitIso, actUnitCounit, Pseudofunctor.mapCounitIso,
      Iso.symm_hom, Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Category.assoc]
    rfl
  rw [← he c y, ← he c' y']
  exact SquareComm.inv _ _ h

/-- **The left cancellation is natural.** -/
theorem unitLeftCell_naturality {c c' : C} {y y' : M} (f : c ⟶ c') (x : y ⟶ y') :
    SquareComm
      (pasteNat (unitSectionNat A (A.actHom f x))
        (pasteNat (actInvNat A (𝟙 MC.tensorUnit.unit) f x)
          (A.actNat (MC.tensorUnit.lNat f) (idNat x))))
      (idNat (A.actHom f x)) (unitLeftCell A c y).hom (unitLeftCell A c' y').hom := by
  have hl : SquareComm (A.actNat (MC.tensorUnit.lNat f) (idNat x))
      (pasteNat (A.assocNat (𝟙 MC.tensorUnit.unit) f x) (A.unitNat (A.actHom f x)))
      (A.lambda c y).hom (A.lambda c' y').hom :=
    A.lambda_naturality f x
  refine SquareComm.comp (SquareComm.whiskerLeft _ ?_) (unitCounit_squareComm A (A.actHom f x))
  exact (SquareComm.whiskerLeft _ hl).comp <| (SquareComm.associator_inv _ _ _).comp <|
    ((assocCounit_squareComm (A := A) (𝟙 MC.tensorUnit.unit) f x).whiskerRight _).comp
      (SquareComm.leftUnitor_hom _)

/-- **The middle cancellation is natural.** -/
theorem unitRightCell_naturality {c c' : C} {y y' : M} (f : c ⟶ c') (x : y ⟶ y') :
    SquareComm
      (pasteNat (A.actNat (idNat f) (unitSectionNat A x))
        (pasteNat (actInvNat A f (𝟙 MC.tensorUnit.unit) x)
          (A.actNat (MC.tensorUnit.rNat f) (idNat x))))
      (idNat (A.actHom f x)) (unitRightCell A c y).hom (unitRightCell A c' y').hom := by
  have hl : SquareComm (A.actNat (MC.tensorUnit.rNat f) (idNat x))
      (pasteNat (A.assocNat f (𝟙 MC.tensorUnit.unit) x) (A.actNat (idNat f) (A.unitNat x)))
      (A.mu c y).hom (A.mu c' y').hom :=
    A.mu_naturality f x
  refine SquareComm.comp (SquareComm.whiskerLeft _ ?_) (actUnitCounit_squareComm A f x)
  exact (SquareComm.whiskerLeft _ hl).comp <| (SquareComm.associator_inv _ _ _).comp <|
    ((assocCounit_squareComm (A := A) f (𝟙 MC.tensorUnit.unit) x).whiskerRight _).comp
      (SquareComm.leftUnitor_hom _)

end FarTopology.Fusion

end
