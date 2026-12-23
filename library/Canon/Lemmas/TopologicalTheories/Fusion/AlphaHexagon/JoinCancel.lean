/-
Joining followed by cancelling the associator.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.PairComparison

/-!
# The mate of the joining cell

The cell of the monoidality of alpha induction is `joinCell`; its mate along the associator of the
acting objects is the conjugate pentagonator.

* `FarTopology.Fusion.joinCell_cancel`: the identity.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (A : ModuleTwoCategory MC M)

/-- The inverse of `joinCell` followed by cancelling the associator is `actConj`. -/
theorem joinCell_cancel (a b d : C) (y : M) :
    let P := A.actHom (𝟙 a) (actInvApp A b d y) ≫ actInvApp A a (MC.tensorObj b d) y
    let R := A.actHom (MC.assocInvApp a b d) (𝟙 y)
    let J₁ := actInvApp A a b (A.actObj d y)
    let J₂ := actInvApp A (MC.tensorObj a b) d y
    𝟙 (P ≫ R) ⊗≫ (joinCell A a b d y).inv ▷ R ⊗≫
      (J₁ ≫ J₂) ◁ (actCancelMap A a b d y).hom ⊗≫
        𝟙 (J₁ ≫ J₂) = 𝟙 (P ≫ R) ⊗≫ (actConj A a b d y).hom ⊗≫ 𝟙 (J₁ ≫ J₂) := by
  intro P R J₁ J₂
  let L := A.actHom (MC.assocApp a b d) (𝟙 y)
  let adj : Bicategory.Adjunction L R :=
    (A.freePseudofunctor y).mapAdjunction (MC.assocAdjunction a b d)
  let i : L ≫ R ≅ 𝟙 _ := actCancelMap A a b d y
  let j : R ≫ L ≅ 𝟙 _ := actCancelMapInv A a b d y
  have hi : i.inv = adj.unit := rfl
  have hj : j.hom = adj.counit := by
    simp only [j, adj, actCancelMapInv, Pseudofunctor.mapUnitIso, Pseudofunctor.mapAdjunction,
      Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Category.assoc]
    rfl
  have ht : R ◁ i.inv ⊗≫ j.hom ▷ R = (ρ_ R).hom ≫ (λ_ R).inv := by
    rw [hi, hj]
    exact adj.right_triangle
  have ht' : j.inv ▷ R ⊗≫ R ◁ i.hom = (λ_ R).hom ≫ (ρ_ R).inv := by
    have h' := congrArg Iso.inv (Iso.ext (α := whiskerLeftIso R i.symm ≪⊗≫ whiskerRightIso j R)
      (β := ρ_ R ≪≫ (λ_ R).symm) (by simpa [bicategoricalIsoComp, bicategoricalComp] using ht))
    simpa [bicategoricalIsoComp, bicategoricalComp] using h'
  have hjoin : (joinCell A a b d y).inv = 𝟙 P ⊗≫ P ◁ j.inv ⊗≫
      (actConj A a b d y).hom ▷ L ⊗≫ 𝟙 (J₁ ≫ J₂ ≫ L) := by
    change ((((ρ_ _).inv ≫ P ◁ j.inv) ≫ (α_ _ _ _).inv) ≫ (actConj A a b d y).hom ▷ L) ≫
      (α_ _ _ _).hom = _
    bicategory
  rw [hjoin]
  calc
    _ = 𝟙 (P ≫ R) ⊗≫ P ◁ j.inv ▷ R ⊗≫
          ((actConj A a b d y).hom ▷ (L ≫ R) ≫ (J₁ ≫ J₂) ◁ i.hom) ⊗≫ 𝟙 (J₁ ≫ J₂) := by
      dsimp only [P, L, R, J₁, J₂, i, j]
      bicategory
    _ = 𝟙 (P ≫ R) ⊗≫ P ◁ (j.inv ▷ R ⊗≫ R ◁ i.hom) ⊗≫
          (actConj A a b d y).hom ▷ 𝟙 _ ⊗≫ 𝟙 (J₁ ≫ J₂) := by
      rw [← whisker_exchange]
      dsimp only [P, L, R, J₁, J₂, i, j]
      bicategory
    _ = _ := by
      rw [ht']
      bicategory

end FarTopology.Fusion

end
