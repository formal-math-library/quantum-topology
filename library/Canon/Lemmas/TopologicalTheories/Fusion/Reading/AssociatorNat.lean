/-
The naturality squares of associators of the opposite tensor product, read.
-/
import Canon.Lemmas.Bicategory.OmegaStarNaturality
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.OppEnd

/-!
# Naturality of the associators, read at an object

At an object the associators of the opposite tensor product and their inverses are identities,
and both naturality squares read as one rebracketing.

* `FarTopology.Fusion.OppEnd.assocRebracket`: the rebracketing.
* `FarTopology.Fusion.OppEnd.cellApp_assocNat_eq`,
  `FarTopology.Fusion.OppEnd.cellApp_assocInvNat_eq`: the two squares.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion.OppEnd

open ModuleTwoFunctor
open HigherFusion.LinearModuleEnd (cellApp cellIso)

section Plain

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q] {p q : Q}

/-- The square of inverse identities from that of identities and their cancellations. -/
theorem core_inverseSquare {u v : p ⟶ q} (φ : u ≅ v) (S : u ≫ 𝟙 q ≅ 𝟙 p ≫ v)
    (hS : S.hom = (ρ_ u).hom ≫ φ.hom ≫ (λ_ v).inv) {j : p ⟶ p} {j' : q ⟶ q}
    (K : v ≫ j' ≅ j ≫ u) (ε : 𝟙 p ≅ 𝟙 p ≫ j) (ε' : 𝟙 q ≅ 𝟙 q ≫ j')
    (h : SquareComm (idNat u) (pasteNat S K) ε.hom ε'.hom) :
    K.hom = v ◁ ((λ_ j').symm ≪≫ whiskerRightIso (Iso.refl (𝟙 q)).symm j' ≪≫ ε'.symm).hom ≫
      (ρ_ v).hom ≫ φ.inv ≫ (λ_ u).inv ≫
      ((λ_ j).symm ≪≫ whiskerRightIso (Iso.refl (𝟙 p)).symm j ≪≫ ε.symm).inv ▷ u := by
  unfold SquareComm at h
  simp only [pasteNat, idNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, hS] at h
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, Iso.refl_inv, Iso.refl_hom, id_whiskerRight, Category.id_comp,
    Category.comp_id]
  calc
    _ = 𝟙 _ ⊗≫ v ◁ ((λ_ j').inv ≫ (ε'.inv ≫ ε'.hom) ≫ (λ_ j').hom) ⊗≫
          (φ.inv ≫ φ.hom) ▷ j' ⊗≫ K.hom := by
      rw [Iso.inv_hom_id, Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ v ◁ ((λ_ j').inv ≫ ε'.inv) ⊗≫ (v ◁ ε'.hom ≫ φ.inv ▷ (𝟙 q ≫ j')) ⊗≫
          φ.hom ▷ j' ⊗≫ K.hom := by bicategory
    _ = 𝟙 _ ⊗≫ v ◁ ((λ_ j').inv ≫ ε'.inv) ⊗≫ φ.inv ⊗≫ (u ◁ ε'.hom ≫ (α_ _ _ _).inv ≫
          ((ρ_ u).hom ≫ φ.hom ≫ (λ_ v).inv) ▷ j' ≫ (α_ _ _ _).hom ≫ 𝟙 p ◁ K.hom ≫
          (α_ _ _ _).inv) ⊗≫ 𝟙 _ := by rw [whisker_exchange]; bicategory
    _ = _ := by rw [h]; bicategory

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)
  {X Y Z X' Y' Z' : LinearModuleEnd k A}

/-- The rebracketing of a triple tensor of 1-morphisms at an object. -/
def assocRebracket (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') (m : M) :
    ((tensorAssociator k A).tensorHom ((tensorAssociator k A).tensorHom f g) h).hom.trans.app m ≅
      ((tensorAssociator k A).tensorHom f ((tensorAssociator k A).tensorHom g h)).hom.trans.app
        m :=
  (α_ (X.1.map (Y.1.map (h.hom.trans.app m))) (X.1.map (g.hom.trans.app (Z'.1.obj m)))
      (f.hom.trans.app (Y'.1.obj (Z'.1.obj m)))).symm ≪≫
    whiskerRightIso (X.1.mapComp (Y.1.map (h.hom.trans.app m))
      (g.hom.trans.app (Z'.1.obj m))).symm _

/-- The naturality of the associators at an object. -/
theorem cellApp_assocNat_eq (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') (m : M) :
    cellApp k A ((tensorAssociator k A).assocNat f g h).hom m =
      (ρ_ _).hom ≫ (assocRebracket k A f g h m).hom ≫ (λ_ _).inv :=
  (cellApp_assocNat_hom k A f g h m).trans (oppSquare_unitors (Q := M) _ _)

/-- The naturality of the inverse associators at an object. -/
theorem cellApp_assocInvNat_eq (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') (m : M) :
    cellApp k A ((tensorAssociator k A).assocInvNat f g h).hom m =
      ((tensorAssociator k A).tensorHom f
          ((tensorAssociator k A).tensorHom g h)).hom.trans.app m ◁
          (readAssocInv k A X' Y' Z' m).hom ≫
        (ρ_ _).hom ≫ (assocRebracket k A f g h m).inv ≫ (λ_ _).inv ≫
          (readAssocInv k A X Y Z m).inv ▷ _ := by
  exact core_inverseSquare (assocRebracket k A f g h m)
    (cellIso k A ((tensorAssociator k A).assocNat f g h) m) (cellApp_assocNat_eq k A f g h m)
    (cellIso k A ((tensorAssociator k A).assocInvNat f g h) m)
    (cellIso k A ((tensorAssociator k A).assocUnitIso X Y Z) m)
    (cellIso k A ((tensorAssociator k A).assocUnitIso X' Y' Z') m)
    (congrArg (fun θ => cellApp k A θ m)
      ((tensorAssociator k A).assocUnitIso_squareComm f g h))

end FarTopology.Fusion.OppEnd

end
