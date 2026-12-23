/-
The outer 2-unitors along a monoidal homomorphism.
-/
import Canon.Lemmas.FurtherNotions.FusionTwo.UnitUnique
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.LawsTransfer

/-!
# The outer 2-unitors over one another

A monoidal equivalence preserves the middle 2-unitor by one of its axioms.  It preserves the two
outer ones as well (`overCell_lambda`, `overCell_rho`), because the unit prisms determine them.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion FurtherProofs.EmergentFermions
open CategoryTheory.Bicategory.MonoidalHomomorphismData
open FurtherNotions.UnitUnique (isEquivalence_assocApp isEquivalence_lApp isEquivalence_rApp)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace Supplements

section Cancel

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  {F : A ⥤ᵖ D} {z w : D} {X Y : A} {e : z ⟶ F.obj X} {e' : w ⟶ F.obj Y}
  {u₁ u₂ u₃ u₄ : z ⟶ w} {p₁ p₂ p₃ p₄ : X ⟶ Y} {n₁ : u₁ ≫ e' ≅ e ≫ F.map p₁}
  {n₂ : u₂ ≫ e' ≅ e ≫ F.map p₂} {n₃ : u₃ ≫ e' ≅ e ≫ F.map p₃} {n₄ : u₄ ≫ e' ≅ e ≫ F.map p₄}

/-- Cells equal to cells over one another lie over one another. -/
theorem overCell_congr {t t' : u₁ ⟶ u₂} {s s' : p₁ ⟶ p₂} (ht : t = t') (hs : s = s')
    (h : F.OverCell n₁ n₂ t s) : F.OverCell n₁ n₂ t' s' :=
  ht ▸ hs ▸ h

/-- An invertible cell over an invertible cell cancels on the right. -/
theorem overCell_cancel_right {t : u₁ ⟶ u₂} {s : p₁ ⟶ p₂} (t' : u₂ ≅ u₃) (s' : p₂ ≅ p₃)
    (h : F.OverCell n₁ n₃ (t ≫ t'.hom) (s ≫ s'.hom)) (h' : F.OverCell n₂ n₃ t'.hom s'.hom) :
    F.OverCell n₁ n₂ t s := by
  simpa using h.comp h'.inv

/-- An invertible cell over an invertible cell cancels on the left. -/
theorem overCell_cancel_left {t : u₂ ⟶ u₃} {s : p₂ ⟶ p₃} (t' : u₁ ≅ u₂) (s' : p₁ ≅ p₂)
    (h : F.OverCell n₁ n₃ (t'.hom ≫ t) (s'.hom ≫ s)) (h' : F.OverCell n₁ n₂ t'.hom s'.hom) :
    F.OverCell n₂ n₃ t s := by
  simpa using h'.inv.comp h

/-- An invertible cell over an invertible cell cancels on the right, up to coherence. -/
theorem overCell_cancel_right' [cD : BicategoricalCoherence u₂ u₃]
    [cA : BicategoricalCoherence p₂ p₃] {t : u₁ ⟶ u₂} {s : p₁ ⟶ p₂} (t' : u₃ ≅ u₄) (s' : p₃ ≅ p₄)
    (h : F.OverCell n₁ n₄ (t ⊗≫ t'.hom) (s ⊗≫ s'.hom))
    [hc : Pseudofunctor.CoherenceOver cD cA n₂ n₃] (h' : F.OverCell n₃ n₄ t'.hom s'.hom) :
    F.OverCell n₁ n₂ t s :=
  overCell_cancel_right (cD.iso ≪≫ t') (cA.iso ≪≫ s') h (hc.over.comp h')

/-- An invertible cell over an invertible cell cancels on the left, up to coherence. -/
theorem overCell_cancel_left' [cD : BicategoricalCoherence u₂ u₃]
    [cA : BicategoricalCoherence p₂ p₃] {t : u₃ ⟶ u₄} {s : p₃ ⟶ p₄} (t' : u₁ ≅ u₂) (s' : p₁ ≅ p₂)
    (h : F.OverCell n₁ n₄ (t'.hom ⊗≫ t) (s'.hom ⊗≫ s))
    [hc : Pseudofunctor.CoherenceOver cD cA n₂ n₃] (h' : F.OverCell n₁ n₂ t'.hom s'.hom) :
    F.OverCell n₃ n₄ t s :=
  overCell_cancel_left cD.iso cA.iso (overCell_cancel_left t' s' h h') hc.over

end Cancel

section Plain

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] (S : TensorAssociator M)

/-- A 2-cell tensored with an identity, freed of the tensorator. -/
theorem core_tensorLeft (a : M) {b c d : M} {f : b ⟶ c} {g : c ⟶ d} {h : b ⟶ d} (i : h ≅ f ≫ g) :
    (tensorator S.tensor (𝟙 a) (𝟙 a) f g ≪≫ S.tensorHomIso (λ_ (𝟙 a)) i.symm).inv ≫
        (tensorator S.tensor (𝟙 a) (𝟙 a) f g).hom ≫ S.tensor.map₂ ((λ_ (𝟙 a)).hom ×ₘ 𝟙 (f ≫ g)) =
      S.tensor.map₂ (𝟙 (𝟙 a) ×ₘ i.hom) := by
  rw [Iso.trans_inv, Category.assoc, Iso.inv_hom_id_assoc]
  refine (S.tensor.map₂_comp _ _).symm.trans (congrArg S.tensor.map₂ ?_)
  exact Prod.ext (Iso.inv_hom_id _) (Category.comp_id _)

/-- A 2-cell tensored with an identity, freed of the tensorator. -/
theorem core_tensorRight (a : M) {b c d : M} {f : b ⟶ c} {g : c ⟶ d} {h : b ⟶ d} (i : f ≫ g ≅ h) :
    ((tensorator S.tensor f g (𝟙 a) (𝟙 a)).hom ≫
        S.tensor.map₂ (𝟙 (f ≫ g) ×ₘ (λ_ (𝟙 a)).hom)) ≫ S.tensor.map₂ (i.hom ×ₘ 𝟙 (𝟙 a)) =
      (tensorator S.tensor f g (𝟙 a) (𝟙 a) ≪≫ S.tensorHomIso i (λ_ (𝟙 a))).hom := by
  rw [Iso.trans_hom, Category.assoc]
  refine congrArg (_ ≫ ·) ((S.tensor.map₂_comp _ _).symm.trans (congrArg S.tensor.map₂ ?_))
  exact Prod.ext (Category.id_comp _) (Category.comp_id _)

end Plain

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {B' : Type u₂} [Bicategory.{w₂, v₂} B']
  {MB : MonoidalBicategory B} {MB' : MonoidalBicategory B'}
  {H : MonoidalHomomorphismData MB.tensorUnit MB'.tensorUnit}

section Unit

variable {P P' : B'} {A A' : B} {e : P ⟶ H.obj A} {e' : P' ⟶ H.obj A'} {u u' : P ⟶ P'}
  {p p' : A ⟶ A'} {n : u ≫ e' ≅ e ≫ H.map p} {n' : u' ≫ e' ≅ e ≫ H.map p'} {t : u ⟶ u'}
  {s : p ⟶ p'}

/-- Tensoring with the unit on the left reflects cells over cells. -/
theorem overCell_of_leftUnit (h : H.toPseudofunctor.OverCell
    (H.tensorSquare (H.toPseudofunctor.idOver H.ι.hom) n)
    (H.tensorSquare (H.toPseudofunctor.idOver H.ι.hom) n')
    (MB'.tensor.map₂ (𝟙 (𝟙 MB'.tensorUnit.unit) ×ₘ t))
    (MB.tensor.map₂ (𝟙 (𝟙 MB.tensorUnit.unit) ×ₘ s))) : H.toPseudofunctor.OverCell n n' t s := by
  refine Pseudofunctor.OverCell.of_whiskerLeft (nx := γSquareAt e)
    (isEquivalence_lApp MB'.tensorUnit P) ?_
  have h' := (overCell_lNat n).inv.comp ((h.whiskerRight (γSquareAt e')).comp (overCell_lNat n'))
  have e₁ : MB'.tensorUnit.lApp P ◁ t = (MB'.tensorUnit.lNat u).inv ≫
      MB'.tensor.map₂ (𝟙 (𝟙 MB'.tensorUnit.unit) ×ₘ t) ▷ MB'.tensorUnit.lApp P' ≫
        (MB'.tensorUnit.lNat u').hom :=
    (Iso.eq_inv_comp _).2 (MB'.tensorUnit.leftUnitor.hom.naturality_naturality t).symm
  have e₂ : MB.tensorUnit.lApp A ◁ s = (MB.tensorUnit.lNat p).inv ≫
      MB.tensor.map₂ (𝟙 (𝟙 MB.tensorUnit.unit) ×ₘ s) ▷ MB.tensorUnit.lApp A' ≫
        (MB.tensorUnit.lNat p').hom :=
    (Iso.eq_inv_comp _).2 (MB.tensorUnit.leftUnitor.hom.naturality_naturality s).symm
  exact overCell_congr e₁.symm e₂.symm h'

/-- Tensoring with the unit on the right reflects cells over cells. -/
theorem overCell_of_rightUnit (h : H.toPseudofunctor.OverCell
    (H.tensorSquare n (H.toPseudofunctor.idOver H.ι.hom))
    (H.tensorSquare n' (H.toPseudofunctor.idOver H.ι.hom))
    (MB'.tensor.map₂ (t ×ₘ 𝟙 (𝟙 MB'.tensorUnit.unit)))
    (MB.tensor.map₂ (s ×ₘ 𝟙 (𝟙 MB.tensorUnit.unit)))) : H.toPseudofunctor.OverCell n n' t s := by
  refine Pseudofunctor.OverCell.of_whiskerLeft (nx := δEndSquareAt e)
    (isEquivalence_rApp MB'.tensorUnit P) ?_
  have h' := (overCell_rNat n).inv.comp
    ((h.whiskerRight (δEndSquareAt e')).comp (overCell_rNat n'))
  have e₁ : MB'.tensorUnit.rApp P ◁ t = (MB'.tensorUnit.rNat u).inv ≫
      MB'.tensor.map₂ (t ×ₘ 𝟙 (𝟙 MB'.tensorUnit.unit)) ▷ MB'.tensorUnit.rApp P' ≫
        (MB'.tensorUnit.rNat u').hom :=
    (Iso.eq_inv_comp _).2 (MB'.tensorUnit.rightUnitor.hom.naturality_naturality t).symm
  have e₂ : MB.tensorUnit.rApp A ◁ s = (MB.tensorUnit.rNat p).inv ≫
      MB.tensor.map₂ (s ×ₘ 𝟙 (𝟙 MB.tensorUnit.unit)) ▷ MB.tensorUnit.rApp A' ≫
        (MB.tensorUnit.rNat p').hom :=
    (Iso.eq_inv_comp _).2 (MB.tensorUnit.rightUnitor.hom.naturality_naturality s).symm
  exact overCell_congr e₁.symm e₂.symm h'

end Unit

variable [∀ a b : B, (H.toPseudofunctor.mapFunctor a b).IsEquivalence] (hH : H.HTA1 MB MB')
  (hH' : H.HTA2 MB MB') {P Q R : B'} {A C D : B} {e₀ : R ⟶ H.obj A} {e₁ : P ⟶ H.obj C}
  {e₂ : Q ⟶ H.obj D} (h₀ : Bicategory.IsEquivalence e₀) (h₁ : Bicategory.IsEquivalence e₁)
  (h₂ : Bicategory.IsEquivalence e₂)

include hH hH' h₀ h₁ h₂ in
/-- The left 2-unitors tensored with an object lie over one another. -/
theorem overCell_core_lambda :
    H.toPseudofunctor.OverCell
      (H.tensorSquare (H.toPseudofunctor.idOver e₀)
        (H.tensorSquare (γSquareAt e₁) (H.toPseudofunctor.idOver e₂)))
      (H.toPseudofunctor.compOver
        (H.tensorSquare (H.toPseudofunctor.idOver e₀) (H.ωSquareAt H.ι.hom e₁ e₂))
        (H.tensorSquare (H.toPseudofunctor.idOver e₀) (γSquareAt (H.tensorEnd e₁ e₂))))
      (tensorator MB'.tensor (𝟙 R) (𝟙 R) (MB'.assocApp MB'.tensorUnit.unit P Q)
          (MB'.tensorUnit.lApp (MB'.tensorObj P Q)) ≪≫
        MB'.tensorHomIso (λ_ (𝟙 R)) (MB'.twoUnitors.leftApp P Q)).inv
      (tensorator MB.tensor (𝟙 A) (𝟙 A) (MB.assocApp MB.tensorUnit.unit C D)
          (MB.tensorUnit.lApp (MB.tensorObj C D)) ≪≫
        MB.tensorHomIso (λ_ (𝟙 A)) (MB.twoUnitors.leftApp C D)).inv := by
  have hx : Bicategory.IsEquivalence
      (MB'.tensorHom (MB'.assocApp R MB'.tensorUnit.unit P) (𝟙 Q) ≫
        MB'.assocApp R (MB'.tensorObj MB'.tensorUnit.unit P) Q) :=
    (SymBicatGeneral.isEquivalence_tensorHom MB'.toTensorAssociator (isEquivalence_assocApp _ _ _)
      (isEquivalence_id Q)).comp (isEquivalence_assocApp _ _ _)
  refine Pseudofunctor.OverCell.of_whiskerLeft
    (nx := H.toPseudofunctor.compOver
      (H.tensorSquare (H.ωSquareAt e₀ H.ι.hom e₁) (H.toPseudofunctor.idOver e₂))
      (H.ωSquareAt e₀ (H.tensorEnd H.ι.hom e₁) e₂)) hx ?_
  refine overCell_cancel_right'
    (whiskerRightIso (MB'.pentagonator.app R MB'.tensorUnit.unit P Q)
        (MB'.tensorHom (𝟙 R) (MB'.tensorUnit.lApp (MB'.tensorObj P Q))) ≪⊗≫
      whiskerLeftIso (MB'.assocApp (MB'.tensorObj R MB'.tensorUnit.unit) P Q)
        (MB'.twoUnitors.middleApp R (MB'.tensorObj P Q)))
    (whiskerRightIso (MB.pentagonator.app A MB.tensorUnit.unit C D)
        (MB.tensorHom (𝟙 A) (MB.tensorUnit.lApp (MB.tensorObj C D))) ≪⊗≫
      whiskerLeftIso (MB.assocApp (MB.tensorObj A MB.tensorUnit.unit) C D)
        (MB.twoUnitors.middleApp A (MB.tensorObj C D)))
    ?_ (Pseudofunctor.OverCell.bicategoricalIsoComp
      ((overCell_pentagonator hH e₀ H.ι.hom e₁ e₂).whiskerRight _)
      ((overCell_mu hH' h₀ (isEquivalence_tensorEnd h₁ h₂)).inv.whiskerLeft _))
  refine overCell_congr (MB'.unitPrism₂ R P Q).symm (MB.unitPrism₂ A C D).symm ?_
  exact Pseudofunctor.OverCell.bicategoricalComp (Pseudofunctor.OverCell.refl _) <|
    Pseudofunctor.OverCell.bicategoricalComp
      ((overCell_assocNat (H.toPseudofunctor.idOver e₀) (γSquareAt e₁)
        (H.toPseudofunctor.idOver e₂)).inv.whiskerLeft _) <|
    Pseudofunctor.OverCell.bicategoricalComp
      (((overCell_tensorator _ _ _ _).comp (overCell_tensor (overCell_mu hH' h₀ h₁).inv
        (Pseudofunctor.OverCell.leftUnitor_hom _))).whiskerRight _) <|
    Pseudofunctor.OverCell.bicategoricalComp
      (overCell_assocNat (δEndSquareAt e₀) (H.toPseudofunctor.idOver e₁)
        (H.toPseudofunctor.idOver e₂)) <|
    Pseudofunctor.OverCell.bicategoricalComp
      ((overCell_tensor (Pseudofunctor.OverCell.refl _) overCell_tensorIdIso).whiskerLeft _)
      (Pseudofunctor.OverCell.refl _)

include hH hH' h₁ h₂ in
/-- **The left 2-unitors lie over one another.** -/
theorem overCell_lambda :
    H.toPseudofunctor.OverCell (H.tensorSquare (γSquareAt e₁) (H.toPseudofunctor.idOver e₂))
      (H.toPseudofunctor.compOver (H.ωSquareAt H.ι.hom e₁ e₂) (γSquareAt (H.tensorEnd e₁ e₂)))
      (MB'.twoUnitors.lambda P Q).hom (MB.twoUnitors.lambda C D).hom := by
  refine overCell_of_leftUnit ?_
  have h := (overCell_core_lambda hH hH' (isEquivalence_ι H) h₁ h₂).comp
    ((overCell_tensorator _ _ _ _).comp (overCell_tensor (Pseudofunctor.OverCell.leftUnitor_hom _)
      (Pseudofunctor.OverCell.refl _)))
  exact overCell_congr (core_tensorLeft MB'.toTensorAssociator _ (MB'.twoUnitors.lambda P Q))
    (core_tensorLeft MB.toTensorAssociator _ (MB.twoUnitors.lambda C D)) h

include hH hH' h₀ h₁ h₂ in
/-- The right 2-unitors tensored with an object lie over one another. -/
theorem overCell_core_rho :
    H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver
        (H.tensorSquare (H.ωSquareAt e₁ e₂ H.ι.hom) (H.toPseudofunctor.idOver e₀))
        (H.tensorSquare (H.tensorSquare (H.toPseudofunctor.idOver e₁) (δEndSquareAt e₂))
          (H.toPseudofunctor.idOver e₀)))
      (H.tensorSquare (δEndSquareAt (H.tensorEnd e₁ e₂)) (H.toPseudofunctor.idOver e₀))
      (tensorator MB'.tensor (MB'.assocApp P Q MB'.tensorUnit.unit)
          (MB'.tensorHom (𝟙 P) (MB'.tensorUnit.rApp Q)) (𝟙 R) (𝟙 R) ≪≫
        MB'.tensorHomIso (MB'.twoUnitors.rightApp P Q) (λ_ (𝟙 R))).hom
      (tensorator MB.tensor (MB.assocApp C D MB.tensorUnit.unit)
          (MB.tensorHom (𝟙 C) (MB.tensorUnit.rApp D)) (𝟙 A) (𝟙 A) ≪≫
        MB.tensorHomIso (MB.twoUnitors.rightApp C D) (λ_ (𝟙 A))).hom := by
  refine Pseudofunctor.OverCell.of_whiskerRight (nx' := H.ωSquareAt e₁ e₂ e₀)
    (isEquivalence_assocApp _ _ _) ?_
  refine overCell_cancel_right'
    (whiskerRightIso (MB'.twoUnitors.middleApp (MB'.tensorObj P Q) R).symm (MB'.assocApp P Q R) ≪⊗≫
      whiskerLeftIso (MB'.assocApp (MB'.tensorObj P Q) MB'.tensorUnit.unit R)
        (whiskerRightIso (MB'.tensorHomIso (MB'.tensorIdIso P Q).symm
          (Iso.refl (MB'.tensorUnit.lApp R))) (MB'.assocApp P Q R) ≪≫
            MB'.assocNat (𝟙 P) (𝟙 Q) (MB'.tensorUnit.lApp R)) ≪⊗≫
      Iso.refl ((MB'.assocApp (MB'.tensorObj P Q) MB'.tensorUnit.unit R ≫
        MB'.assocApp P Q (MB'.tensorObj MB'.tensorUnit.unit R)) ≫
          MB'.tensorHom (𝟙 P) (MB'.tensorHom (𝟙 Q) (MB'.tensorUnit.lApp R))))
    (whiskerRightIso (MB.twoUnitors.middleApp (MB.tensorObj C D) A).symm (MB.assocApp C D A) ≪⊗≫
      whiskerLeftIso (MB.assocApp (MB.tensorObj C D) MB.tensorUnit.unit A)
        (whiskerRightIso (MB.tensorHomIso (MB.tensorIdIso C D).symm
          (Iso.refl (MB.tensorUnit.lApp A))) (MB.assocApp C D A) ≪≫
            MB.assocNat (𝟙 C) (𝟙 D) (MB.tensorUnit.lApp A)) ≪⊗≫
      Iso.refl ((MB.assocApp (MB.tensorObj C D) MB.tensorUnit.unit A ≫
        MB.assocApp C D (MB.tensorObj MB.tensorUnit.unit A)) ≫
          MB.tensorHom (𝟙 C) (MB.tensorHom (𝟙 D) (MB.tensorUnit.lApp A))))
    ?_ (Pseudofunctor.OverCell.bicategoricalIsoComp
      ((overCell_mu hH' (isEquivalence_tensorEnd h₁ h₂) h₀).whiskerRight (H.ωSquareAt e₁ e₂ e₀))
      (Pseudofunctor.OverCell.bicategoricalIsoComp
        ((((overCell_tensor overCell_tensorIdIso_inv (Pseudofunctor.OverCell.refl _)).whiskerRight
          _).comp (overCell_assocNat (H.toPseudofunctor.idOver e₁) (H.toPseudofunctor.idOver e₂)
            (γSquareAt e₀))).whiskerLeft _) (Pseudofunctor.OverCell.refl _)))
  refine overCell_cancel_left'
    (whiskerLeftIso (MB'.tensorHom (MB'.assocApp P Q MB'.tensorUnit.unit) (𝟙 R))
      (MB'.assocNat (𝟙 P) (MB'.tensorUnit.rApp Q) (𝟙 R)).symm)
    (whiskerLeftIso (MB.tensorHom (MB.assocApp C D MB.tensorUnit.unit) (𝟙 A))
      (MB.assocNat (𝟙 C) (MB.tensorUnit.rApp D) (𝟙 A)).symm)
    ?_ ((overCell_assocNat (H.toPseudofunctor.idOver e₁) (δEndSquareAt e₂)
      (H.toPseudofunctor.idOver e₀)).inv.whiskerLeft _)
  refine overCell_cancel_left' (Iso.refl _) (Iso.refl _)
    (overCell_congr (MB'.unitPrism₃ P Q R) (MB.unitPrism₃ C D A) ?_)
    (Pseudofunctor.OverCell.refl (H.toPseudofunctor.compOver (H.toPseudofunctor.compOver
      (H.tensorSquare (H.ωSquareAt e₁ e₂ H.ι.hom) (H.toPseudofunctor.idOver e₀))
      (H.ωSquareAt e₁ (H.tensorEnd e₂ H.ι.hom) e₀)) (H.tensorSquare (H.toPseudofunctor.idOver e₁)
        (H.tensorSquare (δEndSquareAt e₂) (H.toPseudofunctor.idOver e₀)))))
  exact Pseudofunctor.OverCell.bicategoricalComp
    (Pseudofunctor.OverCell.inv ((overCell_tensorator _ _ _ _).comp (overCell_tensor
      (Pseudofunctor.OverCell.leftUnitor_hom _) (overCell_mu hH' h₂ h₀).inv)) |>.whiskerLeft _)
    ((overCell_pentagonator hH e₁ e₂ H.ι.hom e₀).whiskerRight _)

include hH hH' h₁ h₂ in
/-- **The right 2-unitors lie over one another.** -/
theorem overCell_rho :
    H.toPseudofunctor.OverCell (δEndSquareAt (H.tensorEnd e₁ e₂))
      (H.toPseudofunctor.compOver (H.ωSquareAt e₁ e₂ H.ι.hom)
        (H.tensorSquare (H.toPseudofunctor.idOver e₁) (δEndSquareAt e₂)))
      (MB'.twoUnitors.rho P Q).hom (MB.twoUnitors.rho C D).hom := by
  refine Pseudofunctor.OverCell.inv (t := MB'.twoUnitors.rightApp P Q)
    (s := MB.twoUnitors.rightApp C D) (overCell_of_rightUnit ?_)
  exact overCell_cancel_left
    (tensorator MB'.tensor _ _ _ _ ≪≫ MB'.tensorHomIso (Iso.refl _) (λ_ (𝟙 _)))
    (tensorator MB.tensor _ _ _ _ ≪≫ MB.tensorHomIso (Iso.refl _) (λ_ (𝟙 _)))
    (overCell_congr (core_tensorRight MB'.toTensorAssociator _ (MB'.twoUnitors.rightApp P Q)).symm
      (core_tensorRight MB.toTensorAssociator _ (MB.twoUnitors.rightApp C D)).symm
      (overCell_core_rho hH hH' (isEquivalence_ι H) h₁ h₂))
    ((overCell_tensorator _ _ _ _).comp (overCell_tensor (Pseudofunctor.OverCell.refl _)
      (Pseudofunctor.OverCell.leftUnitor_hom _)))

end Supplements

end
