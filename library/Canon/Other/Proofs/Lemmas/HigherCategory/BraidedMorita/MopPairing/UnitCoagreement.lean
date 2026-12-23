import Canon.Other.Proofs.Lemmas.Category.Action.Cocontinuous
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.MopPairing.Left
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.MopPairing.UnitAgreement

/-!
# The agreement on the unit, seen from the left

Pairs of `D` and `C` act on `C` from the left by multiplication from both sides through the
pairing, so on the unit the image of an object of `D` acts from the right as from the left,
compatibly with tensor products.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

open CategoryTheory Limits MonoidalCategory MonoidalOpposite
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace Canon.CentralAlgebra.MopPairing

universe w v u

attribute [local instance] endofunctorMonoidalCategory

variable {k : Type w} [CommRing k] {A B : BraidedTensorCat.{w, v, u} k}
  {C : CentralAlgebra A B} {D : CentralAlgebra B A} (h : MopPairing C D)

/-- Pairs of `D` and `C` act on `C` from the left by multiplication from both sides. -/
@[instance_reducible]
noncomputable def copairLeftAction : MonoidalLeftAction (D.carrier × C.carrier) C.carrier :=
  leftActionOfCocontinuous h.copairAction

/-- Associativity of multiplication by pairs from both sides, seen from the left. -/
def copairAssoc (p q : D.carrier × C.carrier) (m : C.carrier) :
    ((p.2 ⊗ q.2) ⊗ m) ⊗ h.image (p.1 ⊗ q.1) ≅
      (p.2 ⊗ ((q.2 ⊗ m) ⊗ h.image q.1)) ⊗ h.image p.1 :=
  whiskerLeftIso _
      ((unmopFunctor C.carrier).mapIso (Functor.Monoidal.μIso h.functor p.1 q.1).symm) ≪≫
    (α_ _ (h.image q.1) (h.image p.1)).symm ≪≫
      whiskerRightIso (whiskerRightIso (α_ p.2 q.2 m) (h.image q.1) ≪≫ α_ _ _ _) (h.image p.1)

theorem copairAssoc_hom (p q : D.carrier × C.carrier) (m : C.carrier) :
    (h.copairAssoc p q m).hom = ((p.2 ⊗ q.2) ⊗ m) ◁ (δ h.functor p.1 q.1).unmop ≫
      (α_ _ (h.image q.1) (h.image p.1)).inv ≫
        ((α_ p.2 q.2 m).hom ▷ h.image q.1 ≫ (α_ _ _ _).hom) ▷ h.image p.1 :=
  rfl

theorem copairLeftAction_assoc (p q : D.carrier × C.carrier) (m : C.carrier) :
    letI := h.copairLeftAction
    (αₗ p q m).hom = (h.copairAssoc p q m).hom := by
  let _ := h.copairLeftAction
  simp [copairAction]
  simp only [cocontinuousMopι]
  change (((𝟙 (p.2 ⊗ q.2)) ▷ m) ⊗ₘ (δ h.functor p.1 q.1).unmop) ≫
    ((α_ _ _ _).inv ≫ ((α_ _ _ m).hom ▷ h.image q.1 ≫ (α_ _ _ _).hom) ▷ h.image p.1) ≫ 𝟙 _ = _
  rw [copairAssoc_hom]
  simp [tensorHom_def]

/-- Pairs with trivial first component multiply from the left. -/
def sndTranslate (c m : C.carrier) : (c ⊗ m) ⊗ h.image (𝟙_ D.carrier) ≅ c ⊗ m :=
  whiskerLeftIso (c ⊗ m) ((unmopFunctor C.carrier).mapIso
    (Functor.Monoidal.εIso h.functor).symm) ≪≫ ρ_ _

theorem sndTranslate_hom (c m : C.carrier) :
    (h.sndTranslate c m).hom = (c ⊗ m) ◁ (η h.functor).unmop ≫ (ρ_ (c ⊗ m)).hom :=
  rfl

theorem δ_η_unit_right (d : D.carrier) : (δ h.functor d (𝟙_ D.carrier)).unmop ≫
    (η h.functor).unmop ▷ h.image d ≫ (λ_ (h.image d)).hom = (h.functor.map (ρ_ d).hom).unmop := by
  rw [δ_unit_right]
  simp only [Category.assoc]
  rw [← MonoidalCategory.comp_whiskerRight_assoc, ε_η_unmop]
  simp

theorem δ_η_unit_left (d : D.carrier) : (δ h.functor (𝟙_ D.carrier) d).unmop ≫
    h.image d ◁ (η h.functor).unmop ≫ (ρ_ (h.image d)).hom = (h.functor.map (λ_ d).hom).unmop := by
  rw [δ_unit_left]
  simp only [Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, ε_η_unmop]
  simp

theorem sndTranslate_assoc (c c' m : C.carrier) :
    (h.copairAssoc (𝟙_ D.carrier, c) (𝟙_ D.carrier, c') m).hom ≫
        (c ◁ (h.sndTranslate c' m).hom) ▷ h.image (𝟙_ D.carrier) ≫
          (h.sndTranslate c (c' ⊗ m)).hom =
      ((c ⊗ c') ⊗ m) ◁ (h.functor.map (λ_ (𝟙_ D.carrier)).hom).unmop ≫
        (h.sndTranslate (c ⊗ c') m).hom ≫ (α_ c c' m).hom := by
  rw [unitors_equal, ← δ_η_unit_right]
  simp only [copairAssoc_hom, sndTranslate_hom, image]
  monoidal

theorem coexchange_translate (c m : C.carrier) (x : D.carrier) :
    (h.copairAssoc (x, 𝟙_ C.carrier) (𝟙_ D.carrier, c) m).hom ≫
        (𝟙_ C.carrier ◁ (h.sndTranslate c m).hom) ▷ h.image x ≫
          (λ_ (c ⊗ m)).hom ▷ h.image x =
      (((λ_ c).hom ≫ (ρ_ c).inv) ▷ m ⊗ₘ
          ((h.functor.map (ρ_ x).hom).unmop ≫ (h.functor.map (λ_ x).inv).unmop)) ≫
        (h.copairAssoc (𝟙_ D.carrier, c) (x, 𝟙_ C.carrier) m).hom ≫
          (c ◁ (λ_ m).hom ▷ h.image x) ▷ h.image (𝟙_ D.carrier) ≫
            (h.sndTranslate c (m ⊗ h.image x)).hom ≫ (α_ c m (h.image x)).inv := by
  trans ((𝟙_ C.carrier ⊗ c) ⊗ m) ◁ (h.functor.map (ρ_ x).hom).unmop ≫
    ((λ_ c).hom ▷ m) ▷ h.image x
  · rw [← δ_η_unit_right]
    simp only [copairAssoc_hom, sndTranslate_hom, image]
    monoidal
  trans (((λ_ c).hom ≫ (ρ_ c).inv) ▷ m ⊗ₘ
      ((h.functor.map (ρ_ x).hom).unmop ≫ (h.functor.map (λ_ x).inv).unmop)) ≫
    ((c ⊗ 𝟙_ C.carrier) ⊗ m) ◁ (h.functor.map (λ_ x).hom).unmop ≫
      ((ρ_ c).hom ▷ m) ▷ h.image x
  · rw [tensorHom_def]
    simp only [Category.assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc]
    simp [image]
    monoidal
  · refine congrArg (_ ≫ ·) ?_
    rw [← δ_η_unit_left]
    simp only [copairAssoc_hom, sndTranslate_hom, image]
    monoidal

/-- On the unit, multiplying by an image from the right is multiplying by it from the left. -/
def unitCoagree (x : D.carrier) :
    (𝟙_ C.carrier ⊗ 𝟙_ C.carrier) ⊗ h.image x ≅
      (h.image x ⊗ 𝟙_ C.carrier) ⊗ h.image (𝟙_ D.carrier) :=
  whiskerRightIso (λ_ _) _ ≪≫ λ_ _ ≪≫ (ρ_ _).symm ≪≫ (h.sndTranslate _ _).symm

/-- The agreement on the unit, seen from the left, respects tensor products. -/
theorem unitCoagree_tensor (x y : D.carrier) :
    (h.unitCoagree (x ⊗ y)).hom =
      ((λ_ (𝟙_ C.carrier)).inv ▷ 𝟙_ C.carrier) ▷ h.image (x ⊗ y) ≫
        (h.copairAssoc (x, 𝟙_ C.carrier) (y, 𝟙_ C.carrier) (𝟙_ C.carrier)).hom ≫
          (𝟙_ C.carrier ◁ (h.unitCoagree y).hom) ▷ h.image x ≫
            (h.copairAssoc (x, 𝟙_ C.carrier) (𝟙_ D.carrier, h.image y) (𝟙_ C.carrier)).inv ≫
              (((λ_ (h.image y)).hom ≫ (ρ_ (h.image y)).inv) ▷ 𝟙_ C.carrier ⊗ₘ
                  ((h.functor.map (ρ_ x).hom).unmop ≫ (h.functor.map (λ_ x).inv).unmop)) ≫
                (h.copairAssoc (𝟙_ D.carrier, h.image y) (x, 𝟙_ C.carrier) (𝟙_ C.carrier)).hom ≫
                  (h.image y ◁ (h.unitCoagree x).hom) ▷ h.image (𝟙_ D.carrier) ≫
                    (h.copairAssoc (𝟙_ D.carrier, h.image y) (𝟙_ D.carrier, h.image x)
                      (𝟙_ C.carrier)).inv ≫
                      ((h.imageMul x y).hom ▷ 𝟙_ C.carrier ⊗ₘ
                        (h.functor.map (λ_ (𝟙_ D.carrier)).hom).unmop) := by
  have n₁ : ∀ {c c' : C.carrier} (g : c ⟶ c') (m : C.carrier),
      (g ▷ m) ▷ h.image (𝟙_ D.carrier) ≫ (h.sndTranslate c' m).hom =
        (h.sndTranslate c m).hom ≫ g ▷ m := fun g m ↦ by
    rw [sndTranslate_hom, sndTranslate_hom, ← whisker_exchange_assoc]
    simp
  have n₂ : ∀ (c : C.carrier) {m m' : C.carrier} (g : m ⟶ m'),
      (c ◁ g) ▷ h.image (𝟙_ D.carrier) ≫ (h.sndTranslate c m').hom =
        (h.sndTranslate c m).hom ≫ c ◁ g := fun c {m m'} g ↦ by
    rw [sndTranslate_hom, sndTranslate_hom, ← whisker_exchange_assoc]
    simp
  have l₁ : (h.copairAssoc (𝟙_ D.carrier, h.image y) (𝟙_ D.carrier, h.image x)
        (𝟙_ C.carrier)).inv ≫
      ((h.image y ⊗ h.image x) ⊗ 𝟙_ C.carrier) ◁
          (h.functor.map (λ_ (𝟙_ D.carrier)).hom).unmop ≫
        (h.sndTranslate (h.image y ⊗ h.image x) (𝟙_ C.carrier)).hom =
      (h.image y ◁ (h.sndTranslate (h.image x) (𝟙_ C.carrier)).hom) ▷
          h.image (𝟙_ D.carrier) ≫
        (h.sndTranslate (h.image y) (h.image x ⊗ 𝟙_ C.carrier)).hom ≫ (α_ _ _ _).inv := by
    rw [Iso.inv_comp_eq,
      reassoc_of% (h.sndTranslate_assoc (h.image y) (h.image x) (𝟙_ C.carrier))]
    simp
  have l₂ : ∀ {Z : C.carrier} (r : h.image y ⊗ (𝟙_ C.carrier ⊗ h.image x) ⟶ Z),
      (((λ_ (h.image y)).hom ≫ (ρ_ (h.image y)).inv) ▷ 𝟙_ C.carrier ⊗ₘ
          ((h.functor.map (ρ_ x).hom).unmop ≫ (h.functor.map (λ_ x).inv).unmop)) ≫
        (h.copairAssoc (𝟙_ D.carrier, h.image y) (x, 𝟙_ C.carrier) (𝟙_ C.carrier)).hom ≫
          (h.image y ◁ (λ_ (𝟙_ C.carrier)).hom ▷ h.image x) ▷ h.image (𝟙_ D.carrier) ≫
            (h.sndTranslate (h.image y) (𝟙_ C.carrier ⊗ h.image x)).hom ≫ r =
      (h.copairAssoc (x, 𝟙_ C.carrier) (𝟙_ D.carrier, h.image y) (𝟙_ C.carrier)).hom ≫
        (𝟙_ C.carrier ◁ (h.sndTranslate (h.image y) (𝟙_ C.carrier)).hom) ▷ h.image x ≫
          (λ_ (h.image y ⊗ 𝟙_ C.carrier)).hom ▷ h.image x ≫
            (α_ (h.image y) (𝟙_ C.carrier) (h.image x)).hom ≫ r := fun r ↦ by
    rw [reassoc_of% (h.coexchange_translate (h.image y) (𝟙_ C.carrier) x)]
    simp
  rw [← cancel_mono (h.sndTranslate (h.image (x ⊗ y)) (𝟙_ C.carrier)).hom, ← cancel_mono (ρ_ _).hom]
  simp only [Category.assoc]
  rw [tensorHom_def' ((h.imageMul x y).hom ▷ 𝟙_ C.carrier)]
  simp only [Category.assoc]
  rw [reassoc_of% (n₁ (h.imageMul x y).hom (𝟙_ C.carrier)), reassoc_of% l₁]
  simp only [unitCoagree, Iso.trans_hom, Iso.symm_hom, MonoidalCategory.whiskerLeft_comp,
    MonoidalCategory.comp_whiskerRight, Category.assoc, whiskerRightIso_hom]
  rw [← MonoidalCategory.comp_whiskerRight_assoc (h.image y ◁
      (h.sndTranslate (h.image x) (𝟙_ C.carrier)).inv), ← MonoidalCategory.whiskerLeft_comp,
    Iso.inv_hom_id]
  simp only [MonoidalCategory.whiskerLeft_id, MonoidalCategory.id_whiskerRight, Category.id_comp]
  simp only [MonoidalCategory.comp_whiskerRight] at l₂
  rw [reassoc_of% (n₂ (h.image y) (ρ_ (h.image x)).inv),
    reassoc_of% (n₂ (h.image y) (λ_ (h.image x)).hom), l₂]
  simp only [Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← MonoidalCategory.comp_whiskerRight_assoc (𝟙_ C.carrier ◁
      (h.sndTranslate (h.image y) (𝟙_ C.carrier)).inv), ← MonoidalCategory.whiskerLeft_comp,
    Iso.inv_hom_id, MonoidalCategory.rightUnitor_naturality, ← cancel_mono (h.imageMul x y).inv]
  have e : (h.imageMul x y).inv = (δ h.functor x y).unmop := rfl
  simp only [MonoidalCategory.whiskerLeft_id, MonoidalCategory.id_whiskerRight, Category.id_comp,
    Category.assoc, Iso.hom_inv_id, Category.comp_id]
  simp only [e, copairAssoc_hom, image]
  monoidal

end Canon.CentralAlgebra.MopPairing
