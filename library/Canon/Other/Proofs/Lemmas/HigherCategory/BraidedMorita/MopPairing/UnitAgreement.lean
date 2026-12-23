import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.MopPairing
import Mathlib.CategoryTheory.Monoidal.Action.End
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The agreement of the two multiplications of the unit

Pairs of `C` and `D` act on `C` by multiplication from both sides through the pairing, so on the
unit an object of `D` acts as its image acts from the other side, compatibly with tensor products.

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

/-- Pairs of `C` and `D` act on `C` from the right by multiplication from both sides. -/
@[instance_reducible]
noncomputable def pairRightAction : MonoidalRightAction (C.carrier × D.carrier) C.carrier :=
  MonoidalRightAction.actionOfMonoidalFunctorToEndofunctor (h.pairAction ⋙ ObjectProperty.ι _)

/-- The image of an object of `D` in `C`. -/
abbrev image (d : D.carrier) : C.carrier := (h.functor.obj d).unmop

/-- Associativity of multiplication by pairs from both sides. -/
def pairAssoc (c : C.carrier) (p q : C.carrier × D.carrier) :
    (h.image (p.2 ⊗ q.2) ⊗ c) ⊗ (p.1 ⊗ q.1) ≅
      (h.image q.2 ⊗ ((h.image p.2 ⊗ c) ⊗ p.1)) ⊗ q.1 :=
  whiskerRightIso (whiskerRightIso
      ((unmopFunctor C.carrier).mapIso (Functor.Monoidal.μIso h.functor p.2 q.2).symm) c) _ ≪≫
    (α_ _ p.1 q.1).symm ≪≫
      whiskerRightIso (whiskerRightIso (α_ (h.image q.2) (h.image p.2) c) p.1 ≪≫ α_ _ _ _) q.1

theorem pairAssoc_hom (c : C.carrier) (p q : C.carrier × D.carrier) :
    (h.pairAssoc c p q).hom = (δ h.functor p.2 q.2).unmop ▷ c ▷ (p.1 ⊗ q.1) ≫
      (α_ (((h.image q.2) ⊗ h.image p.2) ⊗ c) p.1 q.1).inv ≫
        ((α_ _ _ c).hom ▷ p.1 ≫ (α_ _ _ p.1).hom) ▷ q.1 :=
  rfl

theorem pairRightAction_assoc (c : C.carrier) (p q : C.carrier × D.carrier) :
    letI := h.pairRightAction
    (αᵣ c p q).hom = (h.pairAssoc c p q).hom := by
  let _ := h.pairRightAction
  simp [pairAction]
  change (((δ h.functor p.2 q.2).unmop ▷ c) ⊗ₘ 𝟙 (p.1 ⊗ q.1)) ≫
    (α_ _ p.1 q.1).inv ≫ ((α_ _ _ c).hom ▷ p.1 ≫ (α_ _ _ p.1).hom) ▷ q.1 = _
  rw [pairAssoc_hom]
  simp [tensorHom_def]

/-- Pairs with trivial second component multiply from the right. -/
def fstTranslate (c a : C.carrier) :
    (h.image (𝟙_ D.carrier) ⊗ c) ⊗ a ≅ c ⊗ a :=
  whiskerRightIso (whiskerRightIso
    ((unmopFunctor C.carrier).mapIso (Functor.Monoidal.εIso h.functor).symm) c ≪≫ λ_ c) a

theorem fstTranslate_hom (c a : C.carrier) :
    (h.fstTranslate c a).hom = ((η h.functor).unmop ▷ c ≫ (λ_ c).hom) ▷ a :=
  rfl

theorem δ_unit_left (d : D.carrier) : (δ h.functor (𝟙_ D.carrier) d).unmop =
    (h.functor.map (λ_ d).hom).unmop ≫ (ρ_ (h.image d)).inv ≫ h.image d ◁ (ε h.functor).unmop := by
  have e : δ h.functor (𝟙_ D.carrier) d =
      h.functor.map (λ_ d).hom ≫ (λ_ (h.functor.obj d)).inv ≫ ε h.functor ▷ h.functor.obj d := by
    rw [← cancel_mono (μ h.functor (𝟙_ D.carrier) d)]
    simp
  rw [e]
  rfl

theorem δ_unit_right (d : D.carrier) : (δ h.functor d (𝟙_ D.carrier)).unmop =
    (h.functor.map (ρ_ d).hom).unmop ≫ (λ_ (h.image d)).inv ≫ (ε h.functor).unmop ▷ h.image d := by
  have e : δ h.functor d (𝟙_ D.carrier) =
      h.functor.map (ρ_ d).hom ≫ (ρ_ (h.functor.obj d)).inv ≫ h.functor.obj d ◁ ε h.functor := by
    rw [← cancel_mono (μ h.functor d (𝟙_ D.carrier))]
    simp
  rw [e]
  rfl

@[reassoc (attr := simp)]
theorem ε_η_unmop : (ε h.functor).unmop ≫ (η h.functor).unmop = 𝟙 (𝟙_ C.carrier) :=
  congrArg Quiver.Hom.unmop (Functor.Monoidal.ε_η h.functor)

@[reassoc (attr := simp)]
theorem map_unmop_inv_hom {x y : D.carrier} (e : x ≅ y) :
    (h.functor.map e.inv).unmop ≫ (h.functor.map e.hom).unmop = 𝟙 _ :=
  ((unmopFunctor C.carrier).mapIso (h.functor.mapIso e)).inv_hom_id

theorem fstTranslate_assoc (c a a' : C.carrier) :
    (h.pairAssoc c (a, 𝟙_ D.carrier) (a', 𝟙_ D.carrier)).hom ≫
        (h.image (𝟙_ D.carrier) ◁ (h.fstTranslate c a).hom) ▷ a' ≫
          (h.fstTranslate (c ⊗ a) a').hom =
      (h.functor.map (λ_ (𝟙_ D.carrier)).hom).unmop ▷ c ▷ (a ⊗ a') ≫
        (h.fstTranslate c (a ⊗ a')).hom ≫ (α_ c a a').inv := by
  simp only [pairAssoc_hom, fstTranslate_hom, δ_unit_left, image]
  simp
  rw [← reassoc_of% (MonoidalCategory.whiskerLeft_comp (h.functor.obj (𝟙_ D.carrier)).unmop
    ((ε h.functor).unmop ▷ c ▷ a ▷ a')), ← MonoidalCategory.comp_whiskerRight,
    ← MonoidalCategory.comp_whiskerRight, ← MonoidalCategory.comp_whiskerRight, ε_η_unmop]
  simp

theorem exchange_translate (c a : C.carrier) (d : D.carrier) :
    (h.pairAssoc c (a, 𝟙_ D.carrier) (𝟙_ C.carrier, d)).hom ≫
        (h.image d ◁ (h.fstTranslate c a).hom) ▷ 𝟙_ C.carrier ≫
          (ρ_ (h.image d ⊗ (c ⊗ a))).hom ≫ (α_ (h.image d) c a).inv =
      (((h.functor.map (λ_ d).hom).unmop ≫ (h.functor.map (ρ_ d).inv).unmop) ▷ c ⊗ₘ
          ((ρ_ a).hom ≫ (λ_ a).inv)) ≫
        (h.pairAssoc c (𝟙_ C.carrier, d) (a, 𝟙_ D.carrier)).hom ≫
          (h.image (𝟙_ D.carrier) ◁ (ρ_ (h.image d ⊗ c)).hom) ▷ a ≫
            (h.fstTranslate (h.image d ⊗ c) a).hom := by
  simp only [pairAssoc_hom, fstTranslate_hom, δ_unit_left, δ_unit_right, image]
  simp [tensorHom_def]
  have e₁ : ∀ x y : C.carrier, (ε h.functor).unmop ▷ x ▷ y ≫ (η h.functor).unmop ▷ x ▷ y =
      𝟙 _ := fun x y ↦ by
    rw [← MonoidalCategory.comp_whiskerRight, ← MonoidalCategory.comp_whiskerRight, ε_η_unmop]
    simp
  have e₂ : ∀ x y z : C.carrier, (ε h.functor).unmop ▷ x ▷ y ▷ z ≫
      (η h.functor).unmop ▷ x ▷ y ▷ z = 𝟙 _ := fun x y z ↦ by
    rw [← MonoidalCategory.comp_whiskerRight, e₁]
    simp
  have e₃ : (h.functor.map (ρ_ d).inv).unmop ▷ c ▷ a ≫ (h.functor.map (ρ_ d).hom).unmop ▷ c ▷ a =
      𝟙 _ := by
    rw [← MonoidalCategory.comp_whiskerRight, ← MonoidalCategory.comp_whiskerRight,
      map_unmop_inv_hom]
    simp
  rw [← MonoidalCategory.whiskerLeft_comp_assoc _ ((ε h.functor).unmop ▷ c ▷ a), e₁,
    reassoc_of% e₃, reassoc_of% (e₂ (h.functor.obj d).unmop c a)]
  simp

/-- The pairing reverses tensor products. -/
def imageMul (x y : D.carrier) : h.image y ⊗ h.image x ≅ h.image (x ⊗ y) :=
  (unmopFunctor C.carrier).mapIso (Functor.Monoidal.μIso h.functor x y)

/-- On the unit, multiplying by an image from the left is multiplying by it from the right. -/
def unitAgree (x : D.carrier) :
    (h.image x ⊗ 𝟙_ C.carrier) ⊗ 𝟙_ C.carrier ≅
      (h.image (𝟙_ D.carrier) ⊗ 𝟙_ C.carrier) ⊗ h.image x :=
  ρ_ _ ≪≫ ρ_ _ ≪≫ (λ_ _).symm ≪≫ (h.fstTranslate _ _).symm

/-- The agreement on the unit respects tensor products. -/
theorem unitAgree_tensor (x y : D.carrier) :
    (h.unitAgree (x ⊗ y)).hom =
      (h.image (x ⊗ y) ⊗ 𝟙_ C.carrier) ◁ (λ_ (𝟙_ C.carrier)).inv ≫
        (h.pairAssoc (𝟙_ C.carrier) (𝟙_ C.carrier, x) (𝟙_ C.carrier, y)).hom ≫
          (h.image y ◁ (h.unitAgree x).hom) ▷ 𝟙_ C.carrier ≫
            (h.pairAssoc (𝟙_ C.carrier) (h.image x, 𝟙_ D.carrier) (𝟙_ C.carrier, y)).inv ≫
              (((h.functor.map (λ_ y).hom).unmop ≫ (h.functor.map (ρ_ y).inv).unmop) ▷
                  𝟙_ C.carrier ⊗ₘ ((ρ_ (h.image x)).hom ≫ (λ_ (h.image x)).inv)) ≫
                (h.pairAssoc (𝟙_ C.carrier) (𝟙_ C.carrier, y) (h.image x, 𝟙_ D.carrier)).hom ≫
                  (h.image (𝟙_ D.carrier) ◁ (h.unitAgree y).hom) ▷ h.image x ≫
                    (h.pairAssoc (𝟙_ C.carrier) (h.image y, 𝟙_ D.carrier)
                      (h.image x, 𝟙_ D.carrier)).inv ≫
                      ((h.functor.map (λ_ (𝟙_ D.carrier)).hom).unmop ▷ 𝟙_ C.carrier ⊗ₘ
                        (h.imageMul x y).hom) := by
  have n₁ : ∀ {c c' : C.carrier} (g : c ⟶ c') (a : C.carrier),
      (h.image (𝟙_ D.carrier) ◁ g) ▷ a ≫ (h.fstTranslate c' a).hom =
        (h.fstTranslate c a).hom ≫ g ▷ a := fun {c c'} g a ↦ by
    rw [fstTranslate_hom, fstTranslate_hom, ← MonoidalCategory.comp_whiskerRight,
      ← MonoidalCategory.comp_whiskerRight]
    simp [whisker_exchange_assoc]
  have n₂ : ∀ {a a' : C.carrier} (g : a ⟶ a') (c : C.carrier),
      (h.image (𝟙_ D.carrier) ⊗ c) ◁ g ≫ (h.fstTranslate c a').hom =
        (h.fstTranslate c a).hom ≫ c ◁ g := fun g c ↦ by
    rw [fstTranslate_hom, fstTranslate_hom, whisker_exchange]
  have l₁ : (h.pairAssoc (𝟙_ C.carrier) (h.image y, 𝟙_ D.carrier) (h.image x, 𝟙_ D.carrier)).inv ≫
      (h.functor.map (λ_ (𝟙_ D.carrier)).hom).unmop ▷ (𝟙_ C.carrier) ▷ (h.image y ⊗ h.image x) ≫
        (h.fstTranslate (𝟙_ C.carrier) (h.image y ⊗ h.image x)).hom =
      (h.image (𝟙_ D.carrier) ◁ (h.fstTranslate (𝟙_ C.carrier) (h.image y)).hom) ▷ h.image x ≫
        (h.fstTranslate ((𝟙_ C.carrier) ⊗ h.image y) (h.image x)).hom ≫
          (α_ (𝟙_ C.carrier) (h.image y) (h.image x)).hom := by
    rw [Iso.inv_comp_eq, reassoc_of% (h.fstTranslate_assoc (𝟙_ C.carrier) (h.image y) (h.image x))]
    simp
  have l₂ : ∀ {Z : C.carrier} (r : ((h.image y ⊗ (𝟙_ C.carrier)) ⊗ h.image x) ⟶ Z),
      (((h.functor.map (λ_ y).hom).unmop ≫ (h.functor.map (ρ_ y).inv).unmop) ▷ (𝟙_ C.carrier) ⊗ₘ
          ((ρ_ (h.image x)).hom ≫ (λ_ (h.image x)).inv)) ≫
        (h.pairAssoc (𝟙_ C.carrier) ((𝟙_ C.carrier), y) (h.image x, 𝟙_ D.carrier)).hom ≫
          (h.image (𝟙_ D.carrier) ◁ (ρ_ (h.image y ⊗ (𝟙_ C.carrier))).hom) ▷ h.image x ≫
            (h.fstTranslate (h.image y ⊗ (𝟙_ C.carrier)) (h.image x)).hom ≫ r =
      (h.pairAssoc (𝟙_ C.carrier) (h.image x, 𝟙_ D.carrier) ((𝟙_ C.carrier), y)).hom ≫
        (h.image y ◁ (h.fstTranslate (𝟙_ C.carrier) (h.image x)).hom) ▷ (𝟙_ C.carrier) ≫
          (ρ_ (h.image y ⊗ ((𝟙_ C.carrier) ⊗ h.image x))).hom ≫
            (α_ (h.image y) (𝟙_ C.carrier) (h.image x)).inv ≫ r :=
    fun r ↦ by rw [← reassoc_of% (h.exchange_translate (𝟙_ C.carrier) (h.image x) y)]
  rw [← cancel_mono (h.fstTranslate (𝟙_ C.carrier) (h.image (x ⊗ y))).hom, ← cancel_mono (λ_ _).hom]
  simp only [Category.assoc, tensorHom_def]
  rw [reassoc_of% (n₂ (h.imageMul x y).hom (𝟙_ C.carrier)), reassoc_of% l₁]
  simp only [unitAgree, Iso.trans_hom, Iso.symm_hom, MonoidalCategory.whiskerLeft_comp,
    MonoidalCategory.comp_whiskerRight, Category.assoc]
  rw [← MonoidalCategory.comp_whiskerRight_assoc (h.image (𝟙_ D.carrier) ◁
      (h.fstTranslate (𝟙_ C.carrier) (h.image y)).inv), ← MonoidalCategory.whiskerLeft_comp,
    Iso.inv_hom_id]
  simp only [MonoidalCategory.whiskerLeft_id, MonoidalCategory.id_whiskerRight, Category.id_comp]
  rw [reassoc_of% (n₁ (λ_ (h.image y)).inv (h.image x)),
    reassoc_of% (n₁ (ρ_ (h.image y)).hom (h.image x))]
  simp only [tensorHom_def, MonoidalCategory.comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp, Category.assoc] at l₂
  rw [l₂]
  simp only [Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← MonoidalCategory.comp_whiskerRight_assoc (h.image y ◁
      (h.fstTranslate (𝟙_ C.carrier) (h.image x)).inv), ← MonoidalCategory.whiskerLeft_comp,
    Iso.inv_hom_id, MonoidalCategory.leftUnitor_naturality, ← cancel_mono (h.imageMul x y).inv]
  have e : (h.imageMul x y).inv = (δ h.functor x y).unmop := rfl
  simp only [MonoidalCategory.whiskerLeft_id, MonoidalCategory.id_whiskerRight, Category.id_comp,
    Category.assoc, Iso.hom_inv_id, Category.comp_id]
  simp only [e, pairAssoc_hom, image]
  monoidal

end Canon.CentralAlgebra.MopPairing
