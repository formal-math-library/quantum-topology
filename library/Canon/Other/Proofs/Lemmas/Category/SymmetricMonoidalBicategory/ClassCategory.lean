import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory
import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The symmetric monoidal category of classes of 1-morphisms

Identifying isomorphic 1-morphisms of a symmetric monoidal bicategory leaves a symmetric monoidal
category. The existence of invertible 2-cells between composites of 1-morphisms can be decided
there.
-/

namespace Canon

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData

universe w v u

/-- The objects of a bicategory, as the objects of the category whose morphisms are isomorphism
classes of 1-morphisms. -/
structure ClassCategory (B : Type u) where
  /-- The object. -/
  as : B

namespace ClassCategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- The isomorphism class of a 1-morphism. -/
abbrev Hom (a b : ClassCategory B) : Type v := Quotient (isIsomorphicSetoid (a.as ⟶ b.as))

instance category : Category.{v} (ClassCategory B) where
  Hom := Hom
  id a := Quotient.mk _ (𝟙 a.as)
  comp := Quotient.map₂ (· ≫ ·) fun _ _ ⟨i⟩ _ _ ⟨j⟩ =>
    ⟨whiskerRightIso i _ ≪≫ whiskerLeftIso _ j⟩
  id_comp := Quotient.ind fun f => Quotient.sound ⟨λ_ f⟩
  comp_id := Quotient.ind fun f => Quotient.sound ⟨ρ_ f⟩
  assoc := fun f g h => Quotient.inductionOn₃ f g h fun f g h => Quotient.sound ⟨α_ f g h⟩

/-- The class of a 1-morphism. -/
abbrev cls {a b : B} (f : a ⟶ b) : (⟨a⟩ : ClassCategory B) ⟶ ⟨b⟩ := Quotient.mk _ f

theorem cls_eq {a b : B} {f g : a ⟶ b} (i : f ≅ g) : cls f = cls g := Quotient.sound ⟨i⟩

theorem nonempty_iso {a b : B} {f g : a ⟶ b} (h : cls f = cls g) : Nonempty (f ≅ g) :=
  Quotient.exact h

theorem cls_comp {a b c : B} (f : a ⟶ b) (g : b ⟶ c) : cls (f ≫ g) = cls f ≫ cls g := rfl

theorem cls_id (a : B) : cls (𝟙 a) = 𝟙 (⟨a⟩ : ClassCategory B) := rfl

/-- An equivalence of objects gives an isomorphism. -/
@[simps]
def ofEquivalence {a b : B} (e : a ≌ b) : (⟨a⟩ : ClassCategory B) ≅ ⟨b⟩ where
  hom := cls e.hom
  inv := cls e.inv
  hom_inv_id := Quotient.sound ⟨e.unit.symm⟩
  inv_hom_id := Quotient.sound ⟨e.counit⟩

variable [SymmetricMonoidalBicategory B]

instance monoidalCategoryStruct : MonoidalCategoryStruct (ClassCategory B) where
  tensorObj a b := ⟨tensorObj a.as b.as⟩
  tensorHom := Quotient.map₂ tensorHom fun _ _ ⟨i⟩ _ _ ⟨j⟩ => ⟨tensorIso i j⟩
  whiskerLeft a _ _ := Quotient.map (fun f => tensorHom (𝟙 a.as) f) fun _ _ ⟨i⟩ =>
    ⟨tensorIso (Iso.refl _) i⟩
  whiskerRight f b := Quotient.liftOn f (fun g => Quotient.mk _ (tensorHom g (𝟙 b.as)))
    fun _ _ ⟨i⟩ => Quotient.sound ⟨tensorIso i (Iso.refl _)⟩
  tensorUnit := ⟨unit⟩
  associator a b c := ofEquivalence (associator a.as b.as c.as)
  leftUnitor a := ofEquivalence (leftUnitor a.as)
  rightUnitor a := (ofEquivalence (rightUnitor a.as)).symm

instance monoidalCategory : MonoidalCategory (ClassCategory B) :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun a b => Quotient.sound ⟨tensorId a.as b.as⟩)
    (id_tensorHom := fun _ => Quotient.ind fun _ => rfl)
    (tensorHom_id := fun f _ => Quotient.inductionOn f fun _ => rfl)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ => Quotient.inductionOn₂ f₁ f₂ fun f₁ f₂ =>
      Quotient.inductionOn₂ g₁ g₂ fun g₁ g₂ => Quotient.sound ⟨tensorComp f₁ f₂ g₁ g₂⟩)
    (associator_naturality := fun f₁ f₂ f₃ => Quotient.inductionOn₃ f₁ f₂ f₃ fun f g h =>
      Quotient.sound ⟨associatorNat f g h⟩)
    (leftUnitor_naturality := fun f => Quotient.inductionOn f fun f =>
      Quotient.sound ⟨leftUnitorNat f⟩)
    (rightUnitor_naturality := fun f => Quotient.inductionOn f fun f =>
      Quotient.sound ⟨(rightUnitorNat f).mate⟩)
    (pentagon := fun a b c d => Quotient.sound ⟨pentagonator a.as b.as c.as d.as⟩)
    (triangle := fun a b => Quotient.sound
      ⟨(λ_ _).symm ≪≫
        whiskerRightIso
          ((WeakInverse.ofEquivalence (rightUnitor a.as)).tensorRight b.as).counit.symm _ ≪≫
        α_ _ _ _ ≪≫ whiskerLeftIso _ (middleUnit a.as b.as) ≪≫ ρ_ _⟩)

instance symmetricCategory : SymmetricCategory (ClassCategory B) where
  braiding a b :=
    { hom := cls (braiding a.as b.as)
      inv := cls (braiding b.as a.as)
      hom_inv_id := Quotient.sound ⟨(syllepsis a.as b.as).symm⟩
      inv_hom_id := Quotient.sound ⟨(syllepsis b.as a.as).symm⟩ }
  braiding_naturality_right a _ _ := Quotient.ind fun f =>
    Quotient.sound ⟨braidingNat (𝟙 a.as) f⟩
  braiding_naturality_left f b := Quotient.inductionOn f fun f =>
    Quotient.sound ⟨braidingNat f (𝟙 b.as)⟩
  hexagon_forward a b c := Quotient.sound ⟨hexagonatorForward a.as b.as c.as⟩
  hexagon_reverse a b c := Quotient.sound ⟨hexagonatorReverse a.as b.as c.as⟩
  symmetry a b := Quotient.sound ⟨(syllepsis a.as b.as).symm⟩

end ClassCategory

end Canon
