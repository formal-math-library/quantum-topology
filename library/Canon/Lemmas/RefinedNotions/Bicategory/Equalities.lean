import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor
import Mathlib.CategoryTheory.Bicategory.Strict.Basic

/-!
# Invertible 2-morphisms that are equalities

In a strict bicategory every composite of equalities, associators and unitors is an equality, so any
two such composites with the same ends agree. A map to a strict bicategory that preserves identities
and composites is a pseudofunctor.
-/

open CategoryTheory Bicategory

universe w₁ w₂ v₁ v₂ u₁ u₂

namespace RefinedNotions

section

variable {D : Type u₂} [Bicategory.{w₂, v₂} D] {a b c d : D}

/-- An invertible 2-morphism that is an equality. -/
def IsEquality {f g : a ⟶ b} (e : f ≅ g) : Prop := ∃ h : f = g, e = eqToIso h

namespace IsEquality

/-- There is at most one equality between two 1-morphisms. -/
theorem ext {f g : a ⟶ b} {e e' : f ≅ g} (h : IsEquality e) (h' : IsEquality e') : e = e' :=
  h.choose_spec.trans h'.choose_spec.symm

theorem eqToIso {f g : a ⟶ b} (h : f = g) : IsEquality (eqToIso h) := ⟨h, rfl⟩

theorem symm {f g : a ⟶ b} {e : f ≅ g} (h : IsEquality e) : IsEquality e.symm := by
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, rfl⟩

theorem trans {f g h : a ⟶ b} {e : f ≅ g} {e' : g ≅ h} (he : IsEquality e) (he' : IsEquality e') :
    IsEquality (e ≪≫ e') := by
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨rfl, rfl⟩ := he'
  exact ⟨rfl, Iso.ext (Category.id_comp _)⟩

theorem whiskerLeft (f : a ⟶ b) {g h : b ⟶ c} {e : g ≅ h} (he : IsEquality e) :
    IsEquality (whiskerLeftIso f e) := by
  obtain ⟨rfl, rfl⟩ := he
  exact ⟨rfl, Iso.ext (Bicategory.whiskerLeft_id _ _)⟩

theorem whiskerRight {f g : a ⟶ b} {e : f ≅ g} (he : IsEquality e) (h : b ⟶ c) :
    IsEquality (whiskerRightIso e h) := by
  obtain ⟨rfl, rfl⟩ := he
  exact ⟨rfl, Iso.ext (Bicategory.id_whiskerRight _ _)⟩

variable [Bicategory.Strict D]

theorem associator (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) : IsEquality (α_ f g h) :=
  ⟨_, Strict.associator_eqToIso f g h⟩

theorem leftUnitor (f : a ⟶ b) : IsEquality (λ_ f) := ⟨_, Strict.leftUnitor_eqToIso f⟩

theorem rightUnitor (f : a ⟶ b) : IsEquality (ρ_ f) := ⟨_, Strict.rightUnitor_eqToIso f⟩

end IsEquality

end

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  [Bicategory.Strict D]

/-- A 1-morphism composed with identities on both sides. -/
theorem id_comp_comp_id {a b : D} (f : a ⟶ b) : 𝟙 a ≫ f ≫ 𝟙 b = f := by simp

/-- A map to a strict bicategory that preserves identities and composites, and takes 1-morphisms
with a 2-morphism between them to the same 1-morphism. -/
def pseudofunctorOfEq (o : B → D) (m : ∀ {a b : B}, (a ⟶ b) → (o a ⟶ o b))
    (h₂ : ∀ {a b : B} {f g : a ⟶ b}, (f ⟶ g) → m f = m g) (hid : ∀ a, m (𝟙 a) = 𝟙 (o a))
    (hcomp : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c), m (f ≫ g) = m f ≫ m g) : B ⥤ᵖ D where
  obj := o
  map := m
  map₂ η := eqToHom (h₂ η)
  map₂_id _ := rfl
  map₂_comp _ _ := (eqToHom_trans _ _).symm
  mapId a := eqToIso (hid a)
  mapComp f g := eqToIso (hcomp f g)
  map₂_whisker_left f _ _ η := by simp
  map₂_whisker_right η h := by simp
  map₂_associator f g h := by simp [Strict.associator_eqToIso]
  map₂_left_unitor f := by simp [Strict.leftUnitor_eqToIso]
  map₂_right_unitor f := by simp [Strict.rightUnitor_eqToIso]

end RefinedNotions
