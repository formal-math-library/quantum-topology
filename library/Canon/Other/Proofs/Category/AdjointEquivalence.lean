import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Composition of adjoint equivalences and their isomorphisms

Adjoint equivalences in a bicategory (Mathlib's `Bicategory.Equivalence`) compose and can be
reversed. An isomorphism between two of them is a pair of invertible 2-morphisms, one between the
1-morphisms and one between their inverses, that carries unit to unit and counit to counit; such
isomorphisms compose and can be whiskered with adjoint equivalences.

In the Morita bicategory an adjoint equivalence is a Morita context, and these are the composite,
the reversed context and the isomorphisms of Morita contexts.
-/

universe w v u

namespace Canon

open CategoryTheory Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a b c : B}

namespace AdjointEquivalence

/-- The adjunction underlying an adjoint equivalence. -/
def adjunction (e : a ≌ b) : e.hom ⊣ e.inv where
  unit := e.unit.hom
  counit := e.counit.hom
  left_triangle := e.left_triangle_hom
  right_triangle := e.right_triangle_hom

/-- The adjoint equivalence in the other direction. -/
def symm (e : a ≌ b) : b ≌ a where
  hom := e.inv
  inv := e.hom
  unit := e.counit.symm
  counit := e.unit.symm
  left_triangle := Iso.ext <| by
    rw [leftZigzagIso_hom, Iso.symm_hom, Iso.symm_hom, ← rightZigzagIso_inv, e.right_triangle]
    simp

/-- The composite of two adjoint equivalences: the composite 1-morphisms, with the units and the
counits pasted. -/
def trans (e : a ≌ b) (e' : b ≌ c) : a ≌ c where
  hom := e.hom ≫ e'.hom
  inv := e'.inv ≫ e.inv
  unit := e.unit ≪⊗≫ whiskerLeftIso e.hom (whiskerRightIso e'.unit e.inv) ≪⊗≫ Iso.refl _
  counit := Iso.refl _ ≪⊗≫ whiskerLeftIso e'.inv (whiskerRightIso e.counit e'.hom) ≪⊗≫ e'.counit
  left_triangle := Iso.ext <| by
    have h := Adjunction.comp_left_triangle_aux (adjunction e) (adjunction e')
    simpa [bicategoricalIsoComp, bicategoricalComp, adjunction] using h

end AdjointEquivalence

/-- An isomorphism of adjoint equivalences from `e` to `e'`: invertible 2-morphisms between the
1-morphisms and between their inverses that carry the unit of `e` to that of `e'` and the counit of
`e` to that of `e'`.

-/
@[ext]
structure EquivalenceIso (e e' : a ≌ b) where
  /-- The isomorphism of the 1-morphisms. -/
  homIso : e.hom ≅ e'.hom
  /-- The isomorphism of the inverse 1-morphisms. -/
  invIso : e.inv ≅ e'.inv
  /-- The unit is carried to the unit. -/
  unit_comp : e.unit.hom ≫ homIso.hom ▷ e.inv ≫ e'.hom ◁ invIso.hom = e'.unit.hom
  /-- The counit is carried to the counit. -/
  counit_comp : invIso.hom ▷ e.hom ≫ e'.inv ◁ homIso.hom ≫ e'.counit.hom = e.counit.hom

namespace EquivalenceIso

variable {e e' e'' : a ≌ b}

/-- The identity 2-morphisms carry the unit to the unit. -/
lemma refl_unit_comp (e : a ≌ b) :
    e.unit.hom ≫ (Iso.refl e.hom).hom ▷ e.inv ≫ e.hom ◁ (Iso.refl e.inv).hom =
      e.unit.hom := by simp

/-- The identity 2-morphisms carry the counit to the counit. -/
lemma refl_counit_comp (e : a ≌ b) :
    (Iso.refl e.inv).hom ▷ e.hom ≫ e.inv ◁ (Iso.refl e.hom).hom ≫ e.counit.hom =
      e.counit.hom := by simp

/-- The identity isomorphism of an adjoint equivalence. -/
@[simps]
def refl (e : a ≌ b) : EquivalenceIso e e where
  homIso := Iso.refl _
  invIso := Iso.refl _
  unit_comp := refl_unit_comp e
  counit_comp := refl_counit_comp e

/-- Composite 2-morphisms carry the unit to the unit. -/
lemma trans_unit_comp (α : EquivalenceIso e e') (β : EquivalenceIso e' e'') :
    e.unit.hom ≫ (α.homIso ≪≫ β.homIso).hom ▷ e.inv ≫ e''.hom ◁ (α.invIso ≪≫ β.invIso).hom =
      e''.unit.hom := by
  simp only [Iso.trans_hom, comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc]
  rw [← reassoc_of% whisker_exchange β.homIso.hom α.invIso.hom, reassoc_of% α.unit_comp,
    β.unit_comp]

/-- Composite 2-morphisms carry the counit to the counit. -/
lemma trans_counit_comp (α : EquivalenceIso e e') (β : EquivalenceIso e' e'') :
    (α.invIso ≪≫ β.invIso).hom ▷ e.hom ≫ e''.inv ◁ (α.homIso ≪≫ β.homIso).hom ≫ e''.counit.hom =
      e.counit.hom := by
  simp only [Iso.trans_hom, comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc]
  rw [← reassoc_of% whisker_exchange β.invIso.hom α.homIso.hom, β.counit_comp, α.counit_comp]

/-- The composite of two isomorphisms of adjoint equivalences. -/
@[simps]
def trans (α : EquivalenceIso e e') (β : EquivalenceIso e' e'') : EquivalenceIso e e'' where
  homIso := α.homIso ≪≫ β.homIso
  invIso := α.invIso ≪≫ β.invIso
  unit_comp := trans_unit_comp α β
  counit_comp := trans_counit_comp α β

/-- Inverse 2-morphisms carry the unit to the unit. -/
lemma symm_unit_comp (α : EquivalenceIso e e') :
    e'.unit.hom ≫ α.homIso.symm.hom ▷ e'.inv ≫ e.hom ◁ α.invIso.symm.hom =
      e.unit.hom := by
  rw [← α.unit_comp]
  simp [← whisker_exchange_assoc]

/-- Inverse 2-morphisms carry the counit to the counit. -/
lemma symm_counit_comp (α : EquivalenceIso e e') :
    α.invIso.symm.hom ▷ e'.hom ≫ e.inv ◁ α.homIso.symm.hom ≫ e.counit.hom =
      e'.counit.hom := by
  rw [← α.counit_comp]
  simp [whisker_exchange_assoc]

/-- The inverse of an isomorphism of adjoint equivalences. -/
@[simps]
def symm (α : EquivalenceIso e e') : EquivalenceIso e' e where
  homIso := α.homIso.symm
  invIso := α.invIso.symm
  unit_comp := symm_unit_comp α
  counit_comp := symm_counit_comp α

/-- 2-morphisms whiskered on the left carry the unit to the unit. -/
lemma whiskerLeft_unit_comp (e : a ≌ b) {f f' : b ≌ c} (β : EquivalenceIso f f') :
    (AdjointEquivalence.trans e f).unit.hom ≫
        (whiskerLeftIso e.hom β.homIso).hom ▷ (AdjointEquivalence.trans e f).inv ≫
        (AdjointEquivalence.trans e f').hom ◁ (whiskerRightIso β.invIso e.inv).hom =
      (AdjointEquivalence.trans e f').unit.hom := by
  simp only [AdjointEquivalence.trans, bicategoricalIsoComp, Iso.trans_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.refl_hom, BicategoricalCoherence.assoc_iso]
  rw [← β.unit_comp]
  bicategory

/-- 2-morphisms whiskered on the left carry the counit to the counit. -/
lemma whiskerLeft_counit_comp (e : a ≌ b) {f f' : b ≌ c} (β : EquivalenceIso f f') :
    (whiskerRightIso β.invIso e.inv).hom ▷ (AdjointEquivalence.trans e f).hom ≫
        (AdjointEquivalence.trans e f').inv ◁ (whiskerLeftIso e.hom β.homIso).hom ≫
        (AdjointEquivalence.trans e f').counit.hom =
      (AdjointEquivalence.trans e f).counit.hom := by
  simp only [AdjointEquivalence.trans, bicategoricalIsoComp, Iso.trans_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.refl_hom, BicategoricalCoherence.assoc_iso]
  rw [← β.counit_comp]
  calc
    _ = 𝟙 _ ⊗≫ β.invIso.hom ▷ e.inv ▷ e.hom ▷ f.hom ⊗≫
        f'.inv ◁ ((e.inv ≫ e.hom) ◁ β.homIso.hom ≫ e.counit.hom ▷ f'.hom) ⊗≫
          f'.counit.hom := by bicategory
    _ = 𝟙 _ ⊗≫ (β.invIso.hom ▷ (e.inv ≫ e.hom) ≫ f'.inv ◁ e.counit.hom) ▷ f.hom ⊗≫
        f'.inv ◁ β.homIso.hom ⊗≫ f'.counit.hom := by
      rw [whisker_exchange]
      bicategory
    _ = _ := by
      rw [← whisker_exchange]
      bicategory

/-- Whiskering with an adjoint equivalence on the left. -/
@[simps]
def whiskerLeft (e : a ≌ b) {f f' : b ≌ c} (β : EquivalenceIso f f') :
    EquivalenceIso (AdjointEquivalence.trans e f) (AdjointEquivalence.trans e f') where
  homIso := whiskerLeftIso e.hom β.homIso
  invIso := whiskerRightIso β.invIso e.inv
  unit_comp := whiskerLeft_unit_comp e β
  counit_comp := whiskerLeft_counit_comp e β

/-- 2-morphisms whiskered on the right carry the unit to the unit. -/
lemma whiskerRight_unit_comp {e e' : a ≌ b} (α : EquivalenceIso e e') (f : b ≌ c) :
    (AdjointEquivalence.trans e f).unit.hom ≫
        (whiskerRightIso α.homIso f.hom).hom ▷ (AdjointEquivalence.trans e f).inv ≫
        (AdjointEquivalence.trans e' f).hom ◁ (whiskerLeftIso f.inv α.invIso).hom =
      (AdjointEquivalence.trans e' f).unit.hom := by
  simp only [AdjointEquivalence.trans, bicategoricalIsoComp, Iso.trans_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.refl_hom, BicategoricalCoherence.assoc_iso]
  rw [← α.unit_comp]
  calc
    _ = e.unit.hom ⊗≫ (e.hom ◁ f.unit.hom ≫ α.homIso.hom ▷ (f.hom ≫ f.inv)) ▷ e.inv ⊗≫
        e'.hom ◁ f.hom ◁ f.inv ◁ α.invIso.hom ⊗≫ 𝟙 _ := by bicategory
    _ = e.unit.hom ⊗≫ α.homIso.hom ▷ e.inv ⊗≫
        e'.hom ◁ (f.unit.hom ▷ e.inv ≫ (f.hom ≫ f.inv) ◁ α.invIso.hom) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      bicategory
    _ = _ := by
      rw [← whisker_exchange]
      bicategory

/-- 2-morphisms whiskered on the right carry the counit to the counit. -/
lemma whiskerRight_counit_comp {e e' : a ≌ b} (α : EquivalenceIso e e') (f : b ≌ c) :
    (whiskerLeftIso f.inv α.invIso).hom ▷ (AdjointEquivalence.trans e f).hom ≫
        (AdjointEquivalence.trans e' f).inv ◁ (whiskerRightIso α.homIso f.hom).hom ≫
        (AdjointEquivalence.trans e' f).counit.hom =
      (AdjointEquivalence.trans e f).counit.hom := by
  simp only [AdjointEquivalence.trans, bicategoricalIsoComp, Iso.trans_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.refl_hom, BicategoricalCoherence.assoc_iso]
  rw [← α.counit_comp]
  bicategory

/-- Whiskering with an adjoint equivalence on the right. -/
@[simps]
def whiskerRight {e e' : a ≌ b} (α : EquivalenceIso e e') (f : b ≌ c) :
    EquivalenceIso (AdjointEquivalence.trans e f) (AdjointEquivalence.trans e' f) where
  homIso := whiskerRightIso α.homIso f.hom
  invIso := whiskerLeftIso f.inv α.invIso
  unit_comp := whiskerRight_unit_comp α f
  counit_comp := whiskerRight_counit_comp α f

end EquivalenceIso

end Canon
