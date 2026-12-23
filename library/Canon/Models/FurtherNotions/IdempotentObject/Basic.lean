/-
Objects of a bicategory with an idempotent endomorphism of the identity.
-/
import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

/-!
# Objects with idempotents

The objects of the bicategory `IdempotentObject B` are the objects of a bicategory `B` with an
idempotent endomorphism of the identity, its 1-morphisms are those of `B` that intertwine the
idempotents, and its 2-morphisms are all those of `B`.  When `B` consists of the finite semisimple
categories, an idempotent cuts a category into a part on which it is the identity and one on which
it is zero, so that these are the categories graded by two elements.

## Main definitions

* `CategoryTheory.Bicategory.IdempotentObject.actLeft`, `actRight`: the endomorphisms of a
  1-morphism given by endomorphisms of the identities of its source and target.
* `CategoryTheory.Bicategory.IdempotentObject`: the bicategory.
* `CategoryTheory.Bicategory.IdempotentObject.mapEnd`: the image of an endomorphism of an identity
  under a homomorphism of bicategories.
-/

universe w v u w₁ v₁ u₁

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace CategoryTheory.Bicategory

variable (B : Type u) [Bicategory.{w, v} B]

/-- An object with an idempotent endomorphism of its identity. -/
structure IdempotentObject where
  /-- The object. -/
  obj : B
  /-- The endomorphism. -/
  idem : 𝟙 obj ⟶ 𝟙 obj
  idem_comp : idem ≫ idem = idem

variable {B}

namespace IdempotentObject

/-- The endomorphism of `f` given by an endomorphism of the identity of its source. -/
def actLeft {a b : B} (e : 𝟙 a ⟶ 𝟙 a) (f : a ⟶ b) : f ⟶ f := (λ_ f).inv ≫ e ▷ f ≫ (λ_ f).hom

/-- The endomorphism of `f` given by an endomorphism of the identity of its target. -/
def actRight {a b : B} (f : a ⟶ b) (e : 𝟙 b ⟶ 𝟙 b) : f ⟶ f := (ρ_ f).inv ≫ f ◁ e ≫ (ρ_ f).hom

variable {a b c : B}

theorem actLeft_naturality (e : 𝟙 a ⟶ 𝟙 a) {f g : a ⟶ b} (η : f ⟶ g) :
    actLeft e f ≫ η = η ≫ actLeft e g := by
  rw [actLeft, Category.assoc, Category.assoc, ← leftUnitor_naturality,
    ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc, actLeft]

theorem actRight_naturality (e : 𝟙 b ⟶ 𝟙 b) {f g : a ⟶ b} (η : f ⟶ g) :
    actRight f e ≫ η = η ≫ actRight g e := by
  rw [actRight, Category.assoc, Category.assoc, ← rightUnitor_naturality,
    whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc, actRight]

theorem actLeft_comp (e : 𝟙 a ⟶ 𝟙 a) (f : a ⟶ b) (g : b ⟶ c) :
    actLeft e (f ≫ g) = actLeft e f ▷ g := by
  simp [actLeft]

theorem actRight_comp (f : a ⟶ b) (g : b ⟶ c) (e : 𝟙 c ⟶ 𝟙 c) :
    actRight (f ≫ g) e = f ◁ actRight g e := by
  simp [actRight]

theorem actRight_whiskerRight (f : a ⟶ b) (e : 𝟙 b ⟶ 𝟙 b) (g : b ⟶ c) :
    actRight f e ▷ g = f ◁ actLeft e g := by
  simp [actRight, actLeft]

theorem actLeft_id (e : 𝟙 a ⟶ 𝟙 a) : actLeft e (𝟙 a) = e := by
  simp [actLeft, unitors_equal, unitors_inv_equal]

theorem actRight_id (e : 𝟙 a ⟶ 𝟙 a) : actRight (𝟙 a) e = e := by
  simp [actRight, ← unitors_equal, ← unitors_inv_equal]

theorem one_actLeft (f : a ⟶ b) : actLeft (𝟙 (𝟙 a)) f = 𝟙 f := by simp [actLeft]

theorem actRight_one (f : a ⟶ b) : actRight f (𝟙 (𝟙 b)) = 𝟙 f := by simp [actRight]

theorem comp_actLeft (e e' : 𝟙 a ⟶ 𝟙 a) (f : a ⟶ b) :
    actLeft (e ≫ e') f = actLeft e f ≫ actLeft e' f := by simp [actLeft]

theorem actRight_mul (f : a ⟶ b) (e e' : 𝟙 b ⟶ 𝟙 b) :
    actRight f (e ≫ e') = actRight f e ≫ actRight f e' := by simp [actRight]

instance : CategoryStruct (IdempotentObject B) where
  Hom X Y := {f : X.obj ⟶ Y.obj // actLeft X.idem f = actRight f Y.idem}
  id X := ⟨𝟙 X.obj, (actLeft_id _).trans (actRight_id _).symm⟩
  comp f g := ⟨f.1 ≫ g.1, by rw [actLeft_comp, f.2, actRight_whiskerRight, g.2, actRight_comp]⟩

instance homCategory (X Y : IdempotentObject B) : Category (X ⟶ Y) where
  Hom f g := f.1 ⟶ g.1
  id f := 𝟙 f.1
  comp η θ := η ≫ θ

/-- An isomorphism of 1-morphisms that intertwine. -/
def isoMk {X Y : IdempotentObject B} {f g : X ⟶ Y} (e : f.1 ≅ g.1) : f ≅ g :=
  ⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩

instance : Bicategory (IdempotentObject B) where
  whiskerLeft f _ _ η := f.1 ◁ η
  whiskerRight η h := η ▷ h.1
  associator f g h := isoMk (α_ f.1 g.1 h.1)
  leftUnitor f := isoMk (λ_ f.1)
  rightUnitor f := isoMk (ρ_ f.1)
  whiskerLeft_id f g := Bicategory.whiskerLeft_id f.1 g.1
  whiskerLeft_comp f _ _ _ η θ := Bicategory.whiskerLeft_comp f.1 η θ
  id_whiskerLeft η := Bicategory.id_whiskerLeft η
  comp_whiskerLeft f g _ _ η := Bicategory.comp_whiskerLeft f.1 g.1 η
  id_whiskerRight f g := Bicategory.id_whiskerRight f.1 g.1
  comp_whiskerRight η θ i := Bicategory.comp_whiskerRight η θ i.1
  whiskerRight_id η := Bicategory.whiskerRight_id η
  whiskerRight_comp η g h := Bicategory.whiskerRight_comp η g.1 h.1
  whisker_assoc f _ _ η h := Bicategory.whisker_assoc f.1 η h.1
  whisker_exchange η θ := Bicategory.whisker_exchange η θ
  pentagon f g h i := Bicategory.pentagon f.1 g.1 h.1 i.1
  triangle f g := Bicategory.triangle f.1 g.1

section Pseudofunctor

variable {C : Type u₁} [Bicategory.{w₁, v₁} C]

/-- The image of an endomorphism of an identity under a homomorphism of bicategories. -/
def mapEnd (F : B ⥤ᵖ C) (e : 𝟙 a ⟶ 𝟙 a) : 𝟙 (F.obj a) ⟶ 𝟙 (F.obj a) :=
  (F.mapId a).inv ≫ F.map₂ e ≫ (F.mapId a).hom

theorem map₂_actLeft (F : B ⥤ᵖ C) (e : 𝟙 a ⟶ 𝟙 a) (f : a ⟶ b) :
    F.map₂ (actLeft e f) = actLeft (mapEnd F e) (F.map f) := by
  have h : F.map₂ (λ_ f).inv ≫ (F.mapComp (𝟙 a) f).hom =
      (λ_ (F.map f)).inv ≫ (F.mapId a).inv ▷ F.map f := by
    rw [F.mapComp_id_left_hom, ← F.map₂_comp_assoc, Iso.inv_hom_id, F.map₂_id, Category.id_comp]
  simp [actLeft, mapEnd, reassoc_of% h]

theorem map₂_actRight (F : B ⥤ᵖ C) (f : a ⟶ b) (e : 𝟙 b ⟶ 𝟙 b) :
    F.map₂ (actRight f e) = actRight (F.map f) (mapEnd F e) := by
  have h : F.map₂ (ρ_ f).inv ≫ (F.mapComp f (𝟙 b)).hom =
      (ρ_ (F.map f)).inv ≫ F.map f ◁ (F.mapId b).inv := by
    rw [F.mapComp_id_right_hom, ← F.map₂_comp_assoc, Iso.inv_hom_id, F.map₂_id, Category.id_comp]
  simp [actRight, mapEnd, reassoc_of% h]

theorem mapEnd_mul (F : B ⥤ᵖ C) (e e' : 𝟙 a ⟶ 𝟙 a) :
    mapEnd F (e ≫ e') = mapEnd F e ≫ mapEnd F e' := by
  simp [mapEnd]

theorem mapEnd_comp {D : Type*} [Bicategory D] (F : B ⥤ᵖ C) (G : C ⥤ᵖ D) (e : 𝟙 a ⟶ 𝟙 a) :
    mapEnd (F.comp G) e = mapEnd G (mapEnd F e) := by
  change (G.map₂Iso (F.mapId a) ≪≫ G.mapId (F.obj a)).inv ≫ G.map₂ (F.map₂ e) ≫
    (G.map₂Iso (F.mapId a) ≪≫ G.mapId (F.obj a)).hom = _
  simp [mapEnd]

theorem mapEnd_id (e : 𝟙 a ⟶ 𝟙 a) : mapEnd (Pseudofunctor.id B) e = e :=
  (Category.id_comp _).trans (Category.comp_id e)

/-- A transformation intertwines the images of an endomorphism of an identity. -/
theorem actLeft_mapEnd_app {F G : B ⥤ᵖ C} (θ : F ⟶ G) (e : 𝟙 a ⟶ 𝟙 a) :
    actLeft (mapEnd F e) (θ.app a) = actRight (θ.app a) (mapEnd G e) := by
  have h := θ.naturality_id a
  have h' := θ.naturality_naturality e
  have k : (F.mapId a).inv ▷ θ.app a ≫ (θ.naturality (𝟙 a)).hom =
      (λ_ (θ.app a)).hom ≫ (ρ_ (θ.app a)).inv ≫ θ.app a ◁ (G.mapId a).inv := by
    rw [← cancel_mono (θ.app a ◁ (G.mapId a).hom)]
    simp [h]
  simp only [actLeft, actRight, mapEnd, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [Iso.inv_comp_eq, ← cancel_mono (ρ_ (θ.app a)).inv]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [← h, reassoc_of% h', reassoc_of% k]

end Pseudofunctor

end IdempotentObject

end CategoryTheory.Bicategory
