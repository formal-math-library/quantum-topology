/-
The unit coherence of a monoidal functor need only be checked on the unit objects.
-/
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Unit coherence of monoidal functors

* `Published5.UnitalTensorator F`: coherent isomorphisms `F X ⊗ F Y ≅ F (X ⊗ Y)` and an isomorphism
  `𝟙 ≅ F 𝟙` that respects the multiplications `𝟙 ⊗ 𝟙 ≅ 𝟙`.
* `Published5.UnitalTensorator.coreMonoidal`: they make `F` a monoidal functor.
-/

namespace Published5

open CategoryTheory MonoidalCategory

variable {C D : Type*} [Category C] [MonoidalCategory C] [Category D] [MonoidalCategory D]

/-- Isomorphisms `F X ⊗ F Y ≅ F (X ⊗ Y)`, natural and coherent for the associators, and an
isomorphism `𝟙 ≅ F 𝟙` that respects the multiplications `𝟙 ⊗ 𝟙 ≅ 𝟙`. -/
structure UnitalTensorator (F : C ⥤ D) where
  /-- The isomorphism of the units. -/
  ε : 𝟙_ D ≅ F.obj (𝟙_ C)
  /-- The tensorator. -/
  μ (X Y : C) : F.obj X ⊗ F.obj Y ≅ F.obj (X ⊗ Y)
  /-- It is natural in the first object. -/
  μ_natural_left {X X' : C} (f : X ⟶ X') (Y : C) :
    F.map f ▷ F.obj Y ≫ (μ X' Y).hom = (μ X Y).hom ≫ F.map (f ▷ Y)
  /-- It is natural in the second object. -/
  μ_natural_right (X : C) {Y Y' : C} (f : Y ⟶ Y') :
    F.obj X ◁ F.map f ≫ (μ X Y').hom = (μ X Y).hom ≫ F.map (X ◁ f)
  /-- It is coherent for the associators. -/
  associativity (X Y Z : C) :
    (μ X Y).hom ▷ F.obj Z ≫ (μ (X ⊗ Y) Z).hom ≫ F.map (α_ X Y Z).hom =
      (α_ (F.obj X) (F.obj Y) (F.obj Z)).hom ≫ F.obj X ◁ (μ Y Z).hom ≫ (μ X (Y ⊗ Z)).hom
  /-- The isomorphism of the units respects their multiplications. -/
  unit : ε.hom ▷ 𝟙_ D ≫ F.obj (𝟙_ C) ◁ ε.hom ≫ (μ (𝟙_ C) (𝟙_ C)).hom ≫ F.map (λ_ (𝟙_ C)).hom =
    (λ_ (𝟙_ D)).hom ≫ ε.hom

namespace UnitalTensorator

variable {F : C ⥤ D} (t : UnitalTensorator F)

attribute [reassoc] μ_natural_left μ_natural_right associativity unit

/-- The map `𝟙 ⊗ F X ⟶ F X` that the unit of `C` induces. -/
def actLeft (X : C) : 𝟙_ D ⊗ F.obj X ≅ F.obj X :=
  whiskerRightIso t.ε (F.obj X) ≪≫ t.μ (𝟙_ C) X ≪≫ F.mapIso (λ_ X)

/-- The map `F X ⊗ 𝟙 ⟶ F X` that the unit of `C` induces. -/
def actRight (X : C) : F.obj X ⊗ 𝟙_ D ≅ F.obj X :=
  whiskerLeftIso (F.obj X) t.ε ≪≫ t.μ X (𝟙_ C) ≪≫ F.mapIso (ρ_ X)

theorem whiskerLeft_actLeft (X : C) :
    (α_ (𝟙_ D) (𝟙_ D) (F.obj X)).hom ≫ 𝟙_ D ◁ (t.actLeft X).hom ≫ (t.actLeft X).hom =
      (λ_ (𝟙_ D)).hom ▷ F.obj X ≫ (t.actLeft X).hom := by
  simp only [actLeft, Iso.trans_hom, whiskerRightIso_hom, Functor.mapIso_hom]
  rw [← comp_whiskerRight_assoc, ← t.unit]
  simp only [comp_whiskerRight, Category.assoc, whiskerLeft_comp]
  rw [t.μ_natural_left_assoc, unitors_equal, ← triangle, F.map_comp, Category.assoc,
    t.associativity_assoc, whisker_exchange_assoc, whisker_exchange_assoc, whisker_exchange_assoc,
    t.μ_natural_right_assoc, associator_naturality_middle_assoc,
    associator_naturality_left_assoc]

/-- The unit of `C` acts on the left as the unit of `D`. -/
theorem actLeft_eq (X : C) : (t.actLeft X).hom = (λ_ (F.obj X)).hom := by
  have h := t.whiskerLeft_actLeft X
  rw [← Category.assoc, cancel_mono, unitors_equal, ← triangle, cancel_epi, id_whiskerLeft, id_whiskerLeft,
    cancel_epi, cancel_mono] at h
  exact h

theorem whiskerRight_actRight (X : C) :
    (t.actRight X).hom ▷ 𝟙_ D ≫ (t.actRight X).hom =
      (α_ (F.obj X) (𝟙_ D) (𝟙_ D)).hom ≫ F.obj X ◁ (λ_ (𝟙_ D)).hom ≫ (t.actRight X).hom := by
  simp only [actRight, Iso.trans_hom, whiskerLeftIso_hom, Functor.mapIso_hom]
  rw [← whiskerLeft_comp_assoc, ← t.unit]
  simp only [comp_whiskerRight, Category.assoc, whiskerLeft_comp]
  rw [t.μ_natural_right_assoc, ← whisker_exchange_assoc, t.μ_natural_left_assoc, ← triangle,
    F.map_comp, Category.assoc, ← whisker_exchange_assoc, t.associativity_assoc,
    associator_naturality_right_assoc, associator_naturality_middle_assoc]

/-- The unit of `C` acts on the right as the unit of `D`. -/
theorem actRight_eq (X : C) : (t.actRight X).hom = (ρ_ (F.obj X)).hom := by
  have h := t.whiskerRight_actRight X
  rw [triangle_assoc, cancel_mono, whiskerRight_id, whiskerRight_id, cancel_epi, cancel_mono] at h
  exact h

/-- The monoidal functor that the tensorator and the isomorphism of the units define. -/
def coreMonoidal : F.CoreMonoidal where
  εIso := t.ε
  μIso := t.μ
  μIso_hom_natural_left := t.μ_natural_left
  μIso_hom_natural_right X f := t.μ_natural_right X f
  associativity := t.associativity
  left_unitality X := (t.actLeft_eq X).symm
  right_unitality X := (t.actRight_eq X).symm

end UnitalTensorator

end Published5
