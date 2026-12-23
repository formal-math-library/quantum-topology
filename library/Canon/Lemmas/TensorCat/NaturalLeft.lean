/-
A tensorator that is natural in the second variable is natural in the first, as soon as it is so
along the braidings of generating objects and these braidings are preserved.
-/
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Naturality of a tensorator in the first variable, from generators

Let `F` be a functor between braided monoidal categories with comparison isomorphisms
`μ X Y : F X ⊗ F Y ≅ F (X ⊗ Y)` that are natural in the second variable and compatible with the
associators and the unitors. In a braided category a morphism whiskered on the right is the
morphism whiskered on the left between two braidings, so `μ` is natural in the first variable
as soon as `F` preserves the braidings. This file proves it from the braidings of generating
objects: `TensorCat.natural_left_of_generators`.
-/

open CategoryTheory MonoidalCategory

universe v₁ v₂ u₁ u₂

namespace TensorCat

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

section

variable (F : C ⥤ D) (ε : 𝟙_ D ≅ F.obj (𝟙_ C))
  (μ : ∀ X Y : C, F.obj X ⊗ F.obj Y ≅ F.obj (X ⊗ Y))
  (hright : ∀ {X Y : C} (X' : C) (f : X ⟶ Y),
    F.obj X' ◁ F.map f ≫ (μ X' Y).hom = (μ X' X).hom ≫ F.map (X' ◁ f))
  (hassoc : ∀ X Y Z : C,
    (μ X Y).hom ▷ F.obj Z ≫ (μ (X ⊗ Y) Z).hom ≫ F.map (α_ X Y Z).hom =
      (α_ (F.obj X) (F.obj Y) (F.obj Z)).hom ≫ F.obj X ◁ (μ Y Z).hom ≫ (μ X (Y ⊗ Z)).hom)
  (hleft : ∀ X : C,
    (λ_ (F.obj X)).hom = ε.hom ▷ F.obj X ≫ (μ (𝟙_ C) X).hom ≫ F.map (λ_ X).hom)
  (hrightUnit : ∀ X : C,
    (ρ_ (F.obj X)).hom = F.obj X ◁ ε.hom ≫ (μ X (𝟙_ C)).hom ≫ F.map (ρ_ X).hom)

include hassoc in
/-- The image of an associator, between the comparison isomorphisms. -/
theorem map_associator_of_tensorator (X Y Z : C) :
    F.map (α_ X Y Z).hom = (μ (X ⊗ Y) Z).inv ≫ (μ X Y).inv ▷ F.obj Z ≫
      (α_ (F.obj X) (F.obj Y) (F.obj Z)).hom ≫ F.obj X ◁ (μ Y Z).hom ≫ (μ X (Y ⊗ Z)).hom := by
  rw [← hassoc X Y Z]
  simp

include hassoc in
/-- The image of the inverse of an associator, between the comparison isomorphisms. -/
theorem map_associator_inv_of_tensorator (X Y Z : C) :
    F.map (α_ X Y Z).inv = (μ X (Y ⊗ Z)).inv ≫ F.obj X ◁ (μ Y Z).inv ≫
      (α_ (F.obj X) (F.obj Y) (F.obj Z)).inv ≫ (μ X Y).hom ▷ F.obj Z ≫ (μ (X ⊗ Y) Z).hom := by
  rw [← cancel_mono (F.map (α_ X Y Z).hom), ← F.map_comp, Iso.inv_hom_id, F.map_id,
    map_associator_of_tensorator F μ hassoc]
  simp

include hleft in
/-- The image of a left unitor, after the comparison isomorphism. -/
theorem tensorator_comp_map_leftUnitor (X : C) :
    (μ (𝟙_ C) X).hom ≫ F.map (λ_ X).hom = ε.inv ▷ F.obj X ≫ (λ_ (F.obj X)).hom := by
  rw [hleft X]
  simp

include hrightUnit in
/-- The image of the inverse of a right unitor, before the comparison isomorphism. -/
theorem map_rightUnitor_inv_of_tensorator (X : C) :
    F.map (ρ_ X).inv = (ρ_ (F.obj X)).inv ≫ F.obj X ◁ ε.hom ≫ (μ X (𝟙_ C)).hom := by
  rw [← cancel_mono (F.map (ρ_ X).hom), ← F.map_comp, Iso.inv_hom_id, F.map_id]
  simp only [Category.assoc]
  rw [← hrightUnit X, Iso.inv_hom_id]

include hrightUnit in
/-- The image of a right unitor, after the comparison isomorphism. -/
theorem tensorator_comp_map_rightUnitor (X : C) :
    (μ X (𝟙_ C)).hom ≫ F.map (ρ_ X).hom = F.obj X ◁ ε.inv ≫ (ρ_ (F.obj X)).hom := by
  rw [hrightUnit X]
  simp

/-! ### Naturality in the first variable at an object -/

include hrightUnit in
/-- The comparison isomorphisms are natural in the first variable at the unit object. -/
theorem tensorator_natural_left_unit {A B : C} (f : A ⟶ B) :
    F.map f ▷ F.obj (𝟙_ C) ≫ (μ B (𝟙_ C)).hom = (μ A (𝟙_ C)).hom ≫ F.map (f ▷ 𝟙_ C) := by
  rw [whiskerRight_id, F.map_comp, F.map_comp,
    reassoc_of% (tensorator_comp_map_rightUnitor F ε μ hrightUnit A),
    map_rightUnitor_inv_of_tensorator F ε μ hrightUnit B, ← rightUnitor_naturality_assoc,
    Iso.hom_inv_id_assoc, whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]

include hassoc in
/-- If the comparison isomorphisms are natural in the first variable at `P` and at `X`, they
are so at `P ⊗ X`. -/
theorem tensorator_natural_left_tensor {P X : C}
    (hP : ∀ {A B : C} (f : A ⟶ B),
      F.map f ▷ F.obj P ≫ (μ B P).hom = (μ A P).hom ≫ F.map (f ▷ P))
    (hX : ∀ {A B : C} (f : A ⟶ B),
      F.map f ▷ F.obj X ≫ (μ B X).hom = (μ A X).hom ≫ F.map (f ▷ X))
    {A B : C} (f : A ⟶ B) :
    F.map f ▷ F.obj (P ⊗ X) ≫ (μ B (P ⊗ X)).hom = (μ A (P ⊗ X)).hom ≫ F.map (f ▷ (P ⊗ X)) := by
  have h1 : F.map (f ▷ P ▷ X) =
      (μ (A ⊗ P) X).inv ≫ F.map (f ▷ P) ▷ F.obj X ≫ (μ (B ⊗ P) X).hom := by
    rw [hX]
    simp
  have h2 : F.map (f ▷ P) = (μ A P).inv ≫ F.map f ▷ F.obj P ≫ (μ B P).hom := by
    rw [hP]
    simp
  rw [whiskerRight_tensor]
  simp only [Functor.map_comp, map_associator_of_tensorator F μ hassoc,
    map_associator_inv_of_tensorator F μ hassoc, h1, h2]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, comp_whiskerRight,
    hom_inv_whiskerRight_assoc]
  rw [← whiskerRight_tensor_assoc, whisker_exchange_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
    Category.id_comp]

include hright in
/-- If the comparison isomorphisms are natural in the first variable at `X₁`, they are so at
every object isomorphic to `X₁`. -/
theorem tensorator_natural_left_of_iso {X₁ X₂ : C} (i : X₁ ≅ X₂)
    (h : ∀ {A B : C} (f : A ⟶ B),
      F.map f ▷ F.obj X₁ ≫ (μ B X₁).hom = (μ A X₁).hom ≫ F.map (f ▷ X₁))
    {A B : C} (f : A ⟶ B) :
    F.map f ▷ F.obj X₂ ≫ (μ B X₂).hom = (μ A X₂).hom ≫ F.map (f ▷ X₂) := by
  have e : f ▷ X₂ = A ◁ i.inv ≫ f ▷ X₁ ≫ B ◁ i.hom := by
    rw [whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id,
      MonoidalCategory.whiskerLeft_id, Category.comp_id]
  rw [e, F.map_comp, F.map_comp, ← reassoc_of% (hright A i.inv), ← reassoc_of% (h f), ← hright,
    whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, ← F.map_comp,
    Iso.inv_hom_id, F.map_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]

variable [BraidedCategory C] [BraidedCategory D]

/-! ### Preservation of the braiding with an object -/

include hleft hrightUnit in
/-- The braiding of the unit object with an object is preserved. -/
theorem tensorator_braiding_unit (P : C) :
    (μ (𝟙_ C) P).hom ≫ F.map (β_ (𝟙_ C) P).hom =
      (β_ (F.obj (𝟙_ C)) (F.obj P)).hom ≫ (μ P (𝟙_ C)).hom := by
  have e : (β_ (F.obj (𝟙_ C)) (F.obj P)).hom =
      ε.inv ▷ F.obj P ≫ (β_ (𝟙_ D) (F.obj P)).hom ≫ F.obj P ◁ ε.hom := by
    rw [BraidedCategory.braiding_naturality_left_assoc]
    simp
  rw [e, braiding_tensorUnit_left, braiding_tensorUnit_left, F.map_comp,
    reassoc_of% (tensorator_comp_map_leftUnitor F ε μ hleft P),
    map_rightUnitor_inv_of_tensorator F ε μ hrightUnit P]
  simp

include hright hassoc in
/-- If the braidings of `Q` and of `B` with `P` are preserved and the comparison isomorphisms
are natural in the first variable along the braiding of `Q` with `P`, then the braiding of
`Q ⊗ B` with `P` is preserved. -/
theorem tensorator_braiding_tensor {Q B P : C}
    (hQ : (μ Q P).hom ≫ F.map (β_ Q P).hom = (β_ (F.obj Q) (F.obj P)).hom ≫ (μ P Q).hom)
    (hB : (μ B P).hom ≫ F.map (β_ B P).hom = (β_ (F.obj B) (F.obj P)).hom ≫ (μ P B).hom)
    (hnat : F.map (β_ Q P).hom ▷ F.obj B ≫ (μ (P ⊗ Q) B).hom =
      (μ (Q ⊗ P) B).hom ≫ F.map ((β_ Q P).hom ▷ B)) :
    (μ (Q ⊗ B) P).hom ≫ F.map (β_ (Q ⊗ B) P).hom =
      (β_ (F.obj (Q ⊗ B)) (F.obj P)).hom ≫ (μ P (Q ⊗ B)).hom := by
  have e : (β_ (F.obj (Q ⊗ B)) (F.obj P)).hom =
      (μ Q B).inv ▷ F.obj P ≫ (β_ (F.obj Q ⊗ F.obj B) (F.obj P)).hom ≫
        F.obj P ◁ (μ Q B).hom := by
    rw [BraidedCategory.braiding_naturality_left_assoc]
    simp
  have h1 : F.map (Q ◁ (β_ B P).hom) =
      (μ Q (B ⊗ P)).inv ≫ F.obj Q ◁ F.map (β_ B P).hom ≫ (μ Q (P ⊗ B)).hom := by
    rw [hright]
    simp
  have h2 : F.map ((β_ Q P).hom ▷ B) =
      (μ (Q ⊗ P) B).inv ≫ F.map (β_ Q P).hom ▷ F.obj B ≫ (μ (P ⊗ Q) B).hom := by
    rw [hnat]
    simp
  have h3 : F.map (β_ B P).hom = (μ B P).inv ≫ (β_ (F.obj B) (F.obj P)).hom ≫ (μ P B).hom := by
    rw [← hB]
    simp
  have h4 : F.map (β_ Q P).hom = (μ Q P).inv ≫ (β_ (F.obj Q) (F.obj P)).hom ≫ (μ P Q).hom := by
    rw [← hQ]
    simp
  rw [e, BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_left_hom]
  simp only [Functor.map_comp, map_associator_of_tensorator F μ hassoc,
    map_associator_inv_of_tensorator F μ hassoc, h1, h2, h3, h4]
  simp

include hright in
/-- If the braiding of `A₁` with `P` is preserved and the comparison isomorphisms are natural
in the first variable along the inverse of an isomorphism `A₁ ≅ A₂`, then the braiding of `A₂`
with `P` is preserved. -/
theorem tensorator_braiding_of_iso {A₁ A₂ P : C} (i : A₁ ≅ A₂)
    (h : (μ A₁ P).hom ≫ F.map (β_ A₁ P).hom = (β_ (F.obj A₁) (F.obj P)).hom ≫ (μ P A₁).hom)
    (hnat : F.map i.inv ▷ F.obj P ≫ (μ A₁ P).hom = (μ A₂ P).hom ≫ F.map (i.inv ▷ P)) :
    (μ A₂ P).hom ≫ F.map (β_ A₂ P).hom =
      (β_ (F.obj A₂) (F.obj P)).hom ≫ (μ P A₂).hom := by
  have e : (β_ A₂ P).hom = i.inv ▷ P ≫ (β_ A₁ P).hom ≫ P ◁ i.hom := by
    rw [BraidedCategory.braiding_naturality_left_assoc, ← MonoidalCategory.whiskerLeft_comp,
      Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, Category.comp_id]
  rw [e, F.map_comp, F.map_comp, ← reassoc_of% hnat, reassoc_of% h, ← hright,
    ← BraidedCategory.braiding_naturality_left_assoc, ← comp_whiskerRight_assoc,
    ← F.map_comp, Iso.inv_hom_id, F.map_id, id_whiskerRight, Category.id_comp]

include hright in
/-- If the braidings of `A` and of `B` with `P` are preserved, the comparison isomorphisms are
natural in the first variable at `P` along every morphism from `A` to `B`. -/
theorem tensorator_natural_left_of_braiding {A B P : C} (f : A ⟶ B)
    (hA : (μ A P).hom ≫ F.map (β_ A P).hom = (β_ (F.obj A) (F.obj P)).hom ≫ (μ P A).hom)
    (hB : (μ B P).hom ≫ F.map (β_ B P).hom = (β_ (F.obj B) (F.obj P)).hom ≫ (μ P B).hom) :
    F.map f ▷ F.obj P ≫ (μ B P).hom = (μ A P).hom ≫ F.map (f ▷ P) := by
  rw [← cancel_mono (F.map (β_ B P).hom), Category.assoc, Category.assoc, hB, ← F.map_comp,
    BraidedCategory.braiding_naturality_left, F.map_comp, reassoc_of% hA, ← hright,
    BraidedCategory.braiding_naturality_left_assoc]

include hright hassoc hleft hrightUnit in
/-- **Naturality of a tensorator in the first variable, from generators.** Let `F` be a functor
between braided monoidal categories with isomorphisms `μ X Y : F X ⊗ F Y ≅ F (X ⊗ Y)` that are
natural in the second variable and compatible with the associators and with the unitors (for a
unit isomorphism `ε`). Let `S` be a class of objects and `J` a class of morphisms along which
`μ` is natural in the first variable, such that every object is obtained from the unit object
by tensoring with objects of `S` on the left and by isomorphisms of `J`, and such that the
braidings of two objects of `S` belong to `J` and are preserved by `F`. Then `μ` is natural in
the first variable along every morphism. -/
theorem natural_left_of_generators
    (S : C → Prop) (J : ∀ {A B : C}, (A ⟶ B) → Prop)
    (hJ : ∀ {A B : C} (f : A ⟶ B), J f → ∀ X : C,
      F.map f ▷ F.obj X ≫ (μ B X).hom = (μ A X).hom ≫ F.map (f ▷ X))
    (hgen : ∀ motive : C → Prop, motive (𝟙_ C) →
      (∀ P B : C, S P → motive B → motive (P ⊗ B)) →
      (∀ (A B : C) (i : A ≅ B), J i.hom → J i.inv → motive A → motive B) → ∀ A : C, motive A)
    (hβJ : ∀ P Q : C, S P → S Q → J (β_ P Q).hom)
    (hβ : ∀ P Q : C, S P → S Q →
      (μ P Q).hom ≫ F.map (β_ P Q).hom = (β_ (F.obj P) (F.obj Q)).hom ≫ (μ Q P).hom)
    {A B : C} (f : A ⟶ B) (X : C) :
    F.map f ▷ F.obj X ≫ (μ B X).hom = (μ A X).hom ≫ F.map (f ▷ X) := by
  -- the braiding of every object with a generator is preserved
  have hbr : ∀ P : C, S P → ∀ A : C,
      (μ A P).hom ≫ F.map (β_ A P).hom = (β_ (F.obj A) (F.obj P)).hom ≫ (μ P A).hom := by
    intro P hP
    refine hgen _ (tensorator_braiding_unit F ε μ hleft hrightUnit P) ?_ ?_
    · intro Q B hQ ih
      exact tensorator_braiding_tensor F μ hright hassoc (hβ Q P hQ hP) ih
        (hJ _ (hβJ Q P hQ hP) B)
    · intro A₁ A₂ i _ hinv ih
      exact tensorator_braiding_of_iso F μ hright i ih (hJ _ hinv P)
  -- naturality in the first variable at every object
  have hnat : ∀ X : C, ∀ {A B : C} (f : A ⟶ B),
      F.map f ▷ F.obj X ≫ (μ B X).hom = (μ A X).hom ≫ F.map (f ▷ X) := by
    refine hgen _ (fun f => tensorator_natural_left_unit F ε μ hrightUnit f) ?_ ?_
    · intro P X hP ih A B f
      exact tensorator_natural_left_tensor F μ hassoc
        (fun g => tensorator_natural_left_of_braiding F μ hright g (hbr P hP _) (hbr P hP _))
        ih f
    · intro X₁ X₂ i _ _ ih A B f
      exact tensorator_natural_left_of_iso F μ hright i ih f
  exact hnat X f

end

end TensorCat
