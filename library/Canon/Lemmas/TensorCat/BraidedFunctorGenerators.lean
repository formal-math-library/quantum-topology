/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/CategoryTheory/Monoidal/Braided/Basic.lean
  Copyright (c) 2020 Kim Morrison. Authors: Kim Morrison
-/
/-
A monoidal functor between braided monoidal categories preserves the braiding and the twist as
soon as it does so on generating objects.
-/
import Canon.Lemmas.Pivotal.Ribbon

/-!
# Preservation of the braiding and of the twist on generating objects

Let `F` be a monoidal functor between braided monoidal categories. The pairs of objects at which
`F` preserves the braiding are closed under isomorphism, contain the pairs with a unit object,
and are closed under the tensor product in each variable. Likewise the objects at which `F`
preserves a twist are closed under isomorphism, contain the unit object, and are closed under
those tensor products at which `F` preserves the braiding.

## Main results

* `TensorCat.braidedAt_of_iso`, `TensorCat.braidedAt_unit_left`,
  `TensorCat.braidedAt_unit_right`, `TensorCat.braidedAt_tensor_left`,
  `TensorCat.braidedAt_tensor_right`: the closure properties for the braiding.
* `TensorCat.map_twist_of_iso`, `TensorCat.map_twist_unit`, `TensorCat.map_twist_tensor`: the
  closure properties for the twist.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

universe v₁ u₁ v₂ u₂

namespace TensorCat

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]
  (F : C ⥤ D) [F.Monoidal]

/-- Where a monoidal functor preserves the braiding, the image of the braiding is the braiding
of the images between the comparison isomorphisms. -/
theorem map_braiding_of_braidedAt {X Y : C}
    (h : μ F X Y ≫ F.map (β_ X Y).hom = (β_ (F.obj X) (F.obj Y)).hom ≫ μ F Y X) :
    F.map (β_ X Y).hom = δ F X Y ≫ (β_ (F.obj X) (F.obj Y)).hom ≫ μ F Y X := by
  rw [← h, δ_μ_assoc]

/-- A monoidal functor that preserves the braidings of `X` and of `Y` with `Z` preserves the
braiding of `X ⊗ Y` with `Z`. -/
theorem braidedAt_tensor_left {X Y Z : C}
    (hX : μ F X Z ≫ F.map (β_ X Z).hom = (β_ (F.obj X) (F.obj Z)).hom ≫ μ F Z X)
    (hY : μ F Y Z ≫ F.map (β_ Y Z).hom = (β_ (F.obj Y) (F.obj Z)).hom ≫ μ F Z Y) :
    μ F (X ⊗ Y) Z ≫ F.map (β_ (X ⊗ Y) Z).hom =
      (β_ (F.obj (X ⊗ Y)) (F.obj Z)).hom ≫ μ F Z (X ⊗ Y) := by
  have e : (β_ (F.obj (X ⊗ Y)) (F.obj Z)).hom =
      δ F X Y ▷ F.obj Z ≫ (β_ (F.obj X ⊗ F.obj Y) (F.obj Z)).hom ≫ F.obj Z ◁ μ F X Y := by
    rw [BraidedCategory.braiding_naturality_left_assoc]
    simp
  have aux : μ F (X ⊗ Y) Z ≫ F.map (α_ X Y Z).hom ≫ δ F X (Y ⊗ Z) ≫ F.obj X ◁ δ F Y Z =
      δ F X Y ▷ F.obj Z ≫ (α_ (F.obj X) (F.obj Y) (F.obj Z)).hom := by
    rw [map_associator]
    simp only [Category.assoc, μ_δ_assoc, whiskerLeft_μ_δ, Category.comp_id]
  rw [e, BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_left_hom]
  simp only [Functor.map_comp, map_associator_inv, map_whiskerLeft,
    map_whiskerRight, map_braiding_of_braidedAt F hX, map_braiding_of_braidedAt F hY]
  simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, μ_δ_assoc,
    whiskerLeft_μ_δ_assoc, whiskerRight_μ_δ_assoc, reassoc_of% aux]
  simp

/-- A monoidal functor that preserves the braidings of `X` with `Y` and with `Z` preserves the
braiding of `X` with `Y ⊗ Z`. -/
theorem braidedAt_tensor_right {X Y Z : C}
    (hY : μ F X Y ≫ F.map (β_ X Y).hom = (β_ (F.obj X) (F.obj Y)).hom ≫ μ F Y X)
    (hZ : μ F X Z ≫ F.map (β_ X Z).hom = (β_ (F.obj X) (F.obj Z)).hom ≫ μ F Z X) :
    μ F X (Y ⊗ Z) ≫ F.map (β_ X (Y ⊗ Z)).hom =
      (β_ (F.obj X) (F.obj (Y ⊗ Z))).hom ≫ μ F (Y ⊗ Z) X := by
  have e : (β_ (F.obj X) (F.obj (Y ⊗ Z))).hom =
      F.obj X ◁ δ F Y Z ≫ (β_ (F.obj X) (F.obj Y ⊗ F.obj Z)).hom ≫ μ F Y Z ▷ F.obj X := by
    rw [BraidedCategory.braiding_naturality_right_assoc]
    simp
  have aux : μ F X (Y ⊗ Z) ≫ F.map (α_ X Y Z).inv ≫ δ F (X ⊗ Y) Z ≫ δ F X Y ▷ F.obj Z =
      F.obj X ◁ δ F Y Z ≫ (α_ (F.obj X) (F.obj Y) (F.obj Z)).inv := by
    rw [map_associator_inv]
    simp only [Category.assoc, μ_δ_assoc, whiskerRight_μ_δ, Category.comp_id]
  rw [e, BraidedCategory.braiding_tensor_right_hom, BraidedCategory.braiding_tensor_right_hom]
  simp only [Functor.map_comp, map_associator, map_whiskerLeft,
    map_whiskerRight, map_braiding_of_braidedAt F hY, map_braiding_of_braidedAt F hZ]
  simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, μ_δ_assoc,
    whiskerLeft_μ_δ_assoc, whiskerRight_μ_δ_assoc, reassoc_of% aux]
  simp

/-- A monoidal functor preserves the braiding of the unit object with every object. -/
theorem braidedAt_unit_left (Y : C) :
    μ F (𝟙_ C) Y ≫ F.map (β_ (𝟙_ C) Y).hom =
      (β_ (F.obj (𝟙_ C)) (F.obj Y)).hom ≫ μ F Y (𝟙_ C) := by
  have e : (β_ (F.obj (𝟙_ C)) (F.obj Y)).hom =
      η F ▷ F.obj Y ≫ (β_ (𝟙_ D) (F.obj Y)).hom ≫ F.obj Y ◁ ε F := by
    rw [BraidedCategory.braiding_naturality_left_assoc]
    simp
  rw [e, braiding_tensorUnit_left, braiding_tensorUnit_left,
    Functor.map_comp, map_leftUnitor, map_rightUnitor_inv]
  simp only [Category.assoc, μ_δ_assoc]

/-- A monoidal functor preserves the braiding of every object with the unit object. -/
theorem braidedAt_unit_right (X : C) :
    μ F X (𝟙_ C) ≫ F.map (β_ X (𝟙_ C)).hom =
      (β_ (F.obj X) (F.obj (𝟙_ C))).hom ≫ μ F (𝟙_ C) X := by
  have e : (β_ (F.obj X) (F.obj (𝟙_ C))).hom =
      F.obj X ◁ η F ≫ (β_ (F.obj X) (𝟙_ D)).hom ≫ ε F ▷ F.obj X := by
    rw [BraidedCategory.braiding_naturality_right_assoc]
    simp
  rw [e, braiding_tensorUnit_right, braiding_tensorUnit_right,
    Functor.map_comp, map_rightUnitor, map_leftUnitor_inv]
  simp only [Category.assoc, μ_δ_assoc]

/-- A monoidal functor that preserves the braiding of `X` with `Y` preserves the braiding of
every two objects isomorphic to them. -/
theorem braidedAt_of_iso {X X' Y Y' : C} (e : X ≅ X') (e' : Y ≅ Y')
    (h : μ F X Y ≫ F.map (β_ X Y).hom = (β_ (F.obj X) (F.obj Y)).hom ≫ μ F Y X) :
    μ F X' Y' ≫ F.map (β_ X' Y').hom = (β_ (F.obj X') (F.obj Y')).hom ≫ μ F Y' X' := by
  have h₁ : (β_ X' Y').hom = (e.inv ⊗ₘ e'.inv) ≫ (β_ X Y).hom ≫ (e'.hom ⊗ₘ e.hom) := by
    rw [BraidedCategory.braiding_naturality_assoc]
    simp [tensorHom_comp_tensorHom]
  have h₂ : (β_ (F.obj X') (F.obj Y')).hom =
      (F.map e.inv ⊗ₘ F.map e'.inv) ≫ (β_ (F.obj X) (F.obj Y)).hom ≫
        (F.map e'.hom ⊗ₘ F.map e.hom) := by
    rw [BraidedCategory.braiding_naturality_assoc]
    simp [tensorHom_comp_tensorHom, ← Functor.map_comp]
  rw [h₁, h₂, Functor.map_comp, Functor.map_comp, ← μ_natural_assoc, reassoc_of% h, ← μ_natural]
  simp only [Category.assoc]

variable {F} {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D}

omit [MonoidalCategory C] [BraidedCategory C] [MonoidalCategory D] [BraidedCategory D]
  [F.Monoidal] in
/-- A functor that carries the component of `θ` at `X` to the component of `θ'` does so at
every object isomorphic to `X`. -/
theorem map_twist_of_iso {X X' : C} (e : X ≅ X')
    (h : F.map (θ.hom.app X) = θ'.hom.app (F.obj X)) :
    F.map (θ.hom.app X') = θ'.hom.app (F.obj X') := by
  have h₁ : θ.hom.app X' = e.inv ≫ θ.hom.app X ≫ e.hom := by
    have := θ.hom.naturality e.hom
    simp only [Functor.id_obj, Functor.id_map] at this
    rw [← this, Iso.inv_hom_id_assoc]
  have h₂ : θ'.hom.app (F.obj X') = F.map e.inv ≫ θ'.hom.app (F.obj X) ≫ F.map e.hom := by
    have := θ'.hom.naturality (F.map e.hom)
    simp only [Functor.id_obj, Functor.id_map] at this
    rw [← this, ← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]
  rw [h₁, h₂, Functor.map_comp, Functor.map_comp, h]

/-- A monoidal functor carries the component of a twist at the unit object to the component of
a twist at its image. -/
theorem map_twist_unit (hθ : IsTwist θ) (hθ' : IsTwist θ') :
    F.map (θ.hom.app (𝟙_ C)) = θ'.hom.app (F.obj (𝟙_ C)) := by
  have h₂ : θ'.hom.app (F.obj (𝟙_ C)) = η F ≫ θ'.hom.app (𝟙_ D) ≫ ε F := by
    have := θ'.hom.naturality (ε F)
    simp only [Functor.id_obj, Functor.id_map] at this
    rw [← this, η_ε_assoc]
  rw [hθ.app_unit, h₂, hθ'.app_unit]
  simp

/-- A monoidal functor that carries the components of a twist `θ` at `X` and at `Y` to the
components of a twist `θ'`, and preserves the braidings of `X` with `Y` and of `Y` with `X`,
carries the component of `θ` at `X ⊗ Y` to the component of `θ'`. -/
theorem map_twist_tensor (hθ : IsTwist θ) (hθ' : IsTwist θ') {X Y : C}
    (hXY : μ F X Y ≫ F.map (β_ X Y).hom = (β_ (F.obj X) (F.obj Y)).hom ≫ μ F Y X)
    (hYX : μ F Y X ≫ F.map (β_ Y X).hom = (β_ (F.obj Y) (F.obj X)).hom ≫ μ F X Y)
    (hX : F.map (θ.hom.app X) = θ'.hom.app (F.obj X))
    (hY : F.map (θ.hom.app Y) = θ'.hom.app (F.obj Y)) :
    F.map (θ.hom.app (X ⊗ Y)) = θ'.hom.app (F.obj (X ⊗ Y)) := by
  have h₂ : θ'.hom.app (F.obj (X ⊗ Y)) = δ F X Y ≫ θ'.hom.app (F.obj X ⊗ F.obj Y) ≫ μ F X Y := by
    have := θ'.hom.naturality (μ F X Y)
    simp only [Functor.id_obj, Functor.id_map] at this
    rw [← this, δ_μ_assoc]
  rw [h₂, hθ X Y, hθ' (F.obj X) (F.obj Y), Functor.map_comp, Functor.map_comp,
    map_braiding_of_braidedAt F hXY, map_braiding_of_braidedAt F hYX, map_tensor, hX, hY]
  simp only [Category.assoc, μ_δ_assoc, Functor.id_obj]

end TensorCat
