import Canon.Other.Proofs.Lemmas.Category.FreeModules.Hom
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Maps of free modules with further factors

Tensoring a map of free modules from the right is functorial and natural in the further factor.
In a braided category a further factor is put on the left by braiding it across, so that it crosses
above; this too is natural and compatible with products of factors.

## Main definitions

* `Canon.freeModuleWhiskerAbove`: a map of free modules with a factor on the left, above it.

## Main results

* `Canon.freeModuleTensorMap_comp`, `Canon.freeModuleTensorMap_naturality`
* `Canon.freeModuleWhiskerAbove_naturality`, `Canon.freeModuleWhiskerAbove_tensor`
-/

open CategoryTheory MonoidalCategory MonObj

noncomputable section

namespace Canon

universe v u

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] (a : Mon A)

/-- A map of generators as an extension. -/
theorem freeModule_map_eq {x y : A} (h : x ⟶ y) :
    (freeModule a).map h = freeModuleExtend a (h ≫ (λ_ y).inv ≫ η[a.X] ▷ y) := by
  rw [← freeModuleValue_map, freeModuleExtend_value]

theorem freeModuleTensorMap_comp {x y z : A} (φ : (freeModule a).obj x ⟶ (freeModule a).obj y)
    (ψ : (freeModule a).obj y ⟶ (freeModule a).obj z) (w : A) :
    freeModuleTensorMap a (φ ≫ ψ) w = freeModuleTensorMap a φ w ≫ freeModuleTensorMap a ψ w := by
  rw [← freeModuleExtend_value a φ, ← freeModuleExtend_value a ψ, freeModuleExtend_comp,
    freeModuleTensorMap_extend, freeModuleTensorMap_extend, freeModuleTensorMap_extend,
    freeModuleExtend_comp]
  congr 1
  monoidal

theorem freeModuleTensorMap_map {x y : A} (h : x ⟶ y) (w : A) :
    freeModuleTensorMap a ((freeModule a).map h) w = (freeModule a).map (h ▷ w) := by
  rw [freeModule_map_eq, freeModule_map_eq, freeModuleTensorMap_extend]
  congr 1
  monoidal

theorem freeModuleTensorMap_id (x w : A) :
    freeModuleTensorMap a (𝟙 ((freeModule a).obj x)) w = 𝟙 _ := by
  rw [← (freeModule a).map_id, freeModuleTensorMap_map, id_whiskerRight, (freeModule a).map_id]

/-- A map of the further factor passes a tensored map. -/
theorem freeModuleTensorMap_naturality {x y : A} (φ : (freeModule a).obj x ⟶ (freeModule a).obj y)
    {w w' : A} (h : w ⟶ w') :
    freeModuleTensorMap a φ w ≫ (freeModule a).map (y ◁ h) =
      (freeModule a).map (x ◁ h) ≫ freeModuleTensorMap a φ w' := by
  rw [← freeModuleExtend_value a φ, freeModuleTensorMap_extend, freeModuleTensorMap_extend,
    freeModuleExtend_comp_map, map_comp_freeModuleExtend]
  congr 1
  rw [Category.assoc, whisker_exchange_assoc]
  monoidal

/-- Tensoring twice is tensoring with the product. -/
theorem freeModuleTensorMap_tensor {x y : A} (φ : (freeModule a).obj x ⟶ (freeModule a).obj y)
    (w w' : A) :
    freeModuleTensorMap a (freeModuleTensorMap a φ w) w' ≫ (freeModule a).map (α_ y w w').hom =
      (freeModule a).map (α_ x w w').hom ≫ freeModuleTensorMap a φ (w ⊗ w') := by
  rw [← freeModuleExtend_value a φ, freeModuleTensorMap_extend, freeModuleTensorMap_extend,
    freeModuleTensorMap_extend, freeModuleExtend_comp_map, map_comp_freeModuleExtend]
  congr 1
  monoidal

/-- Tensoring with the unit changes nothing. -/
theorem freeModuleTensorMap_unit {x y : A} (φ : (freeModule a).obj x ⟶ (freeModule a).obj y) :
    freeModuleTensorMap a φ (𝟙_ A) ≫ (freeModule a).map (ρ_ y).hom =
      (freeModule a).map (ρ_ x).hom ≫ φ := by
  rw [← freeModuleExtend_value a φ, freeModuleTensorMap_extend, freeModuleExtend_comp_map,
    map_comp_freeModuleExtend]
  congr 1
  monoidal

variable [BraidedCategory A]

/-- A map of free modules with the factor `z` on the left, crossing above it. -/
def freeModuleWhiskerAbove (z : A) {x y : A}
    (φ : (freeModule a).obj x ⟶ (freeModule a).obj y) :
    (freeModule a).obj (z ⊗ x) ⟶ (freeModule a).obj (z ⊗ y) :=
  (freeModule a).map (β_ z x).hom ≫ freeModuleTensorMap a φ z ≫
    (freeModule a).map (β_ z y).inv

theorem freeModuleWhiskerAbove_comp (z : A) {x y w : A}
    (φ : (freeModule a).obj x ⟶ (freeModule a).obj y)
    (ψ : (freeModule a).obj y ⟶ (freeModule a).obj w) :
    freeModuleWhiskerAbove a z (φ ≫ ψ) =
      freeModuleWhiskerAbove a z φ ≫ freeModuleWhiskerAbove a z ψ := by
  simp only [freeModuleWhiskerAbove, freeModuleTensorMap_comp, Category.assoc]
  rw [← (freeModule a).map_comp_assoc (β_ z y).inv, Iso.inv_hom_id, (freeModule a).map_id,
    Category.id_comp]

theorem freeModuleWhiskerAbove_map (z : A) {x y : A} (h : x ⟶ y) :
    freeModuleWhiskerAbove a z ((freeModule a).map h) = (freeModule a).map (z ◁ h) := by
  rw [freeModuleWhiskerAbove, freeModuleTensorMap_map, ← Functor.map_comp, ← Functor.map_comp,
    ← BraidedCategory.braiding_naturality_right_assoc, Iso.hom_inv_id, Category.comp_id]

/-- A map of the factor on the left passes. -/
theorem freeModuleWhiskerAbove_naturality {z z' : A} (g : z ⟶ z') {x y : A}
    (φ : (freeModule a).obj x ⟶ (freeModule a).obj y) :
    freeModuleWhiskerAbove a z φ ≫ (freeModule a).map (g ▷ y) =
      (freeModule a).map (g ▷ x) ≫ freeModuleWhiskerAbove a z' φ := by
  simp only [freeModuleWhiskerAbove, Category.assoc, ← Functor.map_comp]
  rw [← BraidedCategory.braiding_inv_naturality_right, Functor.map_comp,
    reassoc_of% freeModuleTensorMap_naturality a φ g, ← Functor.map_comp_assoc,
    ← Functor.map_comp_assoc, BraidedCategory.braiding_naturality_left]

/-- With the unit on the left nothing changes. -/
theorem freeModuleWhiskerAbove_unit {x y : A} (φ : (freeModule a).obj x ⟶ (freeModule a).obj y) :
    freeModuleWhiskerAbove a (𝟙_ A) φ ≫ (freeModule a).map (λ_ y).hom =
      (freeModule a).map (λ_ x).hom ≫ φ := by
  have h : (β_ (𝟙_ A) y).inv ≫ (λ_ y).hom = (ρ_ y).hom := by simp
  simp only [freeModuleWhiskerAbove, Category.assoc, ← Functor.map_comp, h,
    freeModuleTensorMap_unit]
  rw [← Functor.map_comp_assoc, braiding_rightUnitor]

/-- A product on the left is put there one after the other. -/
theorem freeModuleWhiskerAbove_tensor (z z' : A) {x y : A}
    (φ : (freeModule a).obj x ⟶ (freeModule a).obj y) :
    freeModuleWhiskerAbove a (z ⊗ z') φ ≫ (freeModule a).map (α_ z z' y).hom =
      (freeModule a).map (α_ z z' x).hom ≫
        freeModuleWhiskerAbove a z (freeModuleWhiskerAbove a z' φ) := by
  rw [← freeModuleExtend_value a φ]
  simp only [freeModuleWhiskerAbove, freeModuleTensorMap_extend, freeModuleExtend_comp_map,
    map_comp_freeModuleExtend]
  congr 1
  generalize freeModuleValue a φ = f
  symm
  calc
    _ = 𝟙 _ ⊗≫ ((β_ z (z' ⊗ x)).hom ≫ (β_ z' x).hom ▷ z) ⊗≫ f ▷ z' ▷ z ⊗≫
          a.X ◁ ((β_ z' y).inv ▷ z ≫ (β_ z (z' ⊗ y)).inv) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ z ◁ (β_ z' x).hom ⊗≫ (β_ z x).hom ▷ z' ⊗≫
          (x ◁ (β_ z z').hom ≫ f ▷ (z' ⊗ z)) ⊗≫
          a.X ◁ y ◁ (β_ z z').inv ⊗≫ a.X ◁ (β_ z y).inv ▷ z' ⊗≫
          a.X ◁ z ◁ (β_ z' y).inv ⊗≫ 𝟙 _ := by
      rw [← BraidedCategory.braiding_naturality_right, BraidedCategory.braiding_tensor_right_hom,
        BraidedCategory.braiding_inv_naturality_left, BraidedCategory.braiding_tensor_right_inv]
      monoidal
    _ = 𝟙 _ ⊗≫ z ◁ (β_ z' x).hom ⊗≫ (β_ z x).hom ▷ z' ⊗≫ f ▷ (z ⊗ z') ⊗≫
          (a.X ⊗ y) ◁ ((β_ z z').hom ≫ (β_ z z').inv) ⊗≫ a.X ◁ (β_ z y).inv ▷ z' ⊗≫
          a.X ◁ z ◁ (β_ z' y).inv ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by
      rw [Iso.hom_inv_id]
      simp only [BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_left_inv]
      monoidal

/-- The factor on the left passes a factor on the right. -/
theorem freeModuleWhiskerAbove_tensorMap (z w : A) {x y : A}
    (φ : (freeModule a).obj x ⟶ (freeModule a).obj y) :
    freeModuleTensorMap a (freeModuleWhiskerAbove a z φ) w ≫ (freeModule a).map (α_ z y w).hom =
      (freeModule a).map (α_ z x w).hom ≫
        freeModuleWhiskerAbove a z (freeModuleTensorMap a φ w) := by
  rw [← freeModuleExtend_value a φ]
  simp only [freeModuleWhiskerAbove, freeModuleTensorMap_extend, freeModuleExtend_comp_map,
    map_comp_freeModuleExtend]
  congr 1
  simp only [BraidedCategory.braiding_tensor_right_hom, BraidedCategory.braiding_tensor_right_inv,
    Category.assoc, comp_whiskerRight]
  generalize freeModuleValue a φ = f
  calc
    _ = 𝟙 _ ⊗≫ (β_ z x).hom ▷ w ⊗≫ (f ▷ (z ⊗ w) ≫
          (a.X ⊗ y) ◁ ((β_ z w).hom ≫ (β_ z w).inv)) ⊗≫ a.X ◁ (β_ z y).inv ▷ w ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]; monoidal
    _ = 𝟙 _ ⊗≫ (β_ z x).hom ▷ w ⊗≫ (x ◁ (β_ z w).hom ≫ f ▷ (w ⊗ z)) ⊗≫
          (a.X ⊗ y) ◁ (β_ z w).inv ⊗≫ a.X ◁ (β_ z y).inv ▷ w ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by monoidal

end Canon

end
