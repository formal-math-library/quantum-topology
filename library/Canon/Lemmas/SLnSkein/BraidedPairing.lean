/-
Pairings in braided monoidal categories and the bending of morphisms out of the unit.
-/
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Pairings in a braided category

A pairing of `X'` with `X` is a morphism `X' ⊗ X ⟶ 𝟙`.  Two pairings give one of the tensor
products through the braiding of the middle factors.  This file shows how braidings and
associators transpose through these pairings and how the bending of morphisms out of the unit,
by pairings on the outer factors, behaves for the product that sorts the factors by a braiding.

## Main definitions

* `SLnSkein.pairTensor`: the pairing of tensor products.
* `SLnSkein.IsTranspose`: a morphism is carried by two pairings to another one.
* `SLnSkein.bendLeft`, `SLnSkein.bendRight`: bending the first or the last factor.

## Main results

* `SLnSkein.IsTranspose.braiding`, `SLnSkein.IsTranspose.associator`: the structure morphisms.
* `SLnSkein.bendLeft_sorted`, `SLnSkein.bendRight_sorted`: the bending of a sorted product.
-/

open CategoryTheory MonoidalCategory

noncomputable section

universe v u

namespace SLnSkein

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A morphism `f` is carried to `f'` by the pairings of its source and of its target. -/
def IsTranspose {U U' W W' : C} (eU : U' ⊗ U ⟶ 𝟙_ C) (eW : W' ⊗ W ⟶ 𝟙_ C) (f : U ⟶ W)
    (f' : W' ⟶ U') : Prop :=
  W' ◁ f ≫ eW = f' ▷ U ≫ eU

/-- Bending the first factor of a morphism out of the unit. -/
def bendLeft {A A' X : C} (e : A' ⊗ A ⟶ 𝟙_ C) (G : 𝟙_ C ⟶ A ⊗ X) : A' ⟶ X :=
  (ρ_ A').inv ≫ A' ◁ G ≫ (α_ A' A X).inv ≫ e ▷ X ≫ (λ_ X).hom

/-- Bending the last factor of the target of a morphism. -/
def bendRight {P B Z Z' : C} (e : Z ⊗ Z' ⟶ 𝟙_ C) (F : P ⟶ B ⊗ Z) : P ⊗ Z' ⟶ B :=
  F ▷ Z' ≫ (α_ B Z Z').hom ≫ B ◁ e ≫ (ρ_ B).hom

namespace IsTranspose

variable {U U' W W' Z Z' : C} {eU : U' ⊗ U ⟶ 𝟙_ C} {eW : W' ⊗ W ⟶ 𝟙_ C} {eZ : Z' ⊗ Z ⟶ 𝟙_ C}

/-- Identities. -/
theorem id : IsTranspose eU eU (𝟙 U) (𝟙 U') := by simp [IsTranspose]

/-- Composites transpose in the opposite order. -/
theorem comp {f : U ⟶ W} {f' : W' ⟶ U'} {g : W ⟶ Z} {g' : Z' ⟶ W'}
    (hf : IsTranspose eU eW f f') (hg : IsTranspose eW eZ g g') :
    IsTranspose eU eZ (f ≫ g) (g' ≫ f') := by
  unfold IsTranspose at *
  rw [whiskerLeft_comp, Category.assoc, hg, ← Category.assoc, whisker_exchange, Category.assoc,
    hf, comp_whiskerRight, Category.assoc]

/-- The inverse of an isomorphism. -/
theorem inv {f : U ≅ W} {f' : W' ≅ U'} (h : IsTranspose eU eW f.hom f'.hom) :
    IsTranspose eW eU f.inv f'.inv := by
  unfold IsTranspose at *
  rw [← cancel_epi (U' ◁ f.hom), ← whiskerLeft_comp_assoc, f.hom_inv_id, whiskerLeft_id,
    Category.id_comp, ← Category.assoc, whisker_exchange, Category.assoc, h,
    ← comp_whiskerRight_assoc, f'.inv_hom_id, id_whiskerRight, Category.id_comp]

end IsTranspose

/-- A morphism on the bent factor passes to the other side of the pairing. -/
theorem bendLeft_comp_tensorHom {A A' B B' X Y : C} {eA : A' ⊗ A ⟶ 𝟙_ C} {eB : B' ⊗ B ⟶ 𝟙_ C}
    {f : A ⟶ B} {f' : B' ⟶ A'} (hf : IsTranspose eA eB f f') (G : 𝟙_ C ⟶ A ⊗ X) (g : X ⟶ Y) :
    bendLeft eB (G ≫ (f ⊗ₘ g)) = f' ≫ bendLeft eA G ≫ g := by
  unfold bendLeft
  calc _ = 𝟙 _ ⊗≫ B' ◁ G ⊗≫ (B' ◁ f) ▷ X ⊗≫ ((B' ⊗ B) ◁ g ≫ eB ▷ Y) ⊗≫ 𝟙 _ := by
        rw [tensorHom_def, whiskerLeft_comp, whiskerLeft_comp]
        monoidal
    _ = 𝟙 _ ⊗≫ (B' ◁ G ⊗≫ (B' ◁ f ≫ eB) ▷ X) ⊗≫ g ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ (B' ◁ G ≫ f' ▷ (A ⊗ X)) ⊗≫ eA ▷ X ⊗≫ g ⊗≫ 𝟙 _ := by
        rw [hf]
        monoidal
    _ = _ := by
        rw [whisker_exchange]
        monoidal

/-- A morphism on the bent last factor passes to the other side of the pairing. -/
theorem bendRight_comp_tensorHom {P B B₁ Z Z' W W' : C} {eZ : Z ⊗ Z' ⟶ 𝟙_ C}
    {eW : W ⊗ W' ⟶ 𝟙_ C} {f : Z ⟶ W} {f' : W' ⟶ Z'} (hf : f ▷ W' ≫ eW = Z ◁ f' ≫ eZ)
    (F : P ⟶ B ⊗ Z) (g : B ⟶ B₁) :
    bendRight eW (F ≫ (g ⊗ₘ f)) = P ◁ f' ≫ bendRight eZ F ≫ g := by
  unfold bendRight
  calc _ = 𝟙 _ ⊗≫ F ▷ W' ⊗≫ B ◁ (f ▷ W') ⊗≫ (g ▷ (W ⊗ W') ≫ B₁ ◁ eW) ⊗≫ 𝟙 _ := by
        rw [tensorHom_def', comp_whiskerRight, comp_whiskerRight]
        monoidal
    _ = 𝟙 _ ⊗≫ (F ▷ W' ⊗≫ B ◁ (f ▷ W' ≫ eW)) ⊗≫ g ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ (F ▷ W' ≫ (B ⊗ Z) ◁ f') ⊗≫ B ◁ eZ ⊗≫ g ⊗≫ 𝟙 _ := by
        rw [hf]
        monoidal
    _ = _ := by
        rw [← whisker_exchange]
        monoidal

/-- Bending commutes with a morphism into the source. -/
theorem comp_bendRight {Q P B Z Z' : C} (e : Z ⊗ Z' ⟶ 𝟙_ C) (p : Q ⟶ P) (F : P ⟶ B ⊗ Z) :
    bendRight e (p ≫ F) = p ▷ Z' ≫ bendRight e F := by
  simp [bendRight]

variable [BraidedCategory C]

/-- The pairing of tensor products: the middle factors are braided, then both pairs are paired. -/
def pairTensor {X X' Y Y' : C} (eX : X' ⊗ X ⟶ 𝟙_ C) (eY : Y' ⊗ Y ⟶ 𝟙_ C) :
    (X' ⊗ Y') ⊗ (X ⊗ Y) ⟶ 𝟙_ C :=
  tensorμ X' Y' X Y ≫ (eX ⊗ₘ eY) ≫ (λ_ (𝟙_ C)).hom

/-- The pairing of tensor products in opposite orders by nested pairings. -/
def nestPair {X X' Y Y' : C} (eX : X' ⊗ X ⟶ 𝟙_ C) (eY : Y' ⊗ Y ⟶ 𝟙_ C) :
    (Y' ⊗ X') ⊗ (X ⊗ Y) ⟶ 𝟙_ C :=
  𝟙 _ ⊗≫ Y' ◁ (eX ▷ Y) ⊗≫ eY

omit [BraidedCategory C] in
/-- Nested pairings as a composite. -/
theorem nestPair_eq {X X' Y Y' : C} (eX : X' ⊗ X ⟶ 𝟙_ C) (eY : Y' ⊗ Y ⟶ 𝟙_ C) :
    nestPair eX eY = (α_ Y' X' (X ⊗ Y)).hom ≫
      Y' ◁ ((α_ X' X Y).inv ≫ eX ▷ Y ≫ (λ_ Y).hom) ≫ eY := by
  unfold nestPair
  monoidal

/-- Crossing the first factors undoes the braiding in the pairing of tensor products. -/
theorem braiding_comp_pairTensor {X X' Y Y' : C} (eX : X' ⊗ X ⟶ 𝟙_ C) (eY : Y' ⊗ Y ⟶ 𝟙_ C) :
    (β_ Y' X').hom ▷ (X ⊗ Y) ≫ pairTensor eX eY = nestPair eX eY := by
  have h : (β_ Y' (X' ⊗ X)).hom ≫ eX ▷ Y' = Y' ◁ eX ≫ (β_ Y' (𝟙_ C)).hom :=
    (BraidedCategory.braiding_naturality_right Y' eX).symm
  unfold pairTensor nestPair
  simp only [tensorμ]
  calc _ = 𝟙 _ ⊗≫ ((β_ Y' (X' ⊗ X)).hom ≫ eX ▷ Y') ▷ Y ⊗≫ eY ⊗≫ 𝟙 _ := by
        rw [BraidedCategory.braiding_tensor_right_hom, tensorHom_def]
        monoidal
    _ = _ := by
        rw [h, braiding_tensorUnit_right]
        monoidal

/-- The pairing of tensor products through nested pairings. -/
theorem pairTensor_eq_nestPair {X X' Y Y' : C} (eX : X' ⊗ X ⟶ 𝟙_ C) (eY : Y' ⊗ Y ⟶ 𝟙_ C) :
    pairTensor eX eY = (β_ Y' X').inv ▷ (X ⊗ Y) ≫ nestPair eX eY := by
  rw [← braiding_comp_pairTensor, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight,
    Category.id_comp]

namespace IsTranspose

variable {X X' Y Y' Z Z' U U' W W' : C} (eX : X' ⊗ X ⟶ 𝟙_ C) (eY : Y' ⊗ Y ⟶ 𝟙_ C)
  (eZ : Z' ⊗ Z ⟶ 𝟙_ C)

/-- Tensor products. -/
theorem tensor {eU : U' ⊗ U ⟶ 𝟙_ C} {eW : W' ⊗ W ⟶ 𝟙_ C} {eX : X' ⊗ X ⟶ 𝟙_ C}
    {eY : Y' ⊗ Y ⟶ 𝟙_ C} {f : U ⟶ W} {f' : W' ⟶ U'} {g : X ⟶ Y} {g' : Y' ⟶ X'}
    (hf : IsTranspose eU eW f f') (hg : IsTranspose eX eY g g') :
    IsTranspose (pairTensor eU eX) (pairTensor eW eY) (f ⊗ₘ g) (f' ⊗ₘ g') := by
  unfold IsTranspose pairTensor at *
  rw [tensorμ_natural_right_assoc, tensorμ_natural_left_assoc, tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom_assoc, hf, hg]

/-- **The braiding transposes to the braiding.** -/
theorem braiding :
    IsTranspose (pairTensor eX eY) (pairTensor eY eX) (β_ X Y).hom (β_ Y' X').hom := by
  unfold IsTranspose
  rw [braiding_comp_pairTensor]
  unfold pairTensor nestPair
  simp only [tensorμ]
  have h : (β_ (X' ⊗ X) Y).hom ≫ Y ◁ eX = eX ▷ Y ≫ (β_ (𝟙_ C) Y).hom :=
    (BraidedCategory.braiding_naturality_left eX Y).symm
  calc _ = 𝟙 _ ⊗≫ Y' ◁ ((β_ (X' ⊗ X) Y).hom ≫ Y ◁ eX) ⊗≫ eY ⊗≫ 𝟙 _ := by
        rw [BraidedCategory.braiding_tensor_left_hom, tensorHom_def']
        monoidal
    _ = _ := by
        rw [h, braiding_tensorUnit_left]
        monoidal

/-- **The associator transposes to the inverse associator.** -/
theorem associator :
    IsTranspose (pairTensor (pairTensor eX eY) eZ) (pairTensor eX (pairTensor eY eZ))
      (α_ X Y Z).hom (α_ X' Y' Z').inv := by
  unfold IsTranspose
  rw [← cancel_epi ((α_ X' Y' Z').hom ▷ ((X ⊗ Y) ⊗ Z)), ← comp_whiskerRight_assoc,
    Iso.hom_inv_id, id_whiskerRight, Category.id_comp]
  simp only [pairTensor]
  rw [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id,
    Category.id_comp]
  calc _ = (((α_ X' Y' Z').hom ⊗ₘ (α_ X Y Z).hom) ≫ tensorμ X' (Y' ⊗ Z') X (Y ⊗ Z) ≫
          (X' ⊗ X) ◁ tensorμ Y' Z' Y Z) ≫ (eX ⊗ₘ (eY ⊗ₘ eZ)) ≫
            (𝟙_ C) ◁ (λ_ (𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).hom := by
        simp [← id_tensorHom, tensorHom_comp_tensorHom_assoc]
    _ = tensorμ (X' ⊗ Y') Z' (X ⊗ Y) Z ≫ tensorμ X' Y' X Y ▷ (Z' ⊗ Z) ≫
          ((eX ⊗ₘ eY) ⊗ₘ eZ) ≫ ((λ_ (𝟙_ C)).hom ⊗ₘ 𝟙 (𝟙_ C)) ≫ (λ_ (𝟙_ C)).hom := by
        rw [← associator_monoidal]
        simp only [Category.assoc, ← associator_naturality_assoc]
        monoidal
    _ = _ := by
        simp only [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp,
          Category.comp_id]

end IsTranspose

/-- The braiding of units is trivial. -/
theorem tensorμ_unit_right (X Y : C) :
    (ρ_ (X ⊗ Y)).inv ≫ (X ⊗ Y) ◁ (λ_ (𝟙_ C)).inv ≫ tensorμ X Y (𝟙_ C) (𝟙_ C) =
      ((ρ_ X).inv ⊗ₘ (ρ_ Y).inv) := by
  rw [← cancel_mono ((ρ_ X).hom ⊗ₘ (ρ_ Y).hom), tensorHom_comp_tensorHom, Iso.inv_hom_id,
    Iso.inv_hom_id, id_tensorHom_id, Category.assoc, Category.assoc, ← tensor_right_unitality,
    Iso.inv_hom_id]

/-- The braiding of units is trivial, from the other side. -/
theorem tensorδ_unit_left (X Y : C) :
    tensorδ (𝟙_ C) (𝟙_ C) X Y ≫ (λ_ (𝟙_ C)).hom ▷ (X ⊗ Y) ≫ (λ_ (X ⊗ Y)).hom =
      ((λ_ X).hom ⊗ₘ (λ_ Y).hom) := by
  rw [tensor_left_unitality, ← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight,
    Category.id_comp, ← Category.assoc, tensorδ_tensorμ, Category.id_comp]

/-- **Bending a product of morphisms out of the unit, the first factors sorted to the front.** -/
theorem bendLeft_sorted {A₁ A₁' X₁ A₂ A₂' X₂ : C} (e₁ : A₁' ⊗ A₁ ⟶ 𝟙_ C)
    (e₂ : A₂' ⊗ A₂ ⟶ 𝟙_ C) (G₁ : 𝟙_ C ⟶ A₁ ⊗ X₁) (G₂ : 𝟙_ C ⟶ A₂ ⊗ X₂) :
    bendLeft (pairTensor e₁ e₂) ((λ_ (𝟙_ C)).inv ≫ (G₁ ⊗ₘ G₂) ≫ tensorδ A₁ A₂ X₁ X₂) =
      bendLeft e₁ G₁ ⊗ₘ bendLeft e₂ G₂ := by
  have key : (A₁' ⊗ A₂') ◁ tensorδ A₁ A₂ X₁ X₂ ≫ (α_ (A₁' ⊗ A₂') (A₁ ⊗ A₂) (X₁ ⊗ X₂)).inv ≫
      tensorμ A₁' A₂' A₁ A₂ ▷ (X₁ ⊗ X₂) =
      tensorμ A₁' A₂' (A₁ ⊗ X₁) (A₂ ⊗ X₂) ≫
        ((α_ A₁' A₁ X₁).inv ⊗ₘ (α_ A₂' A₂ X₂).inv) ≫ tensorδ (A₁' ⊗ A₁) (A₂' ⊗ A₂) X₁ X₂ := by
    have h := tensor_associativity A₁' A₂' A₁ A₂ X₁ X₂
    have hδ : tensorδ A₁ A₂ X₁ X₂ ≫ tensorμ A₁ A₂ X₁ X₂ = 𝟙 _ := tensorδ_tensorμ _ _ _ _
    have h' : (α_ (A₁' ⊗ A₂') (A₁ ⊗ A₂) (X₁ ⊗ X₂)).inv ≫ tensorμ A₁' A₂' A₁ A₂ ▷ (X₁ ⊗ X₂) =
        (A₁' ⊗ A₂') ◁ tensorμ A₁ A₂ X₁ X₂ ≫ tensorμ A₁' A₂' (A₁ ⊗ X₁) (A₂ ⊗ X₂) ≫
          ((α_ A₁' A₁ X₁).inv ⊗ₘ (α_ A₂' A₂ X₂).inv) ≫
            tensorδ (A₁' ⊗ A₁) (A₂' ⊗ A₂) X₁ X₂ := by
      rw [Iso.inv_comp_eq, ← reassoc_of% h, tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id,
        Iso.hom_inv_id, id_tensorHom_id, Category.id_comp, tensorμ_tensorδ, Category.comp_id]
    rw [h', ← whiskerLeft_comp_assoc, hδ, whiskerLeft_id, Category.id_comp]
  have hn : tensorδ (A₁' ⊗ A₁) (A₂' ⊗ A₂) X₁ X₂ ≫ (e₁ ⊗ₘ e₂) ▷ (X₁ ⊗ X₂) =
      (e₁ ▷ X₁ ⊗ₘ e₂ ▷ X₂) ≫ tensorδ (𝟙_ C) (𝟙_ C) X₁ X₂ := by
    rw [← Category.comp_id (tensorδ _ _ _ _ ≫ _), ← tensorμ_tensorδ, Category.assoc,
      tensorμ_natural_left_assoc, ← Category.assoc, tensorδ_tensorμ, Category.id_comp]
  simp only [bendLeft, pairTensor, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% key, reassoc_of% hn, tensorδ_unit_left, tensorμ_natural_right_assoc,
    reassoc_of% (tensorμ_unit_right A₁' A₂')]
  simp

/-- **Bending a product, the last factors of the targets sorted to the back.** -/
theorem bendRight_sorted {P₁ B₁ Z₁ Z₁' P₂ B₂ Z₂ Z₂' : C} (e₁ : Z₁ ⊗ Z₁' ⟶ 𝟙_ C)
    (e₂ : Z₂ ⊗ Z₂' ⟶ 𝟙_ C) (F₁ : P₁ ⟶ B₁ ⊗ Z₁) (F₂ : P₂ ⟶ B₂ ⊗ Z₂) :
    bendRight (pairTensor e₁ e₂) ((F₁ ⊗ₘ F₂) ≫ tensorδ B₁ B₂ Z₁ Z₂) =
      tensorμ P₁ P₂ Z₁' Z₂' ≫ (bendRight e₁ F₁ ⊗ₘ bendRight e₂ F₂) := by
  have key : tensorδ B₁ B₂ Z₁ Z₂ ▷ (Z₁' ⊗ Z₂') ≫ (α_ (B₁ ⊗ B₂) (Z₁ ⊗ Z₂) (Z₁' ⊗ Z₂')).hom ≫
      (B₁ ⊗ B₂) ◁ tensorμ Z₁ Z₂ Z₁' Z₂' =
      tensorμ (B₁ ⊗ Z₁) (B₂ ⊗ Z₂) Z₁' Z₂' ≫ ((α_ B₁ Z₁ Z₁').hom ⊗ₘ (α_ B₂ Z₂ Z₂').hom) ≫
        tensorδ B₁ B₂ (Z₁ ⊗ Z₁') (Z₂ ⊗ Z₂') := by
    have h := tensor_associativity B₁ B₂ Z₁ Z₂ Z₁' Z₂'
    calc _ = tensorδ B₁ B₂ Z₁ Z₂ ▷ (Z₁' ⊗ Z₂') ≫
          ((α_ (B₁ ⊗ B₂) (Z₁ ⊗ Z₂) (Z₁' ⊗ Z₂')).hom ≫ (B₁ ⊗ B₂) ◁ tensorμ Z₁ Z₂ Z₁' Z₂' ≫
            tensorμ B₁ B₂ (Z₁ ⊗ Z₁') (Z₂ ⊗ Z₂')) ≫ tensorδ B₁ B₂ (Z₁ ⊗ Z₁') (Z₂ ⊗ Z₂') := by
          simp
      _ = _ := by
          rw [← h]
          simp only [Category.assoc, ← comp_whiskerRight_assoc, tensorδ_tensorμ, id_whiskerRight,
            Category.id_comp]
  have hn : tensorδ B₁ B₂ (Z₁ ⊗ Z₁') (Z₂ ⊗ Z₂') ≫ (B₁ ⊗ B₂) ◁ (e₁ ⊗ₘ e₂) =
      (B₁ ◁ e₁ ⊗ₘ B₂ ◁ e₂) ≫ tensorδ B₁ B₂ (𝟙_ C) (𝟙_ C) := by
    rw [← Category.comp_id (tensorδ _ _ _ _ ≫ _), ← tensorμ_tensorδ, Category.assoc,
      tensorμ_natural_right_assoc, ← Category.assoc, tensorδ_tensorμ, Category.id_comp]
  have hu : tensorδ B₁ B₂ (𝟙_ C) (𝟙_ C) ≫ (B₁ ⊗ B₂) ◁ (λ_ (𝟙_ C)).hom ≫ (ρ_ (B₁ ⊗ B₂)).hom =
      ((ρ_ B₁).hom ⊗ₘ (ρ_ B₂).hom) := by
    rw [tensor_right_unitality, ← whiskerLeft_comp_assoc, Iso.hom_inv_id, whiskerLeft_id,
      Category.id_comp, ← Category.assoc, tensorδ_tensorμ, Category.id_comp]
  simp only [bendRight, pairTensor, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% key, reassoc_of% hn, hu, tensorμ_natural_left_assoc]
  simp

end SLnSkein
