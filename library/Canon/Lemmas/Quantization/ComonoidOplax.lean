import Mathlib.CategoryTheory.Monoidal.Comon_
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Tensoring with a comonoid

In a braided category the tensor product with a comonoid `M` splits a tensor product: the
comultiplication followed by the exchange of the two middle factors sends `M ⊗ (X ⊗ Y)` to
`(M ⊗ X) ⊗ (M ⊗ Y)`.  These maps are natural, coassociative and counital.

## Main definitions

* `CategoryTheory.Quantization.comonoidSplit`: the comparison.

## Main results

* `CategoryTheory.Quantization.comonoidSplit_assoc`: coassociativity.
* `CategoryTheory.Quantization.comonoidSplit_unit_left`,
  `CategoryTheory.Quantization.comonoidSplit_unit_right`: counitality.
-/

universe v u

open CategoryTheory MonoidalCategory
open scoped ComonObj

namespace CategoryTheory.Quantization

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory C]

/-- The exchange of middle factors is coassociative in its first pair. -/
theorem tensorμ_coassociativity (A₁ A₂ A₃ X Y Z : C) :
    tensorμ (A₁ ⊗ A₂) A₃ (X ⊗ Y) Z ≫ tensorμ A₁ A₂ X Y ▷ (A₃ ⊗ Z) ≫ (α_ _ _ _).hom =
      (α_ A₁ A₂ A₃).hom ▷ ((X ⊗ Y) ⊗ Z) ≫ (A₁ ⊗ A₂ ⊗ A₃) ◁ (α_ X Y Z).hom ≫
        tensorμ A₁ (A₂ ⊗ A₃) X (Y ⊗ Z) ≫ (A₁ ⊗ X) ◁ tensorμ A₂ A₃ Y Z := by
  dsimp only [tensorμ]
  simp only [BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_hom]
  calc
    _ = 𝟙 _ ⊗≫ A₁ ◁ A₂ ◁ (β_ A₃ X).hom ▷ Y ▷ Z ⊗≫
        A₁ ◁ ((A₂ ⊗ X) ◁ (β_ A₃ Y).hom ≫ (β_ A₂ X).hom ▷ (Y ⊗ A₃)) ▷ Z ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

variable (M : C) [ComonObj M]

/-- The splitting of a tensor product by a comonoid. -/
def comonoidSplit (X Y : C) : M ⊗ (X ⊗ Y) ⟶ (M ⊗ X) ⊗ (M ⊗ Y) :=
  Δ[M] ▷ (X ⊗ Y) ≫ tensorμ M M X Y

/-- The splitting is natural. -/
@[reassoc]
theorem comonoidSplit_natural {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    M ◁ (f ⊗ₘ g) ≫ comonoidSplit M X' Y' =
      comonoidSplit M X Y ≫ (M ◁ f ⊗ₘ M ◁ g) := by
  rw [comonoidSplit, comonoidSplit, whisker_exchange_assoc, tensorμ_natural_right,
    Category.assoc]

/-- Splitting twice does not depend on the order. -/
theorem comonoidSplit_assoc (X Y Z : C) :
    comonoidSplit M (X ⊗ Y) Z ≫ comonoidSplit M X Y ▷ (M ⊗ Z) ≫ (α_ _ _ _).hom =
      M ◁ (α_ X Y Z).hom ≫ comonoidSplit M X (Y ⊗ Z) ≫ (M ⊗ X) ◁ comonoidSplit M Y Z := by
  have h₁ : tensorμ M M (X ⊗ Y) Z ≫ (Δ[M] ▷ (X ⊗ Y)) ▷ (M ⊗ Z) =
      (Δ[M] ▷ M) ▷ ((X ⊗ Y) ⊗ Z) ≫ tensorμ (M ⊗ M) M (X ⊗ Y) Z := by
    have h := tensorμ_natural (Δ[M]) (𝟙 M) (𝟙 (X ⊗ Y)) (𝟙 Z)
    simp only [tensorHom_id, id_whiskerRight] at h
    exact h.symm
  have h₂ : (M ◁ Δ[M]) ▷ (X ⊗ Y ⊗ Z) ≫ tensorμ M (M ⊗ M) X (Y ⊗ Z) =
      tensorμ M M X (Y ⊗ Z) ≫ (M ⊗ X) ◁ (Δ[M] ▷ (Y ⊗ Z)) := by
    have h := tensorμ_natural (𝟙 M) (Δ[M]) (𝟙 X) (𝟙 (Y ⊗ Z))
    simp only [tensorHom_id, id_tensorHom, id_whiskerRight] at h
    rw [h]
  simp only [comonoidSplit, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% h₁, tensorμ_coassociativity]
  simp only [← comp_whiskerRight_assoc]
  rw [← ComonObj.comul_assoc]
  simp only [comp_whiskerRight, Category.assoc]
  rw [← whisker_exchange_assoc, ← whisker_exchange_assoc, reassoc_of% h₂]

/-- Splitting off the unit on the left and projecting it away changes nothing. -/
theorem comonoidSplit_unit_left (Y : C) :
    comonoidSplit M (𝟙_ C) Y ≫ ((ρ_ M).hom ≫ ε[M]) ▷ (M ⊗ Y) ≫ (λ_ _).hom =
      M ◁ (λ_ Y).hom := by
  have h : tensorμ M M (𝟙_ C) Y ≫ ((ρ_ M).hom ≫ ε[M]) ▷ (M ⊗ Y) =
      (ε[M] ▷ M) ▷ (𝟙_ C ⊗ Y) ≫ tensorμ (𝟙_ C) M (𝟙_ C) Y ≫ (ρ_ (𝟙_ C)).hom ▷ (M ⊗ Y) := by
    have h := tensorμ_natural (ε[M]) (𝟙 M) (𝟙 (𝟙_ C)) (𝟙 Y)
    simp only [tensorHom_id, id_whiskerRight] at h
    rw [reassoc_of% h, ← comp_whiskerRight, rightUnitor_naturality]
  rw [comonoidSplit, Category.assoc, reassoc_of% h, ← comp_whiskerRight_assoc,
    ComonObj.counit_comul]
  dsimp only [tensorμ]
  simp only [braiding_tensorUnit_right]
  monoidal

/-- Splitting off the unit on the right and projecting it away changes nothing. -/
theorem comonoidSplit_unit_right (X : C) :
    comonoidSplit M X (𝟙_ C) ≫ (M ⊗ X) ◁ ((ρ_ M).hom ≫ ε[M]) ≫ (ρ_ _).hom =
      M ◁ (ρ_ X).hom := by
  have h : tensorμ M M X (𝟙_ C) ≫ (M ⊗ X) ◁ ((ρ_ M).hom ≫ ε[M]) =
      (M ◁ ε[M]) ▷ (X ⊗ 𝟙_ C) ≫ tensorμ M (𝟙_ C) X (𝟙_ C) ≫ (M ⊗ X) ◁ (ρ_ (𝟙_ C)).hom := by
    have h := tensorμ_natural (𝟙 M) (ε[M]) (𝟙 X) (𝟙 (𝟙_ C))
    simp only [tensorHom_id, id_tensorHom, id_whiskerRight] at h
    rw [reassoc_of% h, ← whiskerLeft_comp, rightUnitor_naturality]
  rw [comonoidSplit, Category.assoc, reassoc_of% h, ← comp_whiskerRight_assoc,
    ComonObj.comul_counit]
  dsimp only [tensorμ]
  simp only [braiding_tensorUnit_left]
  monoidal

end CategoryTheory.Quantization
