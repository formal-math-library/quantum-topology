/-
The symmetry of pairings against nested caps.
-/
import Canon.Lemmas.TensorCat.Shadow.Perfect

/-!
# Nested caps turned

Two nested caps, turned as one, are the turned caps nested the other way.  So the pairing of
vectors against nested caps of legs is symmetric.

## Main results

* `TensorCat.Shadow.braiding_nestCap`: nested caps after the crossing of their two bundles.
* `TensorCat.Shadow.turnCap_nestCap`.
* `TensorCat.Shadow.pairVectors_tripleCap_symm`.
-/

noncomputable section

open CategoryTheory MonoidalCategory

universe v u

namespace TensorCat.Shadow

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- Nested caps after the crossing of their two bundles, with the double crossing of the inner
ends before it, are the crossed caps nested the other way. -/
theorem braiding_nestCap {X X' W W' : C} (cX : X ⊗ X' ⟶ 𝟙_ C) (cW : W ⊗ W' ⟶ 𝟙_ C) :
    ((β_ W' X').hom ≫ (β_ X' W').hom) ▷ (X ⊗ W) ≫ (β_ (W' ⊗ X') (X ⊗ W)).hom ≫ nestCap cX cW =
      nestCap ((β_ W' W).hom ≫ cW) ((β_ X' X).hom ≫ cX) := by
  have hs : (β_ X' W).hom ▷ X ⊗≫ W ◁ ((β_ X' X).hom ≫ cX) ⊗≫ 𝟙 W =
      𝟙 _ ⊗≫ X' ◁ (β_ X W).inv ⊗≫ ((β_ X' X).hom ≫ cX) ▷ W ⊗≫ 𝟙 W := by
    have n := BraidedCategory.braiding_naturality_left ((β_ X' X).hom ≫ cX) W
    rw [BraidedCategory.braiding_tensor_left_hom, braiding_tensorUnit_left] at n
    calc
      _ = 𝟙 _ ⊗≫ X' ◁ ((β_ X W).inv ≫ (β_ X W).hom) ⊗≫ (β_ X' W).hom ▷ X ⊗≫
            W ◁ ((β_ X' X).hom ≫ cX) ⊗≫ 𝟙 W := by
        rw [Iso.inv_hom_id]; monoidal
      _ = 𝟙 _ ⊗≫ X' ◁ (β_ X W).inv ⊗≫ (((α_ X' X W).hom ≫ X' ◁ (β_ X W).hom ≫
            (α_ X' W X).inv ≫ (β_ X' W).hom ▷ X ≫ (α_ W X' X).hom) ≫
              W ◁ ((β_ X' X).hom ≫ cX)) ⊗≫ 𝟙 W := by
        monoidal
      _ = _ := by
        rw [← n]; monoidal
  have hn : (β_ (X' ⊗ W') (W ⊗ X)).hom ≫ nestCap cW cX =
      𝟙 _ ⊗≫ X' ◁ ((β_ W' (W ⊗ X)).hom ≫ (β_ X W).inv ▷ W') ⊗≫
        ((β_ X' X).hom ≫ cX) ▷ (W ⊗ W') ⊗≫ cW := by
    rw [BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_hom X' W X]
    simp only [nestCap]
    calc
      _ = 𝟙 _ ⊗≫ X' ◁ (β_ W' (W ⊗ X)).hom ⊗≫
            ((β_ X' W).hom ▷ X ⊗≫ W ◁ ((β_ X' X).hom ≫ cX) ⊗≫ 𝟙 W) ▷ W' ⊗≫ cW := by
        monoidal
      _ = _ := by
        rw [hs]; monoidal
  have h₁ : (β_ X' W').hom ▷ (X ⊗ W) ≫ (β_ (W' ⊗ X') (X ⊗ W)).hom =
      (β_ (X' ⊗ W') (X ⊗ W)).hom ≫ (X ⊗ W) ◁ (β_ X' W').hom :=
    BraidedCategory.braiding_naturality_left _ _
  have h₂ : (β_ (X' ⊗ W') (X ⊗ W)).hom ≫ (β_ X W).hom ▷ (X' ⊗ W') =
      (X' ⊗ W') ◁ (β_ X W).hom ≫ (β_ (X' ⊗ W') (W ⊗ X)).hom :=
    (BraidedCategory.braiding_naturality_right _ _).symm
  have h₃ : W' ◁ (β_ X W).hom ≫ (β_ W' (W ⊗ X)).hom ≫ (β_ X W).inv ▷ W' =
      (β_ W' (X ⊗ W)).hom := by
    rw [BraidedCategory.braiding_naturality_right_assoc, ← comp_whiskerRight, Iso.hom_inv_id,
      id_whiskerRight, Category.comp_id]
  rw [comp_whiskerRight, Category.assoc, reassoc_of% h₁, crossing_nestCap, reassoc_of% h₂, hn]
  calc
    _ = (β_ W' X').hom ▷ (X ⊗ W) ⊗≫
          X' ◁ (W' ◁ (β_ X W).hom ≫ (β_ W' (W ⊗ X)).hom ≫ (β_ X W).inv ▷ W') ⊗≫
        ((β_ X' X).hom ≫ cX) ▷ (W ⊗ W') ⊗≫ cW := by monoidal
    _ = 𝟙 _ ⊗≫ ((β_ W' X').hom ▷ X ⊗≫ X' ◁ (β_ W' X).hom) ▷ W ⊗≫
          ((X' ⊗ X) ◁ (β_ W' W).hom ≫ ((β_ X' X).hom ≫ cX) ▷ (W ⊗ W')) ⊗≫ cW := by
      rw [h₃, BraidedCategory.braiding_tensor_right_hom]; monoidal
    _ = 𝟙 _ ⊗≫ ((β_ W' X').hom ▷ X ⊗≫ X' ◁ (β_ W' X).hom ⊗≫
          ((β_ X' X).hom ≫ cX) ▷ W' ⊗≫ 𝟙 W') ▷ W ⊗≫ (β_ W' W).hom ≫ cW := by
      rw [whisker_exchange]; monoidal
    _ = _ := by
      have n := BraidedCategory.braiding_naturality_right W' ((β_ X' X).hom ≫ cX)
      rw [BraidedCategory.braiding_tensor_right_hom, braiding_tensorUnit_right] at n
      rw [show (β_ W' X').hom ▷ X ⊗≫ X' ◁ (β_ W' X).hom ⊗≫ ((β_ X' X).hom ≫ cX) ▷ W' ⊗≫ 𝟙 W' =
        𝟙 _ ⊗≫ (((α_ W' X' X).inv ≫ (β_ W' X').hom ▷ X ≫ (α_ X' W' X).hom ≫ X' ◁ (β_ W' X).hom ≫
          (α_ X' X W').inv) ≫ ((β_ X' X).hom ≫ cX) ▷ W') ⊗≫ 𝟙 W' by monoidal, ← n]
      simp only [nestCap]
      monoidal

variable {θ : 𝟭 C ≅ 𝟭 C}

/-- Two nested caps turned are the turned caps nested the other way. -/
theorem turnCap_nestCap (hθ : IsTwist θ) {X X' W W' : C} (cX : X ⊗ X' ⟶ 𝟙_ C)
    (cW : W ⊗ W' ⟶ 𝟙_ C) :
    turnCap θ (nestCap cX cW) = nestCap (turnCap θ cW) (turnCap θ cX) := by
  have e : θ.hom.app (W' ⊗ X') =
      (θ.hom.app W' ⊗ₘ θ.hom.app X') ≫ (β_ W' X').hom ≫ (β_ X' W').hom := by
    rw [hθ W' X']
    have h₁ := BraidedCategory.braiding_naturality (θ.hom.app W') (θ.hom.app X')
    have h₂ := BraidedCategory.braiding_naturality (θ.hom.app X') (θ.hom.app W')
    dsimp only [Functor.id_obj] at h₁ h₂ ⊢
    rw [reassoc_of% h₁, h₂]
  have hn := nestCap_comp ((β_ W' W).hom ≫ cW) ((β_ X' X).hom ≫ cX) (θ.hom.app W') (𝟙 W)
    (θ.hom.app X') (𝟙 X)
  simp only [turnCap, e]
  dsimp only [Functor.id_obj] at hn ⊢
  simp only [tensorHom_id] at hn
  rw [comp_whiskerRight, Category.assoc, braiding_nestCap, hn, id_whiskerRight]
  simp [tensorHom_id]

/-- The pairing against three nested caps is symmetric, the caps turned and in the other order. -/
theorem pairVectors_tripleCap_symm (hθ : IsTwist θ) {X X' Y Y' Z Z' : C}
    (cX : X ⊗ X' ⟶ 𝟙_ C) (cY : Y ⊗ Y' ⟶ 𝟙_ C) (cZ : Z ⊗ Z' ⟶ 𝟙_ C)
    (f : 𝟙_ C ⟶ X ⊗ (Y ⊗ Z)) (g : 𝟙_ C ⟶ Z' ⊗ (Y' ⊗ X')) :
    pairVectors (tripleCap (turnCap θ cZ) (turnCap θ cY) (turnCap θ cX)) g f =
      pairVectors (tripleCap cX cY cZ) f g := by
  have h := pairVectors_turnCap hθ (nestCap cX (nestCap cY cZ)) f (g ≫ (α_ Z' Y' X').inv)
  rw [turnCap_nestCap hθ, turnCap_nestCap hθ] at h
  refine Eq.trans ?_ (h.trans ?_) <;>
    simp only [pairVectors, tripleCap, nestCap, tensorHom_def] <;> monoidal

end TensorCat.Shadow
