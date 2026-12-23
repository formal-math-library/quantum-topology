/-
Caps between objects and the pairings of vectors that they give.
-/
import Canon.Lemmas.Pivotal.Ribbon
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Caps and pairings of vectors

A cap is any morphism `c : X ⊗ X' ⟶ 𝟙`; it pairs vectors `𝟙 ⟶ X` with vectors `𝟙 ⟶ X'`.  In a
braided category with a twist `θ` a vector on `X ⊗ W` is turned by the twist of `X` and the
braiding.  A crossing slides through nested caps, so turning is adjoint to turning, and pairings
are symmetric for the cap turned by the twist.

## Main definitions

* `TensorCat.Shadow.pairVectors`, `TensorCat.Shadow.nestCap`, `TensorCat.Shadow.turnCap`.
* `TensorCat.Shadow.turn`: a vector with its first factor turned to the end.

## Main results

* `TensorCat.Shadow.crossing_nestCap`: a crossing slides through two nested caps.
* `TensorCat.Shadow.pairVectors_turnCap`: the symmetry of pairings.
* `TensorCat.Shadow.turn_turn`: turning both factors is the identity.
* `TensorCat.Shadow.pairVectors_turn`: turning is adjoint to turning.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace TensorCat.Shadow

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The number, as an endomorphism of the unit, of two vectors against a cap. -/
def pairVectors {A B : C} (c : A ⊗ B ⟶ 𝟙_ C) (f : 𝟙_ C ⟶ A) (g : 𝟙_ C ⟶ B) : 𝟙_ C ⟶ 𝟙_ C :=
  (λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ g) ≫ c

/-- Two caps, the second inside the first. -/
def nestCap {X X' W W' : C} (cX : X ⊗ X' ⟶ 𝟙_ C) (cW : W ⊗ W' ⟶ 𝟙_ C) :
    (X ⊗ W) ⊗ (W' ⊗ X') ⟶ 𝟙_ C :=
  𝟙 _ ⊗≫ X ◁ cW ▷ X' ⊗≫ cX

/-- Pairings only see the composites of the cap with morphisms of the two objects. -/
theorem pairVectors_comp {A B A' B' : C} (c : A' ⊗ B' ⟶ 𝟙_ C) (u : A ⟶ A') (v : B ⟶ B')
    (f : 𝟙_ C ⟶ A) (g : 𝟙_ C ⟶ B) :
    pairVectors ((u ⊗ₘ v) ≫ c) f g = pairVectors c (f ≫ u) (g ≫ v) := by
  simp [pairVectors]

/-- Nested caps are natural in their four objects. -/
theorem nestCap_comp {X X' W W' Y Y' Z Z' : C} (cX : X ⊗ X' ⟶ 𝟙_ C) (cW : W ⊗ W' ⟶ 𝟙_ C)
    (u : Y ⟶ X) (u' : Y' ⟶ X') (v : Z ⟶ W) (v' : Z' ⟶ W') :
    nestCap ((u ⊗ₘ u') ≫ cX) ((v ⊗ₘ v') ≫ cW) =
      ((u ⊗ₘ v) ⊗ₘ (v' ⊗ₘ u')) ≫ nestCap cX cW := by
  simp only [nestCap, tensorHom_def]
  calc
    _ = 𝟙 _ ⊗≫ Y ◁ (v ▷ Z' ≫ W ◁ v') ▷ Y' ⊗≫ (Y ◁ cW ▷ Y' ≫ u ▷ (𝟙_ C ⊗ Y')) ⊗≫
          X ◁ u' ⊗≫ cX := by monoidal
    _ = 𝟙 _ ⊗≫ Y ◁ v ▷ (Z' ⊗ Y') ⊗≫ (Y ◁ ((W ◁ v') ▷ Y') ≫ u ▷ ((W ⊗ W') ⊗ Y')) ⊗≫
          X ◁ (cW ▷ Y' ≫ 𝟙_ C ◁ u') ⊗≫ cX := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ Y ◁ v ▷ (Z' ⊗ Y') ⊗≫ u ▷ (W ⊗ Z' ⊗ Y') ⊗≫ X ◁ (W ◁ v') ▷ Y' ⊗≫
          X ◁ ((W ⊗ W') ◁ u' ≫ cW ▷ X') ⊗≫ cX := by
      rw [whisker_exchange, whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (Y ◁ v ≫ u ▷ W) ▷ (Z' ⊗ Y') ⊗≫ (X ⊗ W) ◁ (v' ▷ Y' ≫ W' ◁ u') ⊗≫
          X ◁ cW ▷ X' ⊗≫ cX := by monoidal
    _ = _ := by
      rw [whisker_exchange]; monoidal

variable [BraidedCategory C]

/-- A crossing before the right-hand ends of two nested caps is the same crossing before the
left-hand ends, with the caps nested the other way. -/
theorem crossing_nestCap {X X' W W' : C} (cX : X ⊗ X' ⟶ 𝟙_ C) (cW : W ⊗ W' ⟶ 𝟙_ C) :
    (X ⊗ W) ◁ (β_ X' W').hom ≫ nestCap cX cW =
      (β_ X W).hom ▷ (X' ⊗ W') ≫ nestCap cW cX := by
  have hl : (β_ X W).hom ▷ X' ⊗≫ W ◁ cX ⊗≫ 𝟙 W =
      𝟙 _ ⊗≫ X ◁ (β_ X' W).inv ⊗≫ cX ▷ W ⊗≫ 𝟙 W := by
    have n := BraidedCategory.braiding_naturality_left cX W
    rw [BraidedCategory.braiding_tensor_left_hom, braiding_tensorUnit_left] at n
    calc
      _ = 𝟙 _ ⊗≫ X ◁ ((β_ X' W).inv ≫ (β_ X' W).hom) ⊗≫ (β_ X W).hom ▷ X' ⊗≫ W ◁ cX ⊗≫ 𝟙 W := by
        rw [Iso.inv_hom_id]; monoidal
      _ = 𝟙 _ ⊗≫ X ◁ (β_ X' W).inv ⊗≫ (((α_ X X' W).hom ≫ X ◁ (β_ X' W).hom ≫
            (α_ X W X').inv ≫ (β_ X W).hom ▷ X' ≫ (α_ W X X').hom) ≫ W ◁ cX) ⊗≫ 𝟙 W := by
        monoidal
      _ = _ := by
        rw [← n]; monoidal
  have hr : W ◁ (β_ X' W').hom ⊗≫ cW ▷ X' ⊗≫ 𝟙 X' =
      𝟙 _ ⊗≫ (β_ X' W).inv ▷ W' ⊗≫ X' ◁ cW ⊗≫ 𝟙 X' := by
    have n := BraidedCategory.braiding_naturality_right X' cW
    rw [BraidedCategory.braiding_tensor_right_hom, braiding_tensorUnit_right] at n
    calc
      _ = 𝟙 _ ⊗≫ ((β_ X' W).inv ≫ (β_ X' W).hom) ▷ W' ⊗≫ W ◁ (β_ X' W').hom ⊗≫ cW ▷ X' ⊗≫
            𝟙 X' := by
        rw [Iso.inv_hom_id]; monoidal
      _ = 𝟙 _ ⊗≫ (β_ X' W).inv ▷ W' ⊗≫ (((α_ X' W W').inv ≫ (β_ X' W).hom ▷ W' ≫
            (α_ W X' W').hom ≫ W ◁ (β_ X' W').hom ≫ (α_ W W' X').inv) ≫ cW ▷ X') ⊗≫ 𝟙 X' := by
        monoidal
      _ = _ := by
        rw [← n]; monoidal
  simp only [nestCap]
  calc
    _ = 𝟙 _ ⊗≫ X ◁ (W ◁ (β_ X' W').hom ⊗≫ cW ▷ X' ⊗≫ 𝟙 X') ⊗≫ cX := by monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (β_ X' W).inv ▷ W' ⊗≫ ((X ⊗ X') ◁ cW ≫ cX ▷ 𝟙_ C) ⊗≫ 𝟙 (𝟙_ C) := by
      rw [hr]; monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (β_ X' W).inv ▷ W' ⊗≫ cX ▷ (W ⊗ W') ⊗≫ cW := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (𝟙 ((X ⊗ W) ⊗ X') ⊗≫ X ◁ (β_ X' W).inv ⊗≫ cX ▷ W ⊗≫ 𝟙 W) ▷ W' ⊗≫ cW := by monoidal
    _ = _ := by
      rw [← hl]; monoidal

/-- The crossing lemma for vectors. -/
theorem pairVectors_crossing {X X' W W' : C} (cX : X ⊗ X' ⟶ 𝟙_ C) (cW : W ⊗ W' ⟶ 𝟙_ C)
    (f : 𝟙_ C ⟶ X ⊗ W) (h : 𝟙_ C ⟶ X' ⊗ W') :
    pairVectors (nestCap cX cW) f (h ≫ (β_ X' W').hom) =
      pairVectors (nestCap cW cX) (f ≫ (β_ X W).hom) h := by
  conv_lhs => rw [← Category.comp_id f]
  conv_rhs => rw [← Category.comp_id h]
  rw [← pairVectors_comp, ← pairVectors_comp, id_tensorHom, tensorHom_id, crossing_nestCap]

variable (θ : 𝟭 C ≅ 𝟭 C)

/-- The cap with its two ends exchanged by the twist and the braiding. -/
def turnCap {X X' : C} (c : X ⊗ X' ⟶ 𝟙_ C) : X' ⊗ X ⟶ 𝟙_ C :=
  θ.hom.app X' ▷ X ≫ (β_ X' X).hom ≫ c

/-- A cap that passes the twist from one end to the other. -/
def IsBalancedCap {X X' : C} (c : X ⊗ X' ⟶ 𝟙_ C) : Prop :=
  θ.hom.app X ▷ X' ≫ c = X ◁ θ.hom.app X' ≫ c

/-- A vector with its first factor turned in the plane to the end: the twist of the factor and the
braiding. -/
def turn {X W : C} (f : 𝟙_ C ⟶ X ⊗ W) : 𝟙_ C ⟶ W ⊗ X :=
  f ≫ θ.hom.app X ▷ W ≫ (β_ X W).hom

variable {θ} (hθ : IsTwist θ)

include hθ

/-- The twist fixes every vector. -/
theorem comp_twist {A : C} (f : 𝟙_ C ⟶ A) : f ≫ θ.hom.app A = f := by
  simpa [hθ.app_unit] using θ.hom.naturality f

/-- Pairings are symmetric for the turned cap. -/
theorem pairVectors_turnCap {X X' : C} (c : X ⊗ X' ⟶ 𝟙_ C) (f : 𝟙_ C ⟶ X) (g : 𝟙_ C ⟶ X') :
    pairVectors (turnCap θ c) g f = pairVectors c f g := by
  have h : (g ⊗ₘ f) ≫ θ.hom.app X' ▷ X = g ⊗ₘ f := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, comp_twist hθ, Category.comp_id]
  simp only [pairVectors, turnCap]
  rw [reassoc_of% h, BraidedCategory.braiding_naturality_assoc, braiding_tensorUnit_left]
  simp [← unitors_inv_equal]

/-- A cap turned twice is the cap. -/
theorem turnCap_turnCap {X X' : C} (c : X ⊗ X' ⟶ 𝟙_ C) : turnCap θ (turnCap θ c) = c := by
  have h : θ.hom.app (X ⊗ X') ≫ c = c := by
    simpa [hθ.app_unit] using (θ.hom.naturality c).symm
  conv_rhs => rw [← h, hθ X X']
  simp only [turnCap, Category.assoc]
  dsimp only [Functor.id_obj]
  rw [BraidedCategory.braiding_naturality_left_assoc, ← tensorHom_def'_assoc]
  have h3 := BraidedCategory.braiding_naturality (θ.hom.app X') (θ.hom.app X)
  simp only [Functor.id_obj] at h3
  rw [reassoc_of% h3]

/-- Turning both factors of a vector gives it back. -/
theorem turn_turn {X W : C} (f : 𝟙_ C ⟶ X ⊗ W) : turn θ (turn θ f) = f := by
  conv_rhs => rw [← comp_twist hθ f, hθ X W]
  simp only [turn, Category.assoc]
  congr 1
  dsimp only [Functor.id_obj]
  rw [← BraidedCategory.braiding_naturality_right_assoc, ← tensorHom_def_assoc]
  have h2 := BraidedCategory.braiding_naturality (θ.hom.app X) (θ.hom.app W)
  have h3 := BraidedCategory.braiding_naturality (θ.hom.app W) (θ.hom.app X)
  simp only [Functor.id_obj] at h2 h3
  rw [reassoc_of% h2, h3]

omit hθ in
/-- Turning is adjoint to turning, the caps changing places. -/
theorem pairVectors_turn {X X' W W' : C} {cX : X ⊗ X' ⟶ 𝟙_ C} (hX : IsBalancedCap θ cX)
    (cW : W ⊗ W' ⟶ 𝟙_ C) (f : 𝟙_ C ⟶ X ⊗ W) (h : 𝟙_ C ⟶ X' ⊗ W') :
    pairVectors (nestCap cX cW) f (turn θ h) = pairVectors (nestCap cW cX) (turn θ f) h := by
  have e : (θ.hom.app X ⊗ₘ 𝟙 X') ≫ cX = (𝟙 X ⊗ₘ θ.hom.app X') ≫ cX := by
    simpa only [tensorHom_id, id_tensorHom, IsBalancedCap] using hX
  have hr : ∀ g : 𝟙_ C ⟶ W' ⊗ X', pairVectors (nestCap cX cW) f (g ≫ W' ◁ θ.hom.app X') =
      pairVectors (nestCap cX cW) (f ≫ θ.hom.app X ▷ W) g := by
    intro g
    conv_lhs => rw [← Category.comp_id f]
    conv_rhs => rw [← Category.comp_id g]
    rw [← pairVectors_comp, ← pairVectors_comp]
    congr 1
    have := congrArg₂ nestCap e.symm
      (show (𝟙 W ⊗ₘ 𝟙 W') ≫ cW = (𝟙 W ⊗ₘ 𝟙 W') ≫ cW from rfl)
    rw [nestCap_comp, nestCap_comp] at this
    simpa using this
  rw [turn]
  dsimp only [Functor.id_obj]
  rw [BraidedCategory.braiding_naturality_left, ← Category.assoc, hr,
    pairVectors_crossing, Category.assoc]
  rfl

end TensorCat.Shadow
