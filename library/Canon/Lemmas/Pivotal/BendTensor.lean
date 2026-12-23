/-
Strands bent twice: the bends of a tensor product are the bends of its factors, shuffled.
-/
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# Bends of a tensor product

For a dual pair `(X, Y)` the strand `X` can be bent to three parallel strands `X ⊗ Y ⊗ X` by a
lower arc (`Pivotal.bendL`), and three such strands can be joined to one by an upper arc
(`Pivotal.unbendL`); likewise for the strand `Y`. In a braided category the bends of `X ⊗ X₂` are
those of `X` and `X₂` side by side, followed by a braiding that brings the six strands into their
order.

## Main definitions and results

* `Pivotal.bendL`, `Pivotal.unbendL`, `Pivotal.bendR`, `Pivotal.unbendR`: the bends.
* `Pivotal.shuffleL`, `Pivotal.shuffleR`: the braidings of the six strands.
* `Pivotal.bendL_tensor`, `Pivotal.unbendL_tensor`, `Pivotal.bendR_tensor`,
  `Pivotal.unbendR_tensor`: the bends of a tensor product.
-/

open CategoryTheory MonoidalCategory

namespace Pivotal

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A lower arc on the left of the strand `X` makes three strands of it. -/
def bendL (X Y : C) [ExactPairing X Y] : X ⟶ X ⊗ Y ⊗ X :=
  (λ_ X).inv ≫ η_ X Y ▷ X ≫ (α_ X Y X).hom

/-- An upper arc joins the last two of the three strands `X`, `Y`, `X`. -/
def unbendL (X Y : C) [ExactPairing X Y] : X ⊗ Y ⊗ X ⟶ X :=
  X ◁ ε_ X Y ≫ (ρ_ X).hom

/-- A lower arc on the right of the strand `Y` makes three strands of it. -/
def bendR (X Y : C) [ExactPairing X Y] : Y ⟶ Y ⊗ X ⊗ Y :=
  (ρ_ Y).inv ≫ Y ◁ η_ X Y

/-- An upper arc joins the first two of the three strands `Y`, `X`, `Y`. -/
def unbendR (X Y : C) [ExactPairing X Y] : Y ⊗ X ⊗ Y ⟶ Y :=
  (α_ Y X Y).inv ≫ ε_ X Y ▷ Y ≫ (λ_ Y).hom

/-- The bend of the empty strand is undone by its inverse bend. -/
theorem bendL_unit_comp_unbendL_unit :
    bendL (𝟙_ C) (𝟙_ C) ≫ unbendL (𝟙_ C) (𝟙_ C) = 𝟙 (𝟙_ C) := by
  rw [show bendL (𝟙_ C) (𝟙_ C) = (λ_ _).inv ≫ (ρ_ (𝟙_ C)).inv ▷ 𝟙_ C ≫ (α_ _ _ _).hom from rfl,
    show unbendL (𝟙_ C) (𝟙_ C) = 𝟙_ C ◁ (ρ_ (𝟙_ C)).hom ≫ (ρ_ _).hom from rfl]
  monoidal

/-- The right bend of the empty strand is undone by its inverse bend. -/
theorem bendR_unit_comp_unbendR_unit :
    bendR (𝟙_ C) (𝟙_ C) ≫ unbendR (𝟙_ C) (𝟙_ C) = 𝟙 (𝟙_ C) := by
  rw [show bendR (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ (ρ_ (𝟙_ C)).inv from rfl,
    show unbendR (𝟙_ C) (𝟙_ C) = (α_ _ _ _).inv ≫ (ρ_ (𝟙_ C)).hom ▷ 𝟙_ C ≫ (λ_ _).hom from rfl]
  monoidal

variable [BraidedCategory C]

/-- The braiding that moves the strands `X₂`, `Y₂` to the left past the strands `Y`, `X`. -/
def shuffleL (X Y X₂ Y₂ : C) :
    (X ⊗ Y ⊗ X) ⊗ (X₂ ⊗ Y₂ ⊗ X₂) ⟶ (X ⊗ X₂) ⊗ (Y₂ ⊗ Y) ⊗ (X ⊗ X₂) :=
  (α_ X (Y ⊗ X) (X₂ ⊗ Y₂ ⊗ X₂)).hom ≫
    X ◁ ((Y ⊗ X) ◁ (α_ X₂ Y₂ X₂).inv ≫ (α_ (Y ⊗ X) (X₂ ⊗ Y₂) X₂).inv ≫
      (β_ (Y ⊗ X) (X₂ ⊗ Y₂)).hom ▷ X₂ ≫ (α_ (X₂ ⊗ Y₂) (Y ⊗ X) X₂).hom ≫
      (α_ X₂ Y₂ ((Y ⊗ X) ⊗ X₂)).hom ≫ X₂ ◁ (Y₂ ◁ (α_ Y X X₂).hom ≫ (α_ Y₂ Y (X ⊗ X₂)).inv)) ≫
    (α_ X X₂ ((Y₂ ⊗ Y) ⊗ (X ⊗ X₂))).inv

instance (X Y X₂ Y₂ : C) : IsIso (shuffleL X Y X₂ Y₂) := by
  unfold shuffleL
  infer_instance

/-- The bend of two parallel strands is the two bends side by side, shuffled. -/
theorem bendL_tensor (X Y X₂ Y₂ : C) [ExactPairing X Y] [ExactPairing X₂ Y₂] :
    (bendL X Y ⊗ₘ bendL X₂ Y₂) ≫ shuffleL X Y X₂ Y₂ = bendL (X ⊗ X₂) (Y₂ ⊗ Y) := by
  have h := BraidedCategory.braiding_naturality_right (Y ⊗ X) (η_ X₂ Y₂)
  rw [braiding_tensorUnit_right] at h
  calc _ = 𝟙 _ ⊗≫ η_ X Y ▷ (X ⊗ X₂) ⊗≫
        X ◁ (((Y ⊗ X) ◁ η_ X₂ Y₂ ≫ (β_ (Y ⊗ X) (X₂ ⊗ Y₂)).hom) ▷ X₂) ⊗≫ 𝟙 _ := by
        rw [bendL, bendL, shuffleL, tensorHom_def]
        monoidal
    _ = _ := by
        rw [h, bendL, ExactPairing.tensor_coevaluation]
        monoidal

/-- Shuffled strands are joined as two parallel strands exactly as they are joined one by one. -/
theorem unbendL_tensor (X Y X₂ Y₂ : C) [ExactPairing X Y] [ExactPairing X₂ Y₂] :
    shuffleL X Y X₂ Y₂ ≫ unbendL (X ⊗ X₂) (Y₂ ⊗ Y) = unbendL X Y ⊗ₘ unbendL X₂ Y₂ := by
  have h := BraidedCategory.braiding_naturality_left (ε_ X Y) (X₂ ⊗ Y₂)
  rw [braiding_tensorUnit_left] at h
  calc _ = 𝟙 _ ⊗≫ X ◁ (((β_ (Y ⊗ X) (X₂ ⊗ Y₂)).hom ≫ (X₂ ⊗ Y₂) ◁ ε_ X Y) ▷ X₂) ⊗≫
        (X ⊗ X₂) ◁ ε_ X₂ Y₂ ⊗≫ 𝟙 _ := by
        rw [unbendL, shuffleL, ExactPairing.tensor_evaluation]
        monoidal
    _ = _ := by
        rw [← h, unbendL, unbendL, tensorHom_def]
        monoidal

/-- The braiding that moves the strands `Y`, `X` to the left past the strands `X₂`, `Y₂`. -/
def shuffleR (X Y X₂ Y₂ : C) :
    (Y₂ ⊗ X₂ ⊗ Y₂) ⊗ (Y ⊗ X ⊗ Y) ⟶ (Y₂ ⊗ Y) ⊗ (X ⊗ X₂) ⊗ (Y₂ ⊗ Y) :=
  (α_ Y₂ (X₂ ⊗ Y₂) (Y ⊗ X ⊗ Y)).hom ≫
    Y₂ ◁ ((X₂ ⊗ Y₂) ◁ (α_ Y X Y).inv ≫ (α_ (X₂ ⊗ Y₂) (Y ⊗ X) Y).inv ≫
      (β_ (X₂ ⊗ Y₂) (Y ⊗ X)).hom ▷ Y ≫ (α_ (Y ⊗ X) (X₂ ⊗ Y₂) Y).hom ≫
      (α_ Y X ((X₂ ⊗ Y₂) ⊗ Y)).hom ≫ Y ◁ (X ◁ (α_ X₂ Y₂ Y).hom ≫ (α_ X X₂ (Y₂ ⊗ Y)).inv)) ≫
    (α_ Y₂ Y ((X ⊗ X₂) ⊗ (Y₂ ⊗ Y))).inv

instance (X Y X₂ Y₂ : C) : IsIso (shuffleR X Y X₂ Y₂) := by
  unfold shuffleR
  infer_instance

/-- The right bend of two parallel strands is the two right bends side by side, shuffled. -/
theorem bendR_tensor (X Y X₂ Y₂ : C) [ExactPairing X Y] [ExactPairing X₂ Y₂] :
    (bendR X₂ Y₂ ⊗ₘ bendR X Y) ≫ shuffleR X Y X₂ Y₂ = bendR (X ⊗ X₂) (Y₂ ⊗ Y) := by
  have h := BraidedCategory.braiding_naturality_left (η_ X₂ Y₂) (Y ⊗ X)
  rw [braiding_tensorUnit_left] at h
  calc _ = 𝟙 _ ⊗≫ (Y₂ ⊗ Y) ◁ η_ X Y ⊗≫
        Y₂ ◁ ((η_ X₂ Y₂ ▷ (Y ⊗ X) ≫ (β_ (X₂ ⊗ Y₂) (Y ⊗ X)).hom) ▷ Y) ⊗≫ 𝟙 _ := by
        rw [bendR, bendR, shuffleR, tensorHom_def']
        monoidal
    _ = _ := by
        rw [h, bendR, ExactPairing.tensor_coevaluation]
        monoidal

/-- Shuffled strands are joined on the left as two parallel strands exactly as they are joined one
by one. -/
theorem unbendR_tensor (X Y X₂ Y₂ : C) [ExactPairing X Y] [ExactPairing X₂ Y₂] :
    shuffleR X Y X₂ Y₂ ≫ unbendR (X ⊗ X₂) (Y₂ ⊗ Y) = unbendR X₂ Y₂ ⊗ₘ unbendR X Y := by
  have h := BraidedCategory.braiding_naturality_right (X₂ ⊗ Y₂) (ε_ X Y)
  rw [braiding_tensorUnit_right] at h
  calc _ = 𝟙 _ ⊗≫ Y₂ ◁ (((β_ (X₂ ⊗ Y₂) (Y ⊗ X)).hom ≫ ε_ X Y ▷ (X₂ ⊗ Y₂)) ▷ Y) ⊗≫
        ε_ X₂ Y₂ ▷ (Y₂ ⊗ Y) ⊗≫ 𝟙 _ := by
        rw [unbendR, shuffleR, ExactPairing.tensor_evaluation]
        monoidal
    _ = _ := by
        rw [← h, unbendR, unbendR, tensorHom_def']
        monoidal

end Pivotal
