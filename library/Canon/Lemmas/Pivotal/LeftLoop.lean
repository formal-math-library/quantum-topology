/-
Loops on the left, and loops around tensor products of strands.
-/
import Canon.Lemmas.Pivotal.Braided

/-!
# Loops on the left and loops around tensor products

`Canon.Lemmas.Pivotal.Braided` encircles a strand `V` by a loop coloured `X` closed on the
right, `Pivotal.encircle X X' V`, and shows that this is multiplicative in the colour of the
loop. This file studies the dependence on the strand.

* `Pivotal.leftTrace_rightPartialTrace`: an endomorphism of `Y ⊗ X` may be closed first on the
  right over `X` and then on the left over `Y`, or in the other order.
* `Pivotal.encircleLeft Y Y' X`: the strand `X` encircled by a loop coloured `Y` closed on the
  left; `Pivotal.encircleLeft_tensor`: it is multiplicative in the colour.
* `Pivotal.leftTrace_encircle_tensor`: the trace of a loop coloured `X` around `Y ⊗ Z` is the
  trace on `X` of the composite of the loops coloured `Y` and `Z` around `X`. No pivotal or
  spherical structure is used: the two-sided duals are arbitrary, and the trace on `Y ⊗ Z` is
  the left one while the trace on `X` is the right one. This is the identity behind the
  non-spherical Verlinde formula, EGNO Lemma 8.19.5.
* `Pivotal.encircle_tensor_of_monodromy_left_eq_id`, `encircle_tensor_of_monodromy_right_eq_id`,
  `encircle_tensor_tensor`: a loop around `V ⊗ W` whose colour centralizes one of the two
  strands only encircles the other.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace Pivotal

section monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Closing the two strands of an endomorphism of `Y ⊗ X`, the strand `Y` on the left and the
strand `X` on the right, can be done in either order. -/
theorem leftTrace_rightPartialTrace (X X' Y Y' : C) [ExactPairing X X'] [ExactPairing X' X]
    [ExactPairing Y Y'] [ExactPairing Y' Y] (h : Y ⊗ X ⟶ Y ⊗ X) :
    leftTrace Y Y' (rightPartialTrace X X' h) = rightTrace X X' (leftPartialTrace Y Y' h) := by
  dsimp only [leftTrace, rightTrace, leftPartialTrace, rightPartialTrace]
  calc
    _ = 𝟙 _ ⊗≫ (η_ Y' Y ▷ 𝟙_ C ≫ (Y' ⊗ Y) ◁ η_ X X') ⊗≫ Y' ◁ h ▷ X' ⊗≫
          ((Y' ⊗ Y) ◁ ε_ X' X ≫ ε_ Y Y' ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ η_ X X' ≫ η_ Y' Y ▷ (X ⊗ X')) ⊗≫ Y' ◁ h ▷ X' ⊗≫
          (ε_ Y Y' ▷ (X ⊗ X') ≫ 𝟙_ C ◁ ε_ X' X) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, ← whisker_exchange]
    _ = _ := by
      monoidal

end monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The double braiding of a tensor product `Y ⊗ Z` with `X`, by the hexagon identities. -/
theorem monodromy_tensor_left (Y Z X : C) :
    (α_ Y Z X).inv ≫ monodromy (Y ⊗ Z) X ≫ (α_ Y Z X).hom =
      Y ◁ (β_ Z X).hom ≫ ((α_ Y X Z).inv ≫ monodromy Y X ▷ Z ≫ (α_ Y X Z).hom) ≫
        Y ◁ (β_ X Z).hom := by
  simp [monodromy]

/-- If the double braiding of `Y` with `X` is the identity, the double braiding of `Y ⊗ W`
with `X` is that of `W` with `X`. -/
theorem monodromy_tensor_left_of_eq_id {Y X : C} (h : monodromy Y X = 𝟙 (Y ⊗ X)) (W : C) :
    monodromy (Y ⊗ W) X = (α_ Y W X).hom ≫ Y ◁ monodromy W X ≫ (α_ Y W X).inv := by
  have h1 := monodromy_tensor_left Y W X
  rw [h] at h1
  have h2 : monodromy (Y ⊗ W) X =
      (α_ Y W X).hom ≫ ((α_ Y W X).inv ≫ monodromy (Y ⊗ W) X ≫ (α_ Y W X).hom) ≫
        (α_ Y W X).inv := by
    simp
  rw [h2, h1]
  simp [monodromy]

variable (X X' Y Y' Z Z' : C) [ExactPairing X X'] [ExactPairing X' X] [ExactPairing Y Y']
  [ExactPairing Y' Y] [ExactPairing Z Z'] [ExactPairing Z' Z]

/-- The endomorphism of `X` obtained by encircling the strand `X` with a loop coloured by `Y`
closed on the left: the left partial trace over `Y` of the double braiding on `Y ⊗ X`. -/
def encircleLeft (X : C) : X ⟶ X := leftPartialTrace Y Y' (monodromy Y X)

/-- A loop on the left coloured `Y ⊗ Z` (with the tensor pairings) is a loop coloured `Y`
followed by a loop coloured `Z`. -/
theorem encircleLeft_tensor (X : C) :
    encircleLeft (Y ⊗ Z) (Z' ⊗ Y') X = encircleLeft Y Y' X ≫ encircleLeft Z Z' X := by
  have h1 : leftPartialTrace Y Y' ((α_ Y Z X).inv ≫ monodromy (Y ⊗ Z) X ≫ (α_ Y Z X).hom) =
      (β_ Z X).hom ≫ encircleLeft Y Y' X ▷ Z ≫ (β_ X Z).hom := by
    rw [monodromy_tensor_left, leftPartialTrace_comp_left, leftPartialTrace_comp_right,
      leftPartialTrace_whiskerRight]
    rfl
  have h3 : (β_ Z X).hom ≫ encircleLeft Y Y' X ▷ Z ≫ (β_ X Z).hom =
      Z ◁ encircleLeft Y Y' X ≫ monodromy Z X := by
    simp [monodromy]
  rw [encircleLeft, leftPartialTrace_tensor, h1, h3, leftPartialTrace_comp_left]
  rfl

/-- The trace of the double braiding on `Y ⊗ X`, closing `Y` on the left and `X` on the right,
is the left trace of the loop coloured `X` around `Y` and the right trace of the loop coloured
`Y` around `X`. -/
theorem leftTrace_encircle :
    leftTrace Y Y' (encircle X X' Y) = rightTrace X X' (encircleLeft Y Y' X) :=
  leftTrace_rightPartialTrace X X' Y Y' (monodromy Y X)

/-- The left trace (for the tensor pairings) of a loop coloured `X` around a tensor product
`Y ⊗ Z` is the right trace on `X` of the composite of the loops coloured `Y` and `Z` around
`X`. -/
theorem leftTrace_encircle_tensor :
    leftTrace (Y ⊗ Z) (Z' ⊗ Y') (encircle X X' (Y ⊗ Z)) =
      rightTrace X X' (encircleLeft Y Y' X ≫ encircleLeft Z Z' X) := by
  rw [leftTrace_encircle, encircleLeft_tensor]

/-- A loop around `Y ⊗ W` whose colour `X` has trivial double braiding with `Y` only encircles
`W`. -/
theorem encircle_tensor_of_monodromy_left_eq_id (h : monodromy Y X = 𝟙 (Y ⊗ X)) (W : C) :
    encircle X X' (Y ⊗ W) = Y ◁ encircle X X' W := by
  dsimp only [encircle]
  rw [monodromy_tensor_left_of_eq_id h, rightPartialTrace_whiskerLeft]

/-- A loop around `Y ⊗ W` whose colour `X` has trivial double braiding with `W` only encircles
`Y`. -/
theorem encircle_tensor_of_monodromy_right_eq_id (Y : C) {W : C}
    (h : monodromy W X = 𝟙 (W ⊗ X)) :
    encircle X X' (Y ⊗ W) = encircle X X' Y ▷ W := by
  have h1 := encircle_naturality X X' (β_ Y W).hom
  rw [encircle_tensor_of_monodromy_left_eq_id X X' W h Y] at h1
  have h2 : encircle X X' (Y ⊗ W) =
      (encircle X X' (Y ⊗ W) ≫ (β_ Y W).hom) ≫ (β_ Y W).inv := by simp
  rw [h2, ← h1]
  simp

/-- Loops around a product of mutually centralizing factors: if `V` has trivial double
braiding with `Z` and `W` with `Y`, a loop coloured `Y ⊗ Z` (with the tensor pairings) around
`V ⊗ W` is the tensor product of the loop coloured `Y` around `V` and the loop coloured `Z`
around `W`. -/
theorem encircle_tensor_tensor {V W : C} (hVZ : monodromy V Z = 𝟙 (V ⊗ Z))
    (hWY : monodromy W Y = 𝟙 (W ⊗ Y)) :
    encircle (Y ⊗ Z) (Z' ⊗ Y') (V ⊗ W) = encircle Y Y' V ⊗ₘ encircle Z Z' W := by
  rw [encircle_tensor, encircle_tensor_of_monodromy_left_eq_id Z Z' V hVZ W,
    encircle_tensor_of_monodromy_right_eq_id Y Y' V hWY, tensorHom_def']

/-- A loop around a strand `V` that has trivial double braiding with its colour `X` is the
right dimension of `X`, acting on `V` as an endomorphism of the unit object. -/
theorem encircle_of_monodromy_eq_id {V : C} (h : monodromy V X = 𝟙 (V ⊗ X)) :
    encircle X X' V = (ρ_ V).inv ≫ V ◁ rightTrace X X' (𝟙 X) ≫ (ρ_ V).hom := by
  have h' := rightPartialTrace_tensorHom X X' (𝟙 V) (𝟙 X)
  rw [Category.id_comp] at h'
  rw [← h']
  simp [encircle, h]

end Pivotal
