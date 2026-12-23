/-
Moving the first tensor factor of a morphism out of the unit object to the last place.
-/
import Canon.Lemmas.Pivotal.Twist

/-!
# Turning a morphism out of the unit object

Let `V'` be a two-sided dual of `V` (`ExactPairing V V'` and `ExactPairing V' V`, with no
compatibility assumed between the two pairings). A morphism `f : 𝟙 ⟶ V ⊗ W` can be turned into a
morphism `𝟙 ⟶ W ⊗ V`: bend the `V` strand down to the left with the evaluation `V' ⊗ V ⟶ 𝟙`, and
bring it back up on the right with the coevaluation `𝟙 ⟶ V' ⊗ V`.

* `Pivotal.bendLeft V V' f`: the morphism `V' ⟶ W` that corresponds to `f` under the duality.
* `Pivotal.turn V V' f`: the turned morphism.
* `Pivotal.turn_comp_whiskerLeft`, `Pivotal.turn_comp_whiskerRight`: naturality in `W`, and in `V`
  for morphisms whose two mates agree.
* `Pivotal.turn_twistedSwap`: in a braided category, when the second pairing is the first one
  composed with the braiding and an automorphism `t` of `V`, turning is composition with the
  inverse braiding and the inverse of `t`.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace Pivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The morphism `V' ⟶ W` that corresponds to `f : 𝟙 ⟶ V ⊗ W` under the duality of `V` and
`V'`: the composite `V' ≅ V' ⊗ 𝟙 ⟶ V' ⊗ (V ⊗ W) ≅ (V' ⊗ V) ⊗ W ⟶ 𝟙 ⊗ W ≅ W`. -/
def bendLeft (V V' : C) [ExactPairing V V'] {W : C} (f : 𝟙_ C ⟶ V ⊗ W) : V' ⟶ W :=
  (ρ_ V').inv ≫ V' ◁ f ≫ (α_ V' V W).inv ≫ ε_ V V' ▷ W ≫ (λ_ W).hom

/-- Bending back recovers the morphism. -/
theorem coevaluation_comp_whiskerLeft_bendLeft (V V' : C) [ExactPairing V V'] {W : C}
    (f : 𝟙_ C ⟶ V ⊗ W) : η_ V V' ≫ V ◁ bendLeft V V' f = f := by
  dsimp only [bendLeft]
  calc
    _ = 𝟙 _ ⊗≫ (η_ V V' ▷ 𝟙_ C ≫ (V ⊗ V') ◁ f) ⊗≫ V ◁ ε_ V V' ▷ W ⊗≫ 𝟙 _ := by
      monoidal
    _ = f ⊗≫ (η_ V V' ▷ V ⊗≫ V ◁ ε_ V V') ▷ W ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by
      rw [ExactPairing.evaluation_coevaluation'']; monoidal

/-- Bending is natural in the second factor. -/
theorem bendLeft_comp_whiskerLeft (V V' : C) [ExactPairing V V'] {W W' : C}
    (f : 𝟙_ C ⟶ V ⊗ W) (h : W ⟶ W') :
    bendLeft V V' (f ≫ V ◁ h) = bendLeft V V' f ≫ h := by
  dsimp only [bendLeft]
  simp only [whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, leftUnitor_naturality]

/-- Bending a morphism composed with `g` on the first factor composes the bent morphism with
the right mate of `g`. -/
theorem bendLeft_comp_whiskerRight {V V' Y Y' : C} [ExactPairing V V'] [ExactPairing Y Y']
    {W : C} (f : 𝟙_ C ⟶ V ⊗ W) (g : V ⟶ Y) :
    bendLeft Y Y' (f ≫ g ▷ W) = rightMate V V' Y Y' g ≫ bendLeft V V' f := by
  have h := rightMate_evaluation V V' Y Y' g
  dsimp only [bendLeft]
  calc
    _ = (ρ_ Y').inv ≫ Y' ◁ f ≫ (α_ Y' V W).inv ≫ (Y' ◁ g ≫ ε_ Y Y') ▷ W ≫ (λ_ W).hom := by
      simp
    _ = (ρ_ Y').inv ≫ Y' ◁ f ≫ (α_ Y' V W).inv ≫
          (rightMate V V' Y Y' g ▷ V ≫ ε_ V V') ▷ W ≫ (λ_ W).hom := by
      rw [h]
    _ = _ := by
      rw [← cancel_epi (ρ_ Y').hom]
      simp only [comp_whiskerRight, Category.assoc, Iso.hom_inv_id_assoc]
      rw [← associator_inv_naturality_left_assoc, whisker_exchange_assoc,
        rightUnitor_inv_naturality_assoc, Iso.hom_inv_id_assoc]

/-- The turn of `f : 𝟙 ⟶ V ⊗ W` through a two-sided dual `V'` of `V`: the morphism
`𝟙 ⟶ V' ⊗ V ⟶ W ⊗ V` made of the coevaluation of the pairing `(V', V)` and, on the first
factor, the morphism `V' ⟶ W` that corresponds to `f` under the pairing `(V, V')`. -/
def turn (V V' : C) [ExactPairing V V'] [ExactPairing V' V] {W : C} (f : 𝟙_ C ⟶ V ⊗ W) :
    𝟙_ C ⟶ W ⊗ V :=
  η_ V' V ≫ bendLeft V V' f ▷ V

/-- Turning is natural in the second factor. -/
theorem turn_comp_whiskerLeft (V V' : C) [ExactPairing V V'] [ExactPairing V' V] {W W' : C}
    (f : 𝟙_ C ⟶ V ⊗ W) (h : W ⟶ W') :
    turn V V' (f ≫ V ◁ h) = turn V V' f ≫ h ▷ V := by
  simp [turn, bendLeft_comp_whiskerLeft]

/-- Turning is natural in the first factor, for morphisms whose two mates agree. -/
theorem turn_comp_whiskerRight {V V' Y Y' : C} [ExactPairing V V'] [ExactPairing V' V]
    [ExactPairing Y Y'] [ExactPairing Y' Y] {W : C}
    (f : 𝟙_ C ⟶ V ⊗ W) (g : V ⟶ Y) (hg : MatesAgree V V' Y Y' g) :
    turn Y Y' (f ≫ g ▷ W) = turn V V' f ≫ W ◁ g := by
  dsimp only [turn]
  rw [bendLeft_comp_whiskerRight (V' := V') f g, comp_whiskerRight, hg, ← Category.assoc,
    coevaluation_leftMate V V' Y Y' g, Category.assoc, Category.assoc, whisker_exchange]

section braided

variable [BraidedCategory C]

/-- In a braided category, when the pairing `(V', V)` is the pairing `(V, V')` composed with the
braiding and re-scaled by an automorphism `t` of `V`, turning a morphism `𝟙 ⟶ V ⊗ W` is composing
it with the inverse braiding `V ⊗ W ⟶ W ⊗ V` and with the inverse of `t`. -/
theorem turn_twistedSwap (V V' : C) [ExactPairing V V'] (t : V ≅ V) {W : C}
    (f : 𝟙_ C ⟶ V ⊗ W) :
    @turn C _ _ V V' _ (twistedSwap V V' t) W f = f ≫ (β_ W V).inv ≫ W ◁ t.inv := by
  dsimp only [turn]
  rw [twistedSwap_coevaluation]
  calc
    _ = η_ V V' ≫ ((β_ V' V).inv ≫ bendLeft V V' f ▷ V) ≫ W ◁ t.inv := by
      simp only [Category.assoc]
      rw [whisker_exchange]
    _ = (η_ V V' ≫ V ◁ bendLeft V V' f) ≫ (β_ W V).inv ≫ W ◁ t.inv := by
      rw [← BraidedCategory.braiding_inv_naturality_right]
      simp only [Category.assoc]
    _ = _ := by
      rw [coevaluation_comp_whiskerLeft_bendLeft]

end braided

end Pivotal
