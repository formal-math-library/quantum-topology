/-
Mates of braidings: with respect to the tensor pairings, the mate of the braiding of two
objects is the braiding of their duals.
-/
import Canon.Lemmas.Center.Mate
import Canon.Lemmas.Pivotal.Twist

/-!
# Mates of braidings

Let `(X, X')` and `(Y, Y')` be exact pairings in a braided monoidal category. The tensor
products `X ⊗ Y` and `Y ⊗ X` have the duals `Y' ⊗ X'` and `X' ⊗ Y'` (Mathlib's
`ExactPairing.tensor`).

* `Pivotal.rightMate_braiding`: the mate of the braiding `X ⊗ Y ⟶ Y ⊗ X` is the braiding
  `X' ⊗ Y' ⟶ Y' ⊗ X'` of the duals.
* `Pivotal.rightMate_monodromy`: the mate of the double braiding of `X` and `Y` is the double
  braiding of `Y'` and `X'`.

The braiding also closes an endomorphism `g` of `X` to an endomorphism of the unit object,
`𝟙 ⟶ X ⊗ X' ⟶ X ⊗ X' ⟶ 𝟙`, with the swapped evaluation `Pivotal.swapEvaluation` at the end.

* `Pivotal.coevaluation_comp_swapEvaluation_eq`: this closure does not depend on the dual `X'`.
* `Pivotal.coevaluation_comp_rightMate_comp_swapEvaluation`: the closure of the mate of `g`, an
  endomorphism of `X'` whose dual is `X` by the swapped pairing, is the closure of `g`.
* `Pivotal.rightMate_eq_of_comm`: the mate of an endomorphism with respect to another dual.
-/

open CategoryTheory MonoidalCategory BraidedCategory

universe v u

namespace Pivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A morphism into a right dual object is determined by its pairing with the evaluation. -/
theorem eq_of_whiskerRight_comp_evaluation_eq {X X' W : C} [ExactPairing X X'] {g g' : W ⟶ X'}
    (h : g ▷ X ≫ ε_ X X' = g' ▷ X ≫ ε_ X X') : g = g' := by
  have key : ∀ g : W ⟶ X', g = (ρ_ W).inv ≫ W ◁ η_ X X' ≫ (α_ W X X').inv ≫
      (g ▷ X ≫ ε_ X X') ▷ X' ≫ (λ_ X').hom := by
    intro g
    symm
    calc
      _ = 𝟙 _ ⊗≫ (W ◁ η_ X X' ≫ g ▷ (X ⊗ X')) ⊗≫ ε_ X X' ▷ X' ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ g ⊗≫ (X' ◁ η_ X X' ⊗≫ ε_ X X' ▷ X') ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
      _ = g := by rw [ExactPairing.coevaluation_evaluation'']; monoidal
  rw [key g, key g', h]

/-- The mate with respect to another dual: if `t'` is the mate of `t` with respect to the dual
`X'`, and `t''` corresponds to `t'` under the comparison morphism `X'' ⟶ X'` of the duals, then
`t''` is the mate of `t` with respect to the dual `X''`. -/
theorem rightMate_eq_of_comm (X X' X'' : C) [ExactPairing X X'] [ExactPairing X X'']
    (t : X ⟶ X) (t' : X' ⟶ X') (t'' : X'' ⟶ X'') (h : rightMate X X' X X' t = t')
    (hn : t'' ≫ rightMate X X' X X'' (𝟙 X) = rightMate X X' X X'' (𝟙 X) ≫ t') :
    rightMate X X'' X X'' t = t'' := by
  have h2 := rightMate_evaluation X X' X X'' (𝟙 X)
  rw [whiskerLeft_id, Category.id_comp] at h2
  apply eq_of_whiskerRight_comp_evaluation_eq (X := X) (X' := X'')
  rw [rightMate_evaluation X X'' X X'' t]
  symm
  calc
    _ = (t'' ≫ rightMate X X' X X'' (𝟙 X)) ▷ X ≫ ε_ X X' := by
      rw [← h2, comp_whiskerRight, Category.assoc]
    _ = rightMate X X' X X'' (𝟙 X) ▷ X ≫ (rightMate X X' X X' t ▷ X ≫ ε_ X X') := by
      rw [hn, ← h, comp_whiskerRight, Category.assoc]
    _ = (rightMate X X' X X'' (𝟙 X) ▷ X ≫ X' ◁ t) ≫ ε_ X X' := by
      rw [rightMate_evaluation X X' X X' t, Category.assoc]
    _ = _ := by
      rw [← whisker_exchange, Category.assoc, h2]

variable [BraidedCategory C]

/-- A strand `Y` crossing a morphism `e : A ⊗ B ⟶ 𝟙` from the left: braiding `A` over `Y` and
then applying `e` is the same as braiding `B` under `Y` first. -/
theorem braiding_whiskerRight_comp_cap (A B Y : C) (e : A ⊗ B ⟶ 𝟙_ C) :
    (β_ A Y).hom ▷ B ≫ (α_ Y A B).hom ≫ Y ◁ e ≫ (ρ_ Y).hom =
      (α_ A Y B).hom ≫ A ◁ (β_ B Y).inv ≫ (α_ A B Y).inv ≫ e ▷ Y ≫ (λ_ Y).hom := by
  have h1 : e ▷ Y ≫ (λ_ Y).hom = (β_ (A ⊗ B) Y).hom ≫ Y ◁ e ≫ (ρ_ Y).hom := by
    rw [← braiding_rightUnitor, braiding_naturality_left_assoc]
  rw [h1, braiding_tensor_left_hom]
  simp

/-- The mate of the braiding of `X` and `Y`, with respect to the tensor pairings, is the
braiding of the duals. -/
theorem rightMate_braiding (X X' Y Y' : C) [ExactPairing X X'] [ExactPairing Y Y'] :
    rightMate (X ⊗ Y) (Y' ⊗ X') (Y ⊗ X) (X' ⊗ Y') (β_ X Y).hom = (β_ X' Y').hom := by
  have h1 := whiskerLeft_braiding_comp_cap Y' Y X (ε_ Y Y')
  have h2 := braiding_whiskerRight_comp_cap X' X Y' (ε_ X X')
  apply eq_of_whiskerRight_comp_evaluation_eq (X := X ⊗ Y) (X' := Y' ⊗ X')
  rw [rightMate_evaluation (X ⊗ Y) (Y' ⊗ X') (Y ⊗ X) (X' ⊗ Y') (β_ X Y).hom,
    ExactPairing.tensor_evaluation, ExactPairing.tensor_evaluation]
  calc
    _ = 𝟙 _ ⊗≫ X' ◁ (Y' ◁ (β_ X Y).hom ≫ (α_ Y' Y X).inv ≫ ε_ Y Y' ▷ X ≫ (λ_ X).hom) ⊗≫
          ε_ X X' := by
      monoidal
    _ = 𝟙 _ ⊗≫ X' ◁ (β_ X Y').inv ▷ Y ⊗≫ ((X' ⊗ X) ◁ ε_ Y Y' ≫ ε_ X X' ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
      rw [h1]; monoidal
    _ = 𝟙 _ ⊗≫ X' ◁ (β_ X Y').inv ▷ Y ⊗≫ (ε_ X X' ▷ (Y' ⊗ Y) ≫ 𝟙_ C ◁ ε_ Y Y') ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ ((α_ X' Y' X).hom ≫ X' ◁ (β_ X Y').inv ≫ (α_ X' X Y').inv ≫ ε_ X X' ▷ Y' ≫
          (λ_ Y').hom) ▷ Y ⊗≫ ε_ Y Y' := by
      monoidal
    _ = _ := by
      rw [← h2]; monoidal

/-- The mate of the double braiding of `X` and `Y`, with respect to the tensor pairing, is the
double braiding of the duals `Y'` and `X'`. -/
theorem rightMate_monodromy (X X' Y Y' : C) [ExactPairing X X'] [ExactPairing Y Y'] :
    rightMate (X ⊗ Y) (Y' ⊗ X') (X ⊗ Y) (Y' ⊗ X') (monodromy X Y) = monodromy Y' X' := by
  dsimp only [monodromy]
  rw [CenterInduction.rightMate_comp (Y' := X' ⊗ Y'),
    rightMate_braiding X X' Y Y', rightMate_braiding Y Y' X X']

/-- The closure of an endomorphism `g` of `X` by the coevaluation and the swapped evaluation
does not depend on the right dual of `X`. -/
theorem coevaluation_comp_swapEvaluation_eq (X X' X'' : C) [ExactPairing X X']
    [ExactPairing X X''] (g : X ⟶ X) :
    η_ X X' ≫ g ▷ X' ≫ swapEvaluation X X' = η_ X X'' ≫ g ▷ X'' ≫ swapEvaluation X X'' := by
  have h1 := coevaluation_rightMate X X' X X'' (𝟙 X)
  have h2 := rightMate_evaluation X X' X X'' (𝟙 X)
  rw [id_whiskerRight, Category.comp_id] at h1
  rw [whiskerLeft_id, Category.id_comp] at h2
  symm
  dsimp only [swapEvaluation]
  calc
    _ = η_ X X'' ≫ g ▷ X'' ≫ ((β_ X X'').hom ≫ rightMate X X' X X'' (𝟙 X) ▷ X) ≫ ε_ X X' := by
      rw [← h2]; simp only [Category.assoc]
    _ = η_ X X'' ≫ (g ▷ X'' ≫ X ◁ rightMate X X' X X'' (𝟙 X)) ≫ (β_ X X').hom ≫ ε_ X X' := by
      rw [← braiding_naturality_right]; simp only [Category.assoc]
    _ = (η_ X X'' ≫ X ◁ rightMate X X' X X'' (𝟙 X)) ≫ g ▷ X' ≫ (β_ X X').hom ≫ ε_ X X' := by
      rw [← whisker_exchange]; simp only [Category.assoc]
    _ = _ := by rw [h1]

/-- The mate of an endomorphism `g` of `X` is an endomorphism of the dual `X'`, and `X` is a
dual of `X'` by the swapped pairing. The closure of the mate by that pairing and its swapped
evaluation is the closure of `g`. -/
theorem coevaluation_comp_rightMate_comp_swapEvaluation (X X' : C) [ExactPairing X X']
    (g : X ⟶ X) :
    (η_ X X' ≫ (β_ X' X).inv) ≫ rightMate X X' X X' g ▷ X ≫ (β_ X' X).hom ≫
        swapEvaluation X X' = η_ X X' ≫ g ▷ X' ≫ swapEvaluation X X' := by
  calc
    _ = η_ X X' ≫ ((β_ X' X).inv ≫ rightMate X X' X X' g ▷ X) ≫ (β_ X' X).hom ≫
          swapEvaluation X X' := by
      simp only [Category.assoc]
    _ = (η_ X X' ≫ X ◁ rightMate X X' X X' g) ≫ ((β_ X' X).inv ≫ (β_ X' X).hom) ≫
          swapEvaluation X X' := by
      rw [← braiding_inv_naturality_right]; simp only [Category.assoc]
    _ = _ := by
      rw [coevaluation_rightMate X X' X X' g, Iso.inv_hom_id, Category.id_comp, Category.assoc]

end Pivotal
