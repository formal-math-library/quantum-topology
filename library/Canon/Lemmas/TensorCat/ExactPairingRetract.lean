/-
Exact pairings cut down to retracts.
-/
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# An exact pairing cuts down to retracts

Let `X'` be a dual of `X` in a monoidal category, with evaluation `ε` and coevaluation `η`. An
idempotent `e` of `X` has a mate `e'` on `X'`, determined by `(e' ⊗ 𝟙) ≫ ε = (𝟙 ⊗ e) ≫ ε`. When
`e` splits through `Y` and `e'` splits through `Y'`, the object `Y'` is a dual of `Y`
(`CategoryTheory.ExactPairing.nonempty_of_retract`): the evaluation is the restriction of `ε` to
`Y' ⊗ Y` and the coevaluation is `η` followed by the projection to `Y ⊗ Y'`. So where idempotents
split, a retract of an object with a dual has a dual
(`CategoryTheory.HasRightDual.nonempty_of_retract`,
`CategoryTheory.HasLeftDual.nonempty_of_retract`).
-/

universe v u

namespace CategoryTheory

open MonoidalCategory

/-- Let `X'` be a dual of `X`, let `Y` be a retract of `X` and `Y'` a retract of `X'`, and let the
idempotents `q ≫ i` of `X` and `q' ≫ i'` of `X'` be mates under the evaluation. Then `Y'` is a
dual of `Y`, with the evaluation `(i' ⊗ i) ≫ ε` and the coevaluation `η ≫ (q ⊗ q')`. -/
theorem ExactPairing.nonempty_of_retract {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {X X' Y Y' : C} [ExactPairing X X'] (i : Y ⟶ X) (q : X ⟶ Y) (i' : Y' ⟶ X') (q' : X' ⟶ Y')
    (hiq : i ≫ q = 𝟙 Y) (hiq' : i' ≫ q' = 𝟙 Y')
    (h : (q' ≫ i') ▷ X ≫ ε_ X X' = X' ◁ (q ≫ i) ≫ ε_ X X') :
    Nonempty (ExactPairing Y Y') := by
  -- the restricted evaluation absorbs a projection on either side
  have hA : q' ▷ Y ≫ Y' ◁ i ≫ i' ▷ X ≫ ε_ X X' = X' ◁ i ≫ ε_ X X' := by
    rw [← whisker_exchange_assoc, ← comp_whiskerRight_assoc, h, ← whiskerLeft_comp_assoc,
      ← Category.assoc, hiq, Category.id_comp]
  have hB : Y' ◁ q ≫ Y' ◁ i ≫ i' ▷ X ≫ ε_ X X' = i' ▷ X ≫ ε_ X X' := by
    rw [← whiskerLeft_comp_assoc, whisker_exchange_assoc, ← h, ← comp_whiskerRight_assoc,
      ← Category.assoc, hiq', Category.id_comp]
  refine ⟨{
    coevaluation' := η_ X X' ≫ q ▷ X' ≫ Y ◁ q'
    evaluation' := Y' ◁ i ≫ i' ▷ X ≫ ε_ X X'
    coevaluation_evaluation' := ?_
    evaluation_coevaluation' := ?_ }⟩
  · calc Y' ◁ (η_ X X' ≫ q ▷ X' ≫ Y ◁ q') ≫ (α_ Y' Y Y').inv ≫
          (Y' ◁ i ≫ i' ▷ X ≫ ε_ X X') ▷ Y'
        = Y' ◁ η_ X X' ≫ Y' ◁ (X ◁ q') ≫ (α_ Y' X Y').inv ≫
            (Y' ◁ q ≫ Y' ◁ i ≫ i' ▷ X ≫ ε_ X X') ▷ Y' := by
          rw [← whisker_exchange, whiskerLeft_comp, whiskerLeft_comp, Category.assoc,
            Category.assoc, associator_inv_naturality_middle_assoc, ← comp_whiskerRight]
      _ = Y' ◁ η_ X X' ≫ (α_ Y' X X').inv ≫ (i' ▷ X) ▷ X' ≫ ε_ X X' ▷ X' ≫ 𝟙_ C ◁ q' := by
          rw [hB, associator_inv_naturality_right_assoc, whisker_exchange, comp_whiskerRight,
            Category.assoc]
      _ = i' ▷ 𝟙_ C ≫ (X' ◁ η_ X X' ≫ (α_ X' X X').inv ≫ ε_ X X' ▷ X') ≫ 𝟙_ C ◁ q' := by
          rw [← associator_inv_naturality_left_assoc, whisker_exchange_assoc, Category.assoc,
            Category.assoc]
      _ = (ρ_ Y').hom ≫ (λ_ Y').inv := by
          rw [ExactPairing.coevaluation_evaluation, Category.assoc, rightUnitor_naturality_assoc,
            ← leftUnitor_inv_naturality, ← Category.assoc i', hiq', Category.id_comp]
  · calc (η_ X X' ≫ q ▷ X' ≫ Y ◁ q') ▷ Y ≫ (α_ Y Y' Y).hom ≫
          Y ◁ (Y' ◁ i ≫ i' ▷ X ≫ ε_ X X')
        = η_ X X' ▷ Y ≫ (q ▷ X') ▷ Y ≫ (α_ Y X' Y).hom ≫
            Y ◁ (q' ▷ Y ≫ Y' ◁ i ≫ i' ▷ X ≫ ε_ X X') := by
          rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc,
            associator_naturality_middle_assoc, ← whiskerLeft_comp]
      _ = η_ X X' ▷ Y ≫ (α_ X X' Y).hom ≫ X ◁ (X' ◁ i) ≫ X ◁ ε_ X X' ≫ q ▷ 𝟙_ C := by
          rw [hA, associator_naturality_left_assoc, ← whisker_exchange, whiskerLeft_comp,
            Category.assoc]
      _ = 𝟙_ C ◁ i ≫ (η_ X X' ▷ X ≫ (α_ X X' X).hom ≫ X ◁ ε_ X X') ≫ q ▷ 𝟙_ C := by
          rw [← associator_naturality_right_assoc, ← whisker_exchange_assoc, Category.assoc,
            Category.assoc]
      _ = (λ_ Y).hom ≫ (ρ_ Y).inv := by
          rw [ExactPairing.evaluation_coevaluation, Category.assoc, leftUnitor_naturality_assoc,
            ← rightUnitor_inv_naturality, ← Category.assoc i, hiq, Category.id_comp]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [IsIdempotentComplete C]

/-- In a monoidal category where idempotents split, a retract of an object with a right dual
has a right dual: the image of the mate of the idempotent. -/
theorem HasRightDual.nonempty_of_retract {X Z : C} [HasRightDual Z] (i : X ⟶ Z) (r : Z ⟶ X)
    (hir : i ≫ r = 𝟙 X) : Nonempty (HasRightDual X) := by
  have he : ((r ≫ i)ᘁ) ≫ ((r ≫ i)ᘁ) = (r ≫ i)ᘁ := by
    rw [← comp_rightAdjointMate, Category.assoc, reassoc_of% hir]
  obtain ⟨Y, i', r', h1, h2⟩ := IsIdempotentComplete.idempotents_split _ _ he
  obtain ⟨e⟩ := ExactPairing.nonempty_of_retract i r i' r' hir h1
    (by rw [h2]; exact rightAdjointMate_comp_evaluation _)
  exact ⟨⟨Y⟩⟩

/-- In a monoidal category where idempotents split, a retract of an object with a left dual
has a left dual: the image of the mate of the idempotent. -/
theorem HasLeftDual.nonempty_of_retract {X Z : C} [HasLeftDual Z] (i : X ⟶ Z) (r : Z ⟶ X)
    (hir : i ≫ r = 𝟙 X) : Nonempty (HasLeftDual X) := by
  have he : (ᘁ(r ≫ i)) ≫ (ᘁ(r ≫ i)) = ᘁ(r ≫ i) := by
    rw [← comp_leftAdjointMate, Category.assoc, reassoc_of% hir]
  obtain ⟨Y, i', r', h1, h2⟩ := IsIdempotentComplete.idempotents_split _ _ he
  obtain ⟨e⟩ := ExactPairing.nonempty_of_retract i' r' i r h1 hir
    (by rw [h2]; exact (leftAdjointMate_comp_evaluation _).symm)
  exact ⟨⟨Y⟩⟩

end CategoryTheory
