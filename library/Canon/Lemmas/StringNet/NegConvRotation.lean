import Canon.Lemmas.StringNet.ContractDress
import Canon.Lemmas.StringNet.LoopCompose
import Canon.Lemmas.TensorCat.PivotalDim

/-!
# The identification of a dual strand between loops, bent round to the other side

The identification `StringNet.negConv T Z H` of `(Tᘁ ⊗ Zᘁ) ⊗ H` with the dual of
`(Hᘁ ⊗ Z) ⊗ T` is defined as the mate of a pairing in which the dual stands on the left:
followed by the evaluation it is `StringNet.negPairing T Z H`. In a pivotal category the dual
of an object is a dual on the other side as well, through `StringNet.pivotalEvaluation`. This
file computes the pairing that `StringNet.negConv` gives on that side: the three pairs of
strands are contracted from the inside to the outside, the strands of colours `T` and `Z` by
their pivotal evaluations and those of colour `H` by the evaluation of `H`
(`StringNet.negConv_whiskerLeft_comp_pivotalEvaluation`).

The proof writes `StringNet.negConv` through the pivotal isomorphism of `H` and the
identifications of the dual of a tensor product with the product of the duals
(`StringNet.negConv_eq`).
-/

universe v u

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous

section Rigid

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The evaluation of a tensor product, read through the inverse of the identification of the
dual of a tensor product with the product of the duals, contracts the first factor and then
the second. -/
theorem rightDualTensorIso_inv_comp_evaluation (X Y : C) :
    (rightDualTensorIso X Y).inv ▷ (X ⊗ Y) ≫ ε_ (X ⊗ Y) ((X ⊗ Y)ᘁ : C) =
      nestEval (ε_ Y (Yᘁ : C)) (ε_ X (Xᘁ : C)) := by
  rw [← rightDualTensorIso_comp_nestEval, ← comp_whiskerRight_assoc, Iso.inv_hom_id,
    id_whiskerRight, Category.id_comp]

end Rigid

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The pivotal evaluation of a dual `Hᘁ`, read through the pivotal isomorphism of `H`, is the
evaluation of `H`. -/
theorem whiskerLeft_pivotalIso_hom_comp_pivotalEvaluation (H : C) :
    (Hᘁ : C) ◁ (PivotalCategoryB.pivotalIso H).hom ≫ pivotalEvaluation (Hᘁ : C) =
      ε_ H (Hᘁ : C) := by
  dsimp only [pivotalEvaluation]
  rw [whisker_exchange_assoc, ← rightAdjointMate_comp_evaluation, ← comp_whiskerRight_assoc,
    PivotalCategoryB.pivotalIso_rightDual_hom_comp, id_whiskerRight, Category.id_comp]

/-- The morphism from `Zᘁ ⊗ H` to the dual of `Hᘁ ⊗ Z` given by the pivotal isomorphism of
`H`, followed by the evaluation, contracts the strands of colour `H` by the pivotal evaluation
and then those of colour `Z`. -/
theorem pivotalIso_rightDualTensorIso_inv_whiskerRight_comp_evaluation (Z H : C) :
    ((Zᘁ : C) ◁ (PivotalCategoryB.pivotalIso H).hom ≫ (rightDualTensorIso (Hᘁ : C) Z).inv) ▷
          ((Hᘁ : C) ⊗ Z) ≫ ε_ ((Hᘁ : C) ⊗ Z) (((Hᘁ : C) ⊗ Z)ᘁ : C) =
      𝟙 _ ⊗≫ (Zᘁ : C) ◁ pivotalEvaluation H ▷ Z ⊗≫ ε_ Z (Zᘁ : C) := by
  rw [comp_whiskerRight, Category.assoc, rightDualTensorIso_inv_comp_evaluation]
  dsimp only [nestEval, pivotalEvaluation]
  monoidal

/-- The morphism from `Zᘁ ⊗ H` to the dual of `Hᘁ ⊗ Z` given by the pivotal isomorphism of
`H`, followed by the pivotal evaluation, contracts the strands of colour `Z` by the pivotal
evaluation and then those of colour `H` by the evaluation. -/
theorem whiskerLeft_pivotalIso_rightDualTensorIso_inv_comp_pivotalEvaluation (Z H : C) :
    ((Hᘁ : C) ⊗ Z) ◁ ((Zᘁ : C) ◁ (PivotalCategoryB.pivotalIso H).hom ≫
          (rightDualTensorIso (Hᘁ : C) Z).inv) ≫ pivotalEvaluation ((Hᘁ : C) ⊗ Z) =
      nestEval (ε_ H (Hᘁ : C)) (pivotalEvaluation Z) := by
  calc
    _ = 𝟙 _ ⊗≫ (Hᘁ : C) ◁ ((Z ⊗ (Zᘁ : C)) ◁ (PivotalCategoryB.pivotalIso H).hom ≫
          pivotalEvaluation Z ▷ (((Hᘁ : C)ᘁ : C))) ⊗≫ pivotalEvaluation (Hᘁ : C) := by
      rw [MonoidalCategory.whiskerLeft_comp, Category.assoc,
        rightDualTensorIso_inv_comp_pivotalEvaluation]
      monoidal
    _ = 𝟙 _ ⊗≫ (Hᘁ : C) ◁ (pivotalEvaluation Z ▷ H) ⊗≫
          ((Hᘁ : C) ◁ (PivotalCategoryB.pivotalIso H).hom ≫ pivotalEvaluation (Hᘁ : C)) := by
      rw [whisker_exchange]
      monoidal
    _ = _ := by
      rw [whiskerLeft_pivotalIso_hom_comp_pivotalEvaluation]
      dsimp only [nestEval]
      monoidal

/-- The identification `negConv` is the pivotal isomorphism of `H`, followed by the
identifications of the product of the duals with the dual of the product, for `Hᘁ ⊗ Z` and
then for `(Hᘁ ⊗ Z) ⊗ T`. -/
theorem negConv_eq (T Z H : C) :
    negConv T Z H =
      (α_ (Tᘁ : C) (Zᘁ : C) H).hom ≫
        (Tᘁ : C) ◁ ((Zᘁ : C) ◁ (PivotalCategoryB.pivotalIso H).hom ≫
          (rightDualTensorIso (Hᘁ : C) Z).inv) ≫
        (rightDualTensorIso ((Hᘁ : C) ⊗ Z) T).inv := by
  apply Pivotal.RigidDuals.eq_of_whiskerRight_comp_evaluation_eq (B := ((Hᘁ : C) ⊗ Z) ⊗ T)
  rw [negConv_whiskerRight_comp_evaluation, negPairing_eq]
  symm
  calc
    _ = 𝟙 _ ⊗≫ (Tᘁ : C) ◁ (((Zᘁ : C) ◁ (PivotalCategoryB.pivotalIso H).hom ≫
          (rightDualTensorIso (Hᘁ : C) Z).inv) ▷ ((Hᘁ : C) ⊗ Z) ≫
          ε_ ((Hᘁ : C) ⊗ Z) (((Hᘁ : C) ⊗ Z)ᘁ : C)) ▷ T ⊗≫ ε_ T (Tᘁ : C) := by
      rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc,
        rightDualTensorIso_inv_comp_evaluation]
      dsimp only [nestEval]
      monoidal
    _ = _ := by
      rw [pivotalIso_rightDualTensorIso_inv_whiskerRight_comp_evaluation]
      monoidal

/-- The identification `negConv`, followed by the pivotal evaluation, is the pairing that
contracts the three pairs of strands from the inside to the outside: the strands of colours `T`
and `Z` by their pivotal evaluations and the strands of colour `H` by the evaluation. -/
theorem negConv_whiskerLeft_comp_pivotalEvaluation (T Z H : C) :
    (((Hᘁ : C) ⊗ Z) ⊗ T) ◁ negConv T Z H ≫ pivotalEvaluation (((Hᘁ : C) ⊗ Z) ⊗ T) =
      nestPairing (pivotalEvaluation T) (pivotalEvaluation Z) (ε_ H (Hᘁ : C)) := by
  calc
    _ = 𝟙 _ ⊗≫ ((Hᘁ : C) ⊗ Z) ◁ ((T ⊗ (Tᘁ : C)) ◁ ((Zᘁ : C) ◁
            (PivotalCategoryB.pivotalIso H).hom ≫ (rightDualTensorIso (Hᘁ : C) Z).inv) ≫
          pivotalEvaluation T ▷ ((((Hᘁ : C) ⊗ Z)ᘁ : C))) ⊗≫
          pivotalEvaluation ((Hᘁ : C) ⊗ Z) := by
      rw [negConv_eq, MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp,
        Category.assoc, Category.assoc, rightDualTensorIso_inv_comp_pivotalEvaluation]
      monoidal
    _ = 𝟙 _ ⊗≫ ((Hᘁ : C) ⊗ Z) ◁ (pivotalEvaluation T ▷ ((Zᘁ : C) ⊗ H)) ⊗≫
          (((Hᘁ : C) ⊗ Z) ◁ ((Zᘁ : C) ◁ (PivotalCategoryB.pivotalIso H).hom ≫
            (rightDualTensorIso (Hᘁ : C) Z).inv) ≫ pivotalEvaluation ((Hᘁ : C) ⊗ Z)) := by
      rw [whisker_exchange]
      monoidal
    _ = _ := by
      rw [whiskerLeft_pivotalIso_rightDualTensorIso_inv_comp_pivotalEvaluation]
      dsimp only [nestPairing, nestEval]
      monoidal

end StringNet
