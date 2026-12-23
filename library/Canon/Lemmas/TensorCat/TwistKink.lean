/-
The twist of a braided pivotal category and its inverse as kinks.
-/
import Canon.Lemmas.ModifiedTrace.TwistedDuality
import Canon.Lemmas.TensorCat.PivotalTrace
import Canon.Lemmas.TensorCat.PivotalTwistTrace

/-!
# The twist as a kink

Let `(X, X')` be an exact pairing in a braided monoidal category and `t` an automorphism of `X`.
For the pairing `(X', X)` twisted by `t` (`Pivotal.twistedSwap X X' t`), the right partial trace
of the braiding of `X` with itself is `t` (`Pivotal.rightPartialTrace_braiding`); here the
mirror statement is proved:

* `Pivotal.leftPartialTrace_braiding_inv`: the left partial trace of the inverse braiding of `X`
  with itself is the inverse of `t`.

In a braided pivotal category the two-sided dual of `X` given by the pivotal structure
(`PivotalCategoryB.leftDualPairing X`) is the one twisted by the twist `TensorCat.pivotalTwist`
of the pivotal structure. Hence:

* `TensorCat.pivotalTwist_hom_app_eq_rightPartialTrace`: the twist at `X` is the right partial
  trace of the braiding of `X` with itself, a positive kink closed on the right;
* `TensorCat.pivotalTwist_inv_app_eq_leftPartialTrace`: its inverse is the left partial trace of
  the inverse braiding, a negative kink closed on the left.
-/

open CategoryTheory MonoidalCategory BraidedCategory
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe v u

namespace Pivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- A kink with the inverse braiding, closed on the left, is removed: closing the first strand
of the inverse braiding of `X` with itself by the coevaluation followed by the inverse braiding
and by the evaluation gives the identity of `X`. -/
theorem kink_inv_eq_id (X X' : C) [ExactPairing X X'] :
    (λ_ X).inv ≫ (η_ X X' ≫ (β_ X' X).inv) ▷ X ≫ (α_ X' X X).hom ≫ X' ◁ (β_ X X).inv ≫
      (α_ X' X X).inv ≫ ε_ X X' ▷ X ≫ (λ_ X).hom = 𝟙 X := by
  have hex : (β_ X' X).inv ▷ X ≫ (α_ X' X X).hom ≫ X' ◁ (β_ X X).inv ≫ (α_ X' X X).inv =
      (α_ X X' X).hom ≫ (β_ (X' ⊗ X) X).inv := by
    rw [braiding_tensor_left_inv]; simp
  calc
    _ = (λ_ X).inv ≫ η_ X X' ▷ X ≫ ((β_ X' X).inv ▷ X ≫ (α_ X' X X).hom ≫ X' ◁ (β_ X X).inv ≫
          (α_ X' X X).inv) ≫ ε_ X X' ▷ X ≫ (λ_ X).hom := by
      simp
    _ = (λ_ X).inv ≫ η_ X X' ▷ X ≫ (α_ X X' X).hom ≫ ((β_ (X' ⊗ X) X).inv ≫ ε_ X X' ▷ X) ≫
          (λ_ X).hom := by
      rw [hex]; simp
    _ = (λ_ X).inv ≫ (η_ X X' ▷ X ≫ (α_ X X' X).hom ≫ X ◁ ε_ X X') ≫ (β_ (𝟙_ C) X).inv ≫
          (λ_ X).hom := by
      rw [← braiding_inv_naturality_right]; simp
    _ = _ := by
      rw [ExactPairing.evaluation_coevaluation]; simp

/-- The left partial trace of the inverse braiding of `X` with itself, for the pairing twisted
by an automorphism `t` of `X`, is the inverse of `t`. -/
theorem leftPartialTrace_braiding_inv (X X' : C) [ExactPairing X X'] (t : X ≅ X) :
    @leftPartialTrace C _ _ X X' _ (twistedSwap X X' t) X X (β_ X X).inv = t.inv := by
  let _ := twistedSwap X X' t
  dsimp only [leftPartialTrace]
  rw [twistedSwap_coevaluation]
  have hnat : (X' ◁ t.inv) ▷ X ≫ (α_ X' X X).hom ≫ X' ◁ (β_ X X).inv =
      (α_ X' X X).hom ≫ X' ◁ (β_ X X).inv ≫ X' ◁ X ◁ t.inv := by
    rw [associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp,
      braiding_inv_naturality_left, MonoidalCategory.whiskerLeft_comp]
  calc
    _ = (λ_ X).inv ≫ (η_ X X' ≫ (β_ X' X).inv) ▷ X ≫ ((X' ◁ t.inv) ▷ X ≫ (α_ X' X X).hom ≫
          X' ◁ (β_ X X).inv) ≫ (α_ X' X X).inv ≫ ε_ X X' ▷ X ≫ (λ_ X).hom := by
      simp
    _ = ((λ_ X).inv ≫ (η_ X X' ≫ (β_ X' X).inv) ▷ X ≫ (α_ X' X X).hom ≫ X' ◁ (β_ X X).inv ≫
          (α_ X' X X).inv ≫ ε_ X X' ▷ X ≫ (λ_ X).hom) ≫ t.inv := by
      rw [hnat]
      simp only [Category.assoc]
      rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
        leftUnitor_naturality]
    _ = _ := by
      rw [kink_inv_eq_id, Category.id_comp]

end Pivotal

namespace TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [PivotalCategoryB C]

/-- The evaluation `X ⊗ Xᘁ ⟶ 𝟙` of the left duality of `X` given by the pivotal structure of a
braided pivotal category is the evaluation of the pairing twisted by the twist of the pivotal
structure. -/
theorem leftDualPairing_evaluation_eq_twistedPairing (X : C) :
    @ExactPairing.evaluation _ _ _ (Xᘁ : C) X (PivotalCategoryB.leftDualPairing X) =
      @ExactPairing.evaluation _ _ _ (Xᘁ : C) X (twistedPairing (pivotalTwist C
        pivotalIso pivotalIso_naturality) X) := by
  rw [PivotalCategoryB.leftDualPairing_evaluation, pivotalIso_eq_isoOfLeftDualPairing,
    PivotalCategoryB.isoOfLeftDualPairing_hom_evaluation]

/-- The coevaluation `𝟙 ⟶ Xᘁ ⊗ X` of the left duality of `X` given by the pivotal structure of
a braided pivotal category is the coevaluation of the pairing twisted by the twist of the
pivotal structure. -/
theorem leftDualPairing_coevaluation_eq_twistedPairing (X : C) :
    @ExactPairing.coevaluation _ _ _ (Xᘁ : C) X (PivotalCategoryB.leftDualPairing X) =
      @ExactPairing.coevaluation _ _ _ (Xᘁ : C) X (twistedPairing (pivotalTwist C
        pivotalIso pivotalIso_naturality) X) := by
  rw [PivotalCategoryB.leftDualPairing_coevaluation, pivotalIso_eq_isoOfLeftDualPairing]
  exact PivotalCategoryB.coevaluation_comp_whiskerLeft_rightDualIso_inv _ _

/-- **The twist is a kink.** In a braided pivotal category, the twist of the pivotal structure
at `X` is the right partial trace of the braiding of `X` with itself, for the two-sided dual
`Xᘁ` of `X` given by the pivotal structure. -/
theorem pivotalTwist_hom_app_eq_rightPartialTrace (X : C) :
    (pivotalTwist C pivotalIso pivotalIso_naturality).hom.app X =
      @Pivotal.rightPartialTrace C _ _ X Xᘁ _ (PivotalCategoryB.leftDualPairing X) X X
        (β_ X X).hom := by
  have h := Pivotal.rightPartialTrace_braiding X (Xᘁ : C) ((pivotalTwist C
    pivotalIso pivotalIso_naturality).app X)
  dsimp only [Pivotal.rightPartialTrace] at h ⊢
  rw [leftDualPairing_evaluation_eq_twistedPairing]
  exact h.symm

/-- **The inverse twist is a negative kink.** In a braided pivotal category, the inverse of the
twist of the pivotal structure at `X` is the left partial trace of the inverse braiding of `X`
with itself, for the two-sided dual `Xᘁ` of `X` given by the pivotal structure. -/
theorem pivotalTwist_inv_app_eq_leftPartialTrace (X : C) :
    (pivotalTwist C pivotalIso pivotalIso_naturality).inv.app X =
      @Pivotal.leftPartialTrace C _ _ X Xᘁ _ (PivotalCategoryB.leftDualPairing X) X X
        (β_ X X).inv := by
  have h := Pivotal.leftPartialTrace_braiding_inv X (Xᘁ : C) ((pivotalTwist C
    pivotalIso pivotalIso_naturality).app X)
  dsimp only [Pivotal.leftPartialTrace] at h ⊢
  rw [leftDualPairing_coevaluation_eq_twistedPairing]
  exact h.symm

end TensorCat
