/-
The twist of a braided pivotal category is balanced.
-/
import Canon.CategoryTheory.Monoidal.Center.Twist
import Canon.CategoryTheory.Monoidal.Spherical.Isotopy.PivotUnit
import Canon.Lemmas.Pivotal.Braided

/-!
# The twist of a braided pivotal category

In a braided monoidal category, the left curl of a tensor product is the double braiding of the two
factors followed by their left curls.  So the twist of a braided pivotal category is balanced.

## Main results

* `Pivotal.leftPartialTrace_braiding_tensor`: the left curl of a tensor product.
* `CategoryTheory.PivotalCategory.braidedTwist_tensor`: the twist of a tensor product.
-/

universe v u

open CategoryTheory MonoidalCategory BraidedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

namespace Pivotal

/-- The left curl of a tensor product is the double braiding of the factors followed by the curls of
the factors. -/
theorem leftPartialTrace_braiding_tensor (X X' Y Y' : C) [ExactPairing X X'] [ExactPairing X' X]
    [ExactPairing Y Y'] [ExactPairing Y' Y] :
    leftPartialTrace (X ⊗ Y) (Y' ⊗ X') (β_ (X ⊗ Y) (X ⊗ Y)).hom =
      monodromy X Y ≫
        (leftPartialTrace X X' (β_ X X).hom ⊗ₘ leftPartialTrace Y Y' (β_ Y Y).hom) := by
  have h₁ : (α_ X Y (X ⊗ Y)).inv ≫ (β_ (X ⊗ Y) (X ⊗ Y)).hom ≫ (α_ X Y (X ⊗ Y)).hom =
      X ◁ ((β_ Y (X ⊗ Y)).hom ≫ (α_ X Y Y).hom) ≫
        ((α_ X X (Y ⊗ Y)).inv ≫ (β_ X X).hom ▷ (Y ⊗ Y) ≫ (α_ X X (Y ⊗ Y)).hom) ≫
        X ◁ ((α_ X Y Y).inv ≫ (β_ X Y).hom ▷ Y ≫ (α_ Y X Y).hom) := by
    rw [braiding_tensor_left_hom X Y (X ⊗ Y), braiding_tensor_right_hom X X Y]
    monoidal
  have h₂ : ∀ a : X ⟶ X, ((β_ Y (X ⊗ Y)).hom ≫ (α_ X Y Y).hom) ≫ a ▷ (Y ⊗ Y) ≫
      (α_ X Y Y).inv ≫ (β_ X Y).hom ▷ Y ≫ (α_ Y X Y).hom =
      Y ◁ (β_ X Y).hom ≫ ((α_ Y Y X).inv ≫ (β_ Y Y).hom ▷ X ≫ (α_ Y Y X).hom) ≫
        Y ◁ ((β_ Y X).hom ≫ a ▷ Y) := fun a => by
    calc _ = (β_ Y (X ⊗ Y)).hom ≫ (a ▷ Y ≫ (β_ X Y).hom) ▷ Y ≫ (α_ Y X Y).hom := by monoidal
      _ = ((β_ Y (X ⊗ Y)).hom ≫ (β_ X Y).hom ▷ Y) ≫ (α_ Y X Y).hom ≫ Y ◁ a ▷ Y := by
        rw [braiding_naturality_left]; monoidal
      _ = _ := by
        rw [← braiding_naturality_right, braiding_tensor_right_hom]; monoidal
  rw [leftPartialTrace_tensor, h₁, leftPartialTrace_comp_left, leftPartialTrace_comp_right,
    leftPartialTrace_whiskerRight, h₂, leftPartialTrace_comp_left, leftPartialTrace_comp_right,
    leftPartialTrace_whiskerRight, braiding_naturality_left_assoc, monodromy, tensorHom_def',
    Category.assoc]

omit [BraidedCategory C] in
/-- The left partial trace does not depend on the two-sided dual. -/
theorem leftPartialTrace_eq_of_comp_eq (X X' X'' : C) [ExactPairing X X'] [ExactPairing X' X]
    [ExactPairing X X''] [ExactPairing X'' X] {j : X' ⟶ X''}
    (hη : η_ X' X ≫ j ▷ X = η_ X'' X) (hε : j ▷ X ≫ ε_ X X'' = ε_ X X') {V W : C}
    (h : X ⊗ V ⟶ X ⊗ W) : leftPartialTrace X X' h = leftPartialTrace X X'' h := by
  rw [leftPartialTrace, leftPartialTrace, ← hη, ← hε]
  calc _ = 𝟙 _ ⊗≫ η_ X' X ▷ V ⊗≫ (X' ◁ h ≫ j ▷ (X ⊗ W)) ⊗≫ ε_ X X'' ▷ W ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

end Pivotal

namespace CategoryTheory.PivotalCategory

open Pivotal PivotalUnit

variable [LeftRigidCategory C] [PivotalCategory C]

/-- In a pivotal category an object is a left dual of its left dual. -/
@[instance_reducible]
def pairing (X : C) : ExactPairing X (ᘁX : C) := exactPairingCongrLeft (pivot X)

/-- The twist is the left curl. -/
theorem braidedTwist_eq_leftPartialTrace (X : C) :
    let _ := pairing X
    braidedTwist X = leftPartialTrace X (ᘁX) (β_ X X).hom := by
  intro _
  have h : ε_ X (ᘁX : C) = (ᘁX : C) ◁ (pivot X).hom ≫ ε_ (ᘁ(ᘁX)) (ᘁX) := rfl
  rw [braidedTwist_eq_curl, leftPartialTrace, h]
  monoidal

/-- The twist of a braided pivotal category is balanced. -/
theorem braidedTwist_tensor (X Y : C) :
    braidedTwist (X ⊗ Y) = monodromy X Y ≫ (braidedTwist X ⊗ₘ braidedTwist Y) := by
  let _ := pairing X
  let _ := pairing Y
  let _ := pairing (X ⊗ Y)
  rw [braidedTwist_eq_leftPartialTrace, braidedTwist_eq_leftPartialTrace,
    braidedTwist_eq_leftPartialTrace, ← leftPartialTrace_braiding_tensor]
  refine leftPartialTrace_eq_of_comp_eq _ _ _ (j := (leftDualTensorIso X Y).hom) ?_ ?_ _
  · have h := @coevaluation_comp_leftAdjointMate C _ _ (X ⊗ Y) (X ⊗ Y)
      ⟨(ᘁY : C) ⊗ (ᘁX : C)⟩ (LeftRigidCategory.leftDual (X ⊗ Y)) (𝟙 _)
    rw [MonoidalCategory.whiskerLeft_id, Category.comp_id] at h
    exact h
  · exact (pe_tensor X Y).symm

end CategoryTheory.PivotalCategory
