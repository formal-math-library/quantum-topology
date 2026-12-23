/-
Dagger tortile categories are ribbon categories.
-/
import Canon.Lemmas.CategoryTheory.Dagger.Unitary
import Canon.Lemmas.Checks.PivotalCategory
import Canon.Lemmas.Pivotal.BraidedTwist
import Canon.Lemmas.Pivotal.CurlRibbon
import Canon.Lemmas.TensorCat.TwistKink

/-!
# Dagger tortile categories are ribbon categories

In a dagger pivotal category the adjoint of the duality between an object and its left dual is the
duality that the pivotal structure gives.  If the category is braided with unitary braiding and
unitary twist, then the left and the right curl of an object agree, and the twist is a ribbon
structure.

## Main definitions

* `CategoryTheory.PivotalCategory.rightDuals`: the left duals of a pivotal category as right duals.
* `CategoryTheory.PivotalCategory.twistIso`: the twist as an automorphism of the identity functor.

## Main results

* `CategoryTheory.PivotalCategory.braidedTwist_eq_rightPartialTrace`: the twist is the right curl.
* `CategoryTheory.PivotalCategory.isRibbon_twistIso`: the twist is a ribbon structure.
-/

universe v u

open CategoryTheory MonoidalCategory IsDaggerMonoidal

/-- The right curl of the inverse braiding is inverse to the left curl of the braiding. -/
theorem Pivotal.leftPartialTrace_comp_rightPartialTrace {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [BraidedCategory C] (X X' : C) [ExactPairing X X']
    [q : ExactPairing X' X] :
    leftPartialTrace X X' (β_ X X).hom ≫ rightPartialTrace X X' (β_ X X).inv = 𝟙 X := by
  let s := @BraidedCategory.exactPairing_swap C _ _ (reverseBraiding C) X X' _
  let t : X ≅ X := rightDualIso q s
  have h : @twistedSwap C _ _ (reverseBraiding C) X X' _ t = q :=
    Checks.PivotalCategory.exactPairing_ext
      (PivotalCategoryB.rightDualIso_hom_whiskerRight_evaluation q s)
  have h₁ := @leftPartialTrace_braiding_inv C _ _ (reverseBraiding C) X X' _ t
  have h₂ := @rightPartialTrace_braiding C _ _ (reverseBraiding C) X X' _ t
  rw [h] at h₁ h₂
  exact (congrArg₂ (· ≫ ·) h₁ h₂).trans t.inv_hom_id

namespace CategoryTheory.PivotalCategory

open Pivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [LeftRigidCategory C]
  [PivotalCategory C]

variable (C) in
/-- The left duals of a pivotal category as right duals. -/
@[instance_reducible]
def rightDuals : RightRigidCategory C where
  rightDual X := { rightDual := ᘁX, exact := pairing X }

attribute [local instance] pairing rightDuals

variable [DaggerCategory C]

section Pivotal

variable [IsDaggerPivotal C]

/-- In a dagger pivotal category the duality that the pivotal structure gives is the adjoint of the
original one. -/
theorem pairing_eq_dagger (X : C) : pairing X = ExactPairing.dagger (ᘁX : C) X :=
  Checks.PivotalCategory.exactPairing_ext (IsDaggerPivotal.dagger_coevaluation X).symm

/-- The adjoint of an evaluation is a coevaluation. -/
theorem dagger_evaluation (X : C) : (ε_ (ᘁX : C) X)† = η_ X (ᘁX : C) :=
  congrArg (fun p : ExactPairing X (ᘁX : C) => p.coevaluation') (pairing_eq_dagger X).symm

/-- Right partial traces respect adjoints. -/
theorem dagger_rightPartialTrace {V W : C} (X : C) (f : V ⊗ X ⟶ W ⊗ X) :
    (rightPartialTrace X (ᘁX : C) f)† = rightPartialTrace X (ᘁX : C) f† := by
  simp only [rightPartialTrace, DaggerCategory.dagger_comp, dagger_whiskerLeft,
    dagger_whiskerRight, dagger_evaluation, Category.assoc, (isUnitary_associator _ _ _).dagger_hom,
    (isUnitary_associator _ _ _).dagger_inv, (isUnitary_rightUnitor _).dagger_hom,
    (isUnitary_rightUnitor _).dagger_inv]
  rw [← dagger_evaluation, DaggerCategory.dagger_dagger]

end Pivotal

variable [BraidedCategory C] [IsDaggerTortile C]

/-- The adjoint of the twist is the right curl of the inverse braiding. -/
theorem dagger_braidedTwist (X : C) :
    (braidedTwist X)† = rightPartialTrace X (ᘁX : C) (β_ X X).inv := by
  have h := leftPartialTrace_comp_rightPartialTrace X (ᘁX : C)
  rw [← braidedTwist_eq_leftPartialTrace] at h
  rw [← Category.comp_id (braidedTwist X)†, ← h, ← Category.assoc,
    (IsDaggerTortile.isUnitary_braidedTwist X).dagger_hom_id, Category.id_comp]

/-- In a dagger tortile category the twist is also the right curl of the braiding. -/
theorem braidedTwist_eq_rightPartialTrace (X : C) :
    braidedTwist X = rightPartialTrace X (ᘁX : C) (β_ X X).hom := by
  rw [← DaggerCategory.dagger_dagger (braidedTwist X), dagger_braidedTwist,
    dagger_rightPartialTrace, (IsDaggerBraided.isUnitary_braiding X X).dagger_inv]

variable (C) in
/-- The twist of a dagger tortile category as an automorphism of the identity functor. -/
def twistIso : 𝟭 C ≅ 𝟭 C :=
  NatIso.ofComponents (fun X => ⟨braidedTwist X, (braidedTwist X)†,
    (IsDaggerTortile.isUnitary_braidedTwist X).hom_dagger_id,
    (IsDaggerTortile.isUnitary_braidedTwist X).dagger_hom_id⟩) braidedTwist_naturality

variable (C) in
/-- The twist of a dagger tortile category is a ribbon structure. -/
theorem isRibbon_twistIso : TensorCat.IsRibbon (twistIso C) := by
  have h : TensorCat.IsTwist (twistIso C) := fun X Y =>
    (braidedTwist_tensor X Y).trans (Category.assoc _ _ _)
  exact ⟨h, fun X => h.rightMate_app_of_curl X (ᘁX : C) (braidedTwist_eq_rightPartialTrace X).symm
    (dagger_braidedTwist X).symm⟩

end CategoryTheory.PivotalCategory
