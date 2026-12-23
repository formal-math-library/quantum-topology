/-
Pivotal structures through left duals, and through right duals in the monoidal opposite.
-/
import Canon.CategoryTheory.Monoidal.Spherical.Basic
import Canon.TensorCat.Pivotal

/-!
# The two kinds of pivotal categories are exchanged by the monoidal opposite

A pivotal category is defined through left duals, by `CategoryTheory.PivotalCategory`, and through
right duals, by `CategoryTheory.PivotalCategoryB`.  The left duals of a category are the right duals
of its monoidal opposite.  So a pivotal structure of the first kind on `C` is one of the second kind
on `Cᴹᵒᵖ`, and the right trace and the right dimension of `C` are the left ones of `Cᴹᵒᵖ`.

## Main results

* `SharedLemmasB.PivotalOpposite.pivotal`: the pivotal structure of `Cᴹᵒᵖ`.
* `SharedLemmasB.PivotalOpposite.unmop_leftTrace`, `SharedLemmasB.PivotalOpposite.unmop_rightTrace`: the
  traces are exchanged.
* `SharedLemmasB.PivotalOpposite.unmop_dim`: the dimensions agree.
-/

universe v u

namespace SharedLemmasB.PivotalOpposite

open CategoryTheory MonoidalCategory MonoidalOpposite

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- An exact pairing is one of the monoidal opposite with the two objects exchanged. -/
@[instance_reducible]
def mopPairing (X Y : C) [ExactPairing X Y] : ExactPairing (mop Y) (mop X) where
  coevaluation' := (η_ X Y).mop
  evaluation' := (ε_ X Y).mop
  coevaluation_evaluation' := Quiver.Hom.unmop_inj (ExactPairing.evaluation_coevaluation X Y)
  evaluation_coevaluation' := Quiver.Hom.unmop_inj (ExactPairing.coevaluation_evaluation X Y)

variable [LeftRigidCategory C]

variable (C) in
/-- The left duals are the right duals of the monoidal opposite. -/
@[instance_reducible]
def rightRigid : RightRigidCategory Cᴹᵒᵖ where
  rightDual X :=
    { rightDual := mop (ᘁ(unmop X))
      exact := mopPairing (ᘁ(unmop X)) (unmop X) }

attribute [local instance] rightRigid

/-- The coevaluation of a tensor product in the monoidal opposite. -/
theorem tensor_coevaluation_mop (A B : C) :
    η_ (mop B ⊗ mop A : Cᴹᵒᵖ) (((mop A)ᘁ : Cᴹᵒᵖ) ⊗ ((mop B)ᘁ : Cᴹᵒᵖ)) =
      (η_ ((ᘁB : C) ⊗ (ᘁA : C)) (A ⊗ B)).mop := by
  rw [ExactPairing.tensor_coevaluation, ExactPairing.tensor_coevaluation]
  refine Quiver.Hom.unmop_inj ?_
  simp [monoidalComp]
  rfl

/-- The dual of a tensor product in the monoidal opposite. -/
theorem rightDualTensorIso_mop (A B : C) :
    rightDualTensorIso (mop B) (mop A) = (leftDualTensorIso A B).mop := by
  refine Iso.ext ?_
  simp only [rightDualTensorIso, rightDualIso, rightAdjointMate, tensor_coevaluation_mop]
  rfl

/-- The comparison of the double duals of a tensor product in the monoidal opposite. -/
theorem doubleDualTensorHom_mop (A B : C) :
    (doubleDualTensorHom (mop B) (mop A)).unmop =
      (ᘁ(leftDualTensorIso A B).inv) ≫ (leftDualTensorIso (ᘁB : C) (ᘁA : C)).hom := by
  rw [doubleDualTensorHom, rightDualTensorIso_mop]
  exact congrArg (fun e : _ ≅ _ => (ᘁ(leftDualTensorIso A B).inv) ≫ e.hom.unmop)
    (rightDualTensorIso_mop (ᘁB : C) (ᘁA : C))

/-- A pivotal structure through left duals is one of the monoidal opposite through right duals. -/
@[instance_reducible]
def pivotal [PivotalCategory C] : PivotalCategoryB Cᴹᵒᵖ where
  pivotalIso X := (PivotalCategory.pivot (unmop X)).mop
  pivotalIso_naturality f := Quiver.Hom.unmop_inj (PivotalCategory.pivot_naturality f.unmop)
  pivotalIso_tensor X Y := by
    obtain ⟨B⟩ := X
    obtain ⟨A⟩ := Y
    refine Quiver.Hom.unmop_inj ?_
    change (PivotalCategory.pivot (A ⊗ B)).hom ≫ (doubleDualTensorHom (mop B) (mop A)).unmop =
      (PivotalCategory.pivot A).hom ⊗ₘ (PivotalCategory.pivot B).hom
    have h1 : (ᘁ(leftDualTensorIso A B).hom) ≫ (ᘁ(leftDualTensorIso A B).inv) = 𝟙 _ := by
      rw [← comp_leftAdjointMate, Iso.inv_hom_id, leftAdjointMate_id]
    rw [doubleDualTensorHom_mop, PivotalCategory.pivot_tensor, Category.assoc, Category.assoc,
      reassoc_of% h1, Iso.inv_hom_id, Category.comp_id]

attribute [local instance] pivotal

variable [PivotalCategory C]

/-- The right trace is the left trace of the monoidal opposite. -/
theorem unmop_leftTrace {A : C} (f : A ⟶ A) :
    (PivotalCategoryB.leftTrace f.mop).unmop = PivotalCategory.rightTrace f :=
  rfl

/-- The left trace is the right trace of the monoidal opposite. -/
theorem unmop_rightTrace {A : C} (f : A ⟶ A) :
    (PivotalCategoryB.rightTrace f.mop).unmop = PivotalCategory.leftTrace f :=
  rfl

/-- **The two dimensions agree**: the right dimension through left duals is the dimension through
right duals of the monoidal opposite. -/
theorem unmop_dim (A : C) : (PivotalCategoryB.dim (mop A)).unmop = PivotalCategory.rightDim A :=
  rfl

end SharedLemmasB.PivotalOpposite
