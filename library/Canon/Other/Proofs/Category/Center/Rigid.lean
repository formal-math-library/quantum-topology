import Canon.Other.Proofs.Category.Center.Dual
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# Duals in the Drinfeld centre

If `C` is rigid, so is its Drinfeld centre: right duals are the duals of `C`, and left duals
are the left duals of `C`, both with the evaluation and coevaluation of `C`. The half-braiding of
a left dual is that of the right dual, which the braiding of the centre turns into a left dual,
carried along the unique comparison isomorphism.
-/

open CategoryTheory MonoidalCategory ExactPairing BraidedCategory

namespace Canon

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [LeftRigidCategory C]

namespace DrinfeldCenter

/-- The coevaluation of `C`, as a morphism of the centre. -/
noncomputable def dualCoev (X : DrinfeldCenter C) : 𝟙_ (DrinfeldCenter C) ⟶ X ⊗ dualObj X :=
  ⟨η_ X.1 (X.1)ᘁ, fun U => coevaluation_comm X.2 U⟩

/-- The evaluation of `C`, as a morphism of the centre. -/
noncomputable def dualEv (X : DrinfeldCenter C) : dualObj X ⊗ X ⟶ 𝟙_ (DrinfeldCenter C) :=
  ⟨ε_ X.1 (X.1)ᘁ, fun U => evaluation_comm X.2 U⟩

@[simp]
theorem dualCoev_f (X : DrinfeldCenter C) : (dualCoev X).f = η_ X.1 (X.1)ᘁ :=
  rfl

@[simp]
theorem dualEv_f (X : DrinfeldCenter C) : (dualEv X).f = ε_ X.1 (X.1)ᘁ :=
  rfl

/-- The right duals of the centre. -/
@[instance_reducible]
noncomputable def rightRigidCategory : RightRigidCategory (DrinfeldCenter C) where
  rightDual X :=
    { rightDual := dualObj X
      exact :=
        { coevaluation' := dualCoev X
          evaluation' := dualEv X
          coevaluation_evaluation' := by
            ext
            simp
            exact coevaluation_evaluation X.1 (X.1)ᘁ
          evaluation_coevaluation' := by
            ext
            simp
            exact evaluation_coevaluation X.1 (X.1)ᘁ } }

section LeftDual

attribute [local instance] rightRigidCategory

/-- A half-braiding carried along an isomorphism of `C`. -/
noncomputable def halfBraidingOfIso {A B : C} (b : HalfBraiding A) (e : A ≅ B) :
    HalfBraiding B where
  β U := whiskerRightIso e.symm U ≪≫ b.β U ≪≫ whiskerLeftIso U e
  monoidal U V := by
    simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, b.monoidal]
    symm
    calc
      _ = 𝟙 _ ⊗≫ e.inv ▷ U ▷ V ⊗≫ (b.β U).hom ▷ V ⊗≫ U ◁ (e.hom ≫ e.inv) ▷ V ⊗≫
          U ◁ (b.β V).hom ⊗≫ U ◁ V ◁ e.hom ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [Iso.hom_inv_id]; monoidal
  naturality {U V} f := by
    simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, Category.assoc]
    rw [whisker_exchange_assoc, b.naturality_assoc, ← whisker_exchange]

variable (X : DrinfeldCenter C)

/-- The dual of `X` and `X`, paired in `C` by the pairing turned round by the braiding. -/
@[instance_reducible]
noncomputable def turnedPairing : ExactPairing (dualObj X).1 X.1 where
  coevaluation' := ((exactPairing_swap X Xᘁ).coevaluation').f
  evaluation' := ((exactPairing_swap X Xᘁ).evaluation').f
  coevaluation_evaluation' := by
    have h := congrArg (·.f) (exactPairing_swap X Xᘁ).coevaluation_evaluation'
    simp at h
    exact h
  evaluation_coevaluation' := by
    have h := congrArg (·.f) (exactPairing_swap X Xᘁ).evaluation_coevaluation'
    simp at h
    exact h

/-- The comparison of the dual of `X` with the left dual of `C`. -/
noncomputable def dualIsoLeftDual : (dualObj X).1 ≅ (ᘁ(X.1) : C) :=
  leftDualIso (turnedPairing X) HasLeftDual.exact

/-- The left dual of an object of the centre: the left dual in `C`, with the half-braiding of the
dual carried along the comparison. -/
noncomputable def leftDualObj : DrinfeldCenter C :=
  ⟨ᘁ(X.1), halfBraidingOfIso (dualObj X).2 (dualIsoLeftDual X)⟩

/-- The comparison, as a morphism of the centre. -/
noncomputable def toLeftDual : dualObj X ⟶ leftDualObj X :=
  ⟨(dualIsoLeftDual X).hom, fun U => by simp [leftDualObj, halfBraidingOfIso]⟩

/-- The inverse comparison, as a morphism of the centre. -/
noncomputable def ofLeftDual : leftDualObj X ⟶ dualObj X :=
  ⟨(dualIsoLeftDual X).inv, fun U => by simp [leftDualObj, halfBraidingOfIso]⟩

theorem coevaluation_toLeftDual :
    ((exactPairing_swap X Xᘁ).coevaluation' ≫ toLeftDual X ▷ X).f = η_ (ᘁ(X.1)) X.1 := by
  have h := @coevaluation_comp_leftAdjointMate C _ _ X.1 X.1 inferInstance
    (@HasLeftDual.mk C _ _ X.1 (dualObj X).1 (turnedPairing X)) (𝟙 X.1)
  rw [MonoidalCategory.whiskerLeft_id, Category.comp_id] at h
  exact h

theorem ofLeftDual_evaluation :
    (X ◁ ofLeftDual X ≫ (exactPairing_swap X Xᘁ).evaluation').f = ε_ (ᘁ(X.1)) X.1 := by
  have h := @leftAdjointMate_comp_evaluation C _ _ X.1 X.1
    (@HasLeftDual.mk C _ _ X.1 (dualObj X).1 (turnedPairing X)) inferInstance (𝟙 X.1)
  rw [id_whiskerRight, Category.id_comp] at h
  exact h

/-- The coevaluation of the left dual of `C`, as a morphism of the centre. -/
noncomputable def leftDualCoev : 𝟙_ (DrinfeldCenter C) ⟶ leftDualObj X ⊗ X :=
  ⟨η_ (ᘁ(X.1)) X.1, fun U => by
    rw [← coevaluation_toLeftDual]
    exact ((exactPairing_swap X Xᘁ).coevaluation' ≫ toLeftDual X ▷ X).comm U⟩

/-- The evaluation of the left dual of `C`, as a morphism of the centre. -/
noncomputable def leftDualEv : X ⊗ leftDualObj X ⟶ 𝟙_ (DrinfeldCenter C) :=
  ⟨ε_ (ᘁ(X.1)) X.1, fun U => by
    rw [← ofLeftDual_evaluation]
    exact (X ◁ ofLeftDual X ≫ (exactPairing_swap X Xᘁ).evaluation').comm U⟩

/-- The centre of a rigid category is rigid: right duals are the duals of `C` with the mate of
the inverse half-braiding, left duals are the left duals of `C` with the corresponding
half-braiding, and all evaluations and coevaluations are those of `C`.


-/
noncomputable instance rigidCategory : RigidCategory (DrinfeldCenter C) where
  rightDual := rightRigidCategory.rightDual
  leftDual X :=
    { leftDual := leftDualObj X
      exact :=
        { coevaluation' := leftDualCoev X
          evaluation' := leftDualEv X
          coevaluation_evaluation' := by
            ext
            simp
            exact coevaluation_evaluation (ᘁ(X.1)) X.1
          evaluation_coevaluation' := by
            ext
            simp
            exact evaluation_coevaluation (ᘁ(X.1)) X.1 } }

end LeftDual

@[simp]
theorem rightDual_fst (X : DrinfeldCenter C) : (Xᘁ : DrinfeldCenter C).1 = (X.1)ᘁ :=
  rfl

@[simp]
theorem coevaluation_f (X : DrinfeldCenter C) :
    (η_ X (Xᘁ : DrinfeldCenter C)).f = η_ X.1 (X.1)ᘁ :=
  rfl

@[simp]
theorem evaluation_f (X : DrinfeldCenter C) :
    (ε_ X (Xᘁ : DrinfeldCenter C)).f = ε_ X.1 (X.1)ᘁ :=
  rfl

@[simp]
theorem rightAdjointMate_f {X Y : DrinfeldCenter C} (f : X ⟶ Y) : (fᘁ).f = (f.f)ᘁ := by
  simp only [rightAdjointMate, comp_f, whiskerLeft_f, whiskerRight_f, associator_inv_f,
    coevaluation_f, evaluation_f, rightUnitor_inv_f, leftUnitor_hom_f]
  rfl

/-- The comparison between the dual of a tensor product and the tensor product of the duals is
that of `C`. -/
@[simp]
theorem rightDualTensorIso_hom_f (X Y : DrinfeldCenter C) :
    (rightDualTensorIso X Y).hom.f = (rightDualTensorIso X.1 Y.1).hom := by
  refine whiskerRight_comp_evaluation_injective (X := X.1 ⊗ Y.1) (Y := (Y.1)ᘁ ⊗ (X.1)ᘁ) ?_
  have h : (rightDualTensorIso X Y).hom ▷ (X ⊗ Y) ≫ ε_ (X ⊗ Y) (Yᘁ ⊗ Xᘁ) =
      ε_ (X ⊗ Y) (X ⊗ Y)ᘁ :=
    rightDualIso_hom_whiskerRight_comp_evaluation HasRightDual.exact ExactPairing.tensor
  have h' : (rightDualTensorIso X.1 Y.1).hom ▷ (X.1 ⊗ Y.1) ≫
      ε_ (X.1 ⊗ Y.1) ((Y.1)ᘁ ⊗ (X.1)ᘁ) = ε_ (X.1 ⊗ Y.1) (X.1 ⊗ Y.1)ᘁ :=
    rightDualIso_hom_whiskerRight_comp_evaluation HasRightDual.exact ExactPairing.tensor
  refine Eq.trans ?_ h'.symm
  have k := congrArg (fun g => g.f) h
  simp [ExactPairing.tensor_evaluation, monoidalComp] at k ⊢
  refine Eq.trans ?_ k
  monoidal

end DrinfeldCenter

end Canon
