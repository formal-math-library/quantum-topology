import Canon.Other.Proofs.Lemmas.Category.ExactPairing
import Canon.Other.Proofs.Lemmas.Category.ModularExtension.OddAmbient.Evaluation
import Canon.Other.Proofs.Lemmas.Category.ModularExtension.OddAmbient.Monoidal
import Canon.Other.Proofs.Lemmas.Category.Semisimple.Subcategory

/-!
# Rigidity of the extension by the odd objects

The pairings of the extension satisfy the zigzag identities: on an odd object the scalar of the
associator cancels against the one of the evaluation. So the extension is rigid, with the ambient
right duals and mates, and is a fusion category.

## Main results

* `Canon.OddAmbient.Coefficients.coev_eval`
* `Canon.OddAmbient.Coefficients.eval_coev`
* `Canon.OddAmbient.Coefficients.rightAdjointMate_hom`
-/

open CategoryTheory MonoidalCategory ExactPairing Limits

noncomputable section

namespace Canon

universe v u

variable {B : Type u} [Category.{v} B] [Abelian B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] [RigidCategory B]

namespace OddAmbient

variable (A : OddAmbient B)

/-- The mate of the odd projection is the odd projection of the dual. -/
theorem rightAdjointMate_oddProj {X : A.carrier} (hX : A.inExtension X) :
    (A.oddProj X)ᘁ = A.oddProj (Xᘁ : A.carrier) :=
  whiskerRight_comp_evaluation_injective
    ((rightAdjointMate_comp_evaluation _).trans (A.oddProj_rightDual_evaluation hX).symm)

/-- Under the first zigzag the product of the three odd projections is that of the dual. -/
@[reassoc]
theorem coevaluation_oddProj₃_evaluation {X : A.carrier} (hX : A.inExtension X) :
    η_ X (Xᘁ : A.carrier) ▷ X ≫ ((A.oddProj X ⊗ₘ A.oddProj (Xᘁ : A.carrier)) ⊗ₘ A.oddProj X) ≫
        (α_ X (Xᘁ : A.carrier) X).hom ≫ X ◁ ε_ X (Xᘁ : A.carrier) =
      η_ X (Xᘁ : A.carrier) ▷ X ≫ (X ◁ A.oddProj (Xᘁ : A.carrier)) ▷ X ≫
        (α_ X (Xᘁ : A.carrier) X).hom ≫ X ◁ ε_ X (Xᘁ : A.carrier) := by
  simp only [tensorHom_def, comp_whiskerRight, Category.assoc]
  rw [← comp_whiskerRight_assoc (η_ X (Xᘁ : A.carrier)), ← coevaluation_comp_rightAdjointMate,
    A.rightAdjointMate_oddProj hX, comp_whiskerRight_assoc, associator_naturality_right_assoc,
    ← MonoidalCategory.whiskerLeft_comp, ← A.oddProj_rightDual_evaluation hX,
    MonoidalCategory.whiskerLeft_comp, ← associator_naturality_middle_assoc]
  simp only [← comp_whiskerRight_assoc, ← MonoidalCategory.whiskerLeft_comp, A.oddProj_idem]

/-- Under the second zigzag the product of the three odd projections is that of the first
factor. -/
@[reassoc]
theorem coevaluation_oddProj₃_evaluation' {X : A.carrier} (hX : A.inExtension X) :
    (Xᘁ : A.carrier) ◁ η_ X (Xᘁ : A.carrier) ≫ (α_ _ _ _).inv ≫
        ((A.oddProj (Xᘁ : A.carrier) ⊗ₘ A.oddProj X) ⊗ₘ A.oddProj (Xᘁ : A.carrier)) ≫
        ε_ X (Xᘁ : A.carrier) ▷ (Xᘁ : A.carrier) =
      (Xᘁ : A.carrier) ◁ η_ X (Xᘁ : A.carrier) ≫ (α_ _ _ _).inv ≫
        A.oddProj (Xᘁ : A.carrier) ▷ X ▷ (Xᘁ : A.carrier) ≫
        ε_ X (Xᘁ : A.carrier) ▷ (Xᘁ : A.carrier) := by
  rw [tensorHom_def' (A.oddProj _ ⊗ₘ A.oddProj X), tensorHom_def, comp_whiskerRight,
    Category.assoc, Category.assoc, ← associator_inv_naturality_right_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc,
    show η_ X (Xᘁ : A.carrier) ≫ X ◁ A.oddProj (Xᘁ : A.carrier) =
        η_ X (Xᘁ : A.carrier) ≫ A.oddProj X ▷ (Xᘁ : A.carrier) by
      rw [← A.rightAdjointMate_oddProj hX, coevaluation_comp_rightAdjointMate],
    MonoidalCategory.whiskerLeft_comp_assoc, associator_inv_naturality_middle_assoc]
  simp only [← comp_whiskerRight]
  rw [whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, A.oddProj_idem,
    ← A.oddProj_rightDual_evaluation hX, ← comp_whiskerRight_assoc, A.oddProj_idem]

namespace Coefficients

variable {A} (K : A.Coefficients)

/-- The scalar of the associator cancels against its inverse in the zigzags. -/
theorem assocScalar_cancel : K.assocScalar - 1 + (K.assocScalar⁻¹ - 1 +
    (K.assocScalar⁻¹ - 1) * (K.assocScalar - 1)) = 0 := by
  field_simp [K.assocScalar_ne_zero]
  ring

/-- The first zigzag identity of the extension. -/
theorem coev_eval {X : A.carrier} (hX : A.inExtension X) :
    A.prodHom (K.coev X) (𝟙 X) ≫ K.assocHom X (Xᘁ : A.carrier) X ≫
        A.prodHom (𝟙 X) (K.eval X) =
      K.leftUnitorHom X ≫ (ρ_ X).inv ≫ A.prodπ X (𝟙_ A.carrier) := by
  simp only [assocHom, leftUnitorHom, coev, eval, A.prodHom_prodι_assoc,
    A.prodπ_prodHom, tensorHom_id, id_tensorHom, Category.assoc]
  congr 1
  rw [← comp_whiskerRight_assoc, Category.assoc, A.prodπ_ι, A.coevaluation_prodProj,
    ← MonoidalCategory.whiskerLeft_comp_assoc, A.prodπ_ι_assoc]
  rw [show A.prodProj (Xᘁ : A.carrier) X ≫ A.oddScale K.assocScalar⁻¹ (Xᘁ : A.carrier) ▷ X ≫
      ε_ X (Xᘁ : A.carrier) = A.oddScale K.assocScalar⁻¹ (Xᘁ : A.carrier) ▷ X ≫
      ε_ X (Xᘁ : A.carrier) by
    rw [← tensorHom_id, A.prodProj_naturality_assoc, A.prodProj_evaluation],
    MonoidalCategory.whiskerLeft_comp, Category.assoc, ← associator_naturality_middle_assoc,
    oddScale₃, oddScale]
  simp only [MonoidalPreadditive.whiskerLeft_add, MonoidalLinear.whiskerLeft_smul,
    MonoidalPreadditive.add_whiskerRight, MonoidalLinear.smul_whiskerRight,
    MonoidalCategory.whiskerLeft_id, id_whiskerRight, Preadditive.add_comp, Preadditive.comp_add,
    Linear.smul_comp, Linear.comp_smul, Category.id_comp]
  have hm : ((A.oddProj X ⊗ₘ A.oddProj (Xᘁ : A.carrier)) ⊗ₘ A.oddProj X) ≫
      (X ◁ A.oddProj (Xᘁ : A.carrier)) ▷ X =
        (A.oddProj X ⊗ₘ A.oddProj (Xᘁ : A.carrier)) ⊗ₘ A.oddProj X := by
    simp [← tensorHom_id, ← id_tensorHom]
  rw [reassoc_of% hm, A.coevaluation_oddProj₃_evaluation_assoc hX, smul_add, smul_smul,
    add_assoc, ← add_smul,
    ← add_smul, evaluation_coevaluation_assoc]
  rw [K.assocScalar_cancel, zero_smul, add_zero]

/-- The second zigzag identity of the extension. -/
theorem eval_coev {X : A.carrier} (hX : A.inExtension X) :
    A.prodHom (𝟙 (Xᘁ : A.carrier)) (K.coev X) ≫
        K.assocInv (Xᘁ : A.carrier) X (Xᘁ : A.carrier) ≫
        A.prodHom (K.eval X) (𝟙 (Xᘁ : A.carrier)) =
      K.rightUnitorHom (Xᘁ : A.carrier) ≫ (λ_ (Xᘁ : A.carrier)).inv ≫
        A.prodπ (𝟙_ A.carrier) (Xᘁ : A.carrier) := by
  simp only [assocInv, rightUnitorHom, coev, eval, A.prodHom_prodι_assoc,
    A.prodπ_prodHom, tensorHom_id, id_tensorHom, Category.assoc]
  congr 1
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc, A.prodπ_ι,
    A.coevaluation_prodProj, ← comp_whiskerRight_assoc, A.prodπ_ι_assoc]
  rw [show A.prodProj (Xᘁ : A.carrier) X ≫ A.oddScale K.assocScalar⁻¹ (Xᘁ : A.carrier) ▷ X ≫
      ε_ X (Xᘁ : A.carrier) = A.oddScale K.assocScalar⁻¹ (Xᘁ : A.carrier) ▷ X ≫
      ε_ X (Xᘁ : A.carrier) by
    rw [← tensorHom_id, A.prodProj_naturality_assoc, A.prodProj_evaluation],
    comp_whiskerRight, Category.assoc, oddScale₃, oddScale]
  simp only [MonoidalPreadditive.add_whiskerRight, MonoidalLinear.smul_whiskerRight,
    id_whiskerRight, Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp,
    Linear.comp_smul, Category.id_comp]
  have hm : ((A.oddProj (Xᘁ : A.carrier) ⊗ₘ A.oddProj X) ⊗ₘ A.oddProj (Xᘁ : A.carrier)) ≫
      A.oddProj (Xᘁ : A.carrier) ▷ X ▷ (Xᘁ : A.carrier) =
        (A.oddProj (Xᘁ : A.carrier) ⊗ₘ A.oddProj X) ⊗ₘ A.oddProj (Xᘁ : A.carrier) := by
    simp [← tensorHom_id]
  rw [reassoc_of% hm, A.coevaluation_oddProj₃_evaluation'_assoc hX, smul_add, smul_smul,
    add_assoc, ← add_smul, ← add_smul, coevaluation_evaluation_assoc]
  rw [K.assocScalar_cancel, zero_smul, add_zero]

/-- An object of the extension is paired with its ambient dual. -/
@[instance_reducible]
def exactPairing (X : K.Extension) :
    ExactPairing X (K.ofObj (X.objᘁ : A.carrier) (inExtension_rightDual X.property)) where
  coevaluation' := K.homMk (K.coev X.obj)
  evaluation' := K.homMk (K.eval X.obj)
  coevaluation_evaluation' := K.hom_ext (K.eval_coev X.property)
  evaluation_coevaluation' := K.hom_ext (K.coev_eval X.property)

/-- The right dual in the extension is the ambient one. -/
instance hasRightDual (X : K.Extension) : HasRightDual X where
  rightDual := K.ofObj (X.objᘁ : A.carrier) (inExtension_rightDual X.property)
  exact := K.exactPairing X

/-- The dual of an object of the extension is the ambient one. -/
@[simp]
theorem rightDual_obj (X : K.Extension) : (Xᘁ : K.Extension).obj = (X.objᘁ : A.carrier) :=
  rfl

/-- The coevaluation of the extension is the deformed one. -/
@[simp]
theorem coevaluation_hom (X : K.Extension) :
    (η_ X (Xᘁ : K.Extension)).hom = K.coev X.obj :=
  rfl

/-- The evaluation of the extension is the deformed one. -/
@[simp]
theorem evaluation_hom (X : K.Extension) :
    (ε_ X (Xᘁ : K.Extension)).hom = K.eval X.obj :=
  rfl

/-- An object of the extension is the dual of its dual, by the ambient braiding. -/
instance hasLeftDual (X : K.Extension) : HasLeftDual X where
  leftDual := (Xᘁ : K.Extension)
  exact :=
    exactPairingCongrRight (Y' := (((Xᘁ : K.Extension))ᘁ : K.Extension))
      (ObjectProperty.isoMk _
        (rightDualIso (BraidedCategory.exactPairing_swap X.obj (X.objᘁ : A.carrier))
          HasRightDual.exact))

instance : RigidCategory K.Extension where
  rightDual := K.hasRightDual
  leftDual := K.hasLeftDual

/-- The mate of a morphism in the extension is the ambient one. -/
@[simp]
theorem rightAdjointMate_hom {X Y : K.Extension} (f : X ⟶ Y) :
    (fᘁ : (Yᘁ : K.Extension) ⟶ (Xᘁ : K.Extension)).hom = (f.homᘁ) := by
  suffices h : fᘁ = K.homMk (X := (Yᘁ : K.Extension)) (Y := (Xᘁ : K.Extension)) (f.homᘁ) from
    congrArg InducedCategory.Hom.hom h
  refine whiskerRight_comp_evaluation_injective
    ((rightAdjointMate_comp_evaluation f).trans (K.hom_ext ?_))
  simp only [comp_hom, whiskerLeft_hom, whiskerRight_hom, evaluation_hom, eval,
    A.prodHom_prodι_assoc, id_tensorHom, tensorHom_id, rightDual_obj]
  change _ = A.prodι _ _ ≫ (f.homᘁ) ▷ X.obj ≫ _
  rw [← comp_whiskerRight_assoc, ← A.oddScale_naturality, comp_whiskerRight_assoc,
    rightAdjointMate_comp_evaluation, whisker_exchange_assoc]

/-- The extension is a fusion category. -/
instance isFusionCategory : IsFusionCategory ℂ K.Extension where
  toIsMultifusionCategory :=
    { isSemisimpleCategory_fullSubcategory A.inExtension with
      finiteDimensional_hom := fun X Y => finite_hom_fullSubcategory A.inExtension ℂ X Y
      finite_simpleClass :=
        haveI := IsMultifusionCategory.finite_simpleClass (k := ℂ) (C := A.carrier)
        finite_simpleClass_fullSubcategory A.inExtension }
  finrank_end_unit := by
    have : IsFusionCategory ℂ A.carrier := A.isModular.toIsFusionCategory
    rw [← IsFusionCategory.finrank_end_unit (k := ℂ) (C := A.carrier)]
    exact (InducedCategory.homLinearEquiv (R := ℂ)).finrank_eq

end Coefficients

end OddAmbient

end Canon

end
