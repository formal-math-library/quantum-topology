import Canon.Other.Proofs.Lemmas.Category.ModularExtension.OddAmbient.Deformation

/-!
# Pairings and the odd projection

For objects of the extension the odd projection of a dual is the mate of the odd projection, and
the pairings of the ambient category factor through the product of the extension.

## Main results

* `Canon.OddAmbient.oddScale_rightDual_evaluation`
* `Canon.OddAmbient.prodProj_evaluation`, `Canon.OddAmbient.coevaluation_prodProj`
-/

open CategoryTheory MonoidalCategory ExactPairing Limits

noncomputable section

namespace Canon

universe v u

variable {B : Type u} [Category.{v} B] [Abelian B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] [RigidCategory B]

namespace OddAmbient

variable (A : OddAmbient B)

/-- The unit has no odd part. -/
theorem oddProj_unit : A.oddProj (𝟙_ A.carrier) = 0 :=
  A.oddProj_of_prop A.even.prop_unit

/-- The odd projection of the dual of an object of the extension is the mate of its odd
projection. -/
@[reassoc]
theorem oddProj_rightDual_evaluation {X : A.carrier} (hX : A.inExtension X) :
    A.oddProj (Xᘁ : A.carrier) ▷ X ≫ ε_ X (Xᘁ : A.carrier) =
      (Xᘁ : A.carrier) ◁ A.oddProj X ≫ ε_ X (Xᘁ : A.carrier) := by
  refine A.hom_ext_homogeneous (tensorLeft (Xᘁ : A.carrier)) hX fun H i hH => ?_
  show (Xᘁ : A.carrier) ◁ i ≫ _ = (Xᘁ : A.carrier) ◁ i ≫ _
  have e1 : (Xᘁ : A.carrier) ◁ i ≫ ε_ X (Xᘁ : A.carrier) =
      (iᘁ) ▷ H ≫ ε_ H (Hᘁ : A.carrier) :=
    (rightAdjointMate_comp_evaluation i).symm
  rw [whisker_exchange_assoc, e1, ← comp_whiskerRight_assoc, A.oddProj_naturality,
    comp_whiskerRight_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, ← A.oddProj_naturality,
    MonoidalCategory.whiskerLeft_comp_assoc, e1, whisker_exchange_assoc]
  rcases hH with h | h
  · simp [A.oddProj_of_prop h, A.oddProj_of_prop (A.even.prop_rightDual H h)]
  · simp [A.oddProj_of_isOdd h, A.oddProj_of_isOdd h.rightDual]

/-- Multiplying the odd part of a dual or of the object itself agree under the evaluation. -/
@[reassoc]
theorem oddScale_rightDual_evaluation (z : ℂ) {X : A.carrier} (hX : A.inExtension X) :
    A.oddScale z (Xᘁ : A.carrier) ▷ X ≫ ε_ X (Xᘁ : A.carrier) =
      (Xᘁ : A.carrier) ◁ A.oddScale z X ≫ ε_ X (Xᘁ : A.carrier) := by
  simp [oddScale, A.oddProj_rightDual_evaluation hX, MonoidalPreadditive.add_whiskerRight,
    MonoidalPreadditive.whiskerLeft_add, MonoidalLinear.smul_whiskerRight,
    MonoidalLinear.whiskerLeft_smul]

/-- The mate of the multiplication of the odd part is that of the dual. -/
theorem rightAdjointMate_oddScale (z : ℂ) {X : A.carrier} (hX : A.inExtension X) :
    (A.oddScale z X)ᘁ = A.oddScale z (Xᘁ : A.carrier) :=
  whiskerRight_comp_evaluation_injective
    ((rightAdjointMate_comp_evaluation _).trans (A.oddScale_rightDual_evaluation z hX).symm)

/-- Multiplying the odd parts of a dual and of the object is multiplying that of the object under
the evaluation. -/
@[reassoc]
theorem oddScale₂_evaluation (z : ℂ) {X : A.carrier} (hX : A.inExtension X) :
    A.oddScale₂ z (Xᘁ : A.carrier) X ≫ ε_ X (Xᘁ : A.carrier) =
      (Xᘁ : A.carrier) ◁ A.oddScale z X ≫ ε_ X (Xᘁ : A.carrier) := by
  simp only [oddScale₂, oddScale, Preadditive.add_comp, Linear.smul_comp,
    MonoidalPreadditive.whiskerLeft_add, MonoidalLinear.whiskerLeft_smul,
    MonoidalCategory.whiskerLeft_id]
  rw [tensorHom_def', Category.assoc, A.oddProj_rightDual_evaluation hX,
    ← MonoidalCategory.whiskerLeft_comp_assoc, A.oddProj_idem]

/-- The evaluation factors through the product. -/
@[reassoc]
theorem prodProj_evaluation (X : A.carrier) :
    A.prodProj (Xᘁ : A.carrier) X ≫ ε_ X (Xᘁ : A.carrier) = ε_ X (Xᘁ : A.carrier) := by
  simp [prodProj, A.oddProj_naturality, A.oddProj_unit]

/-- The coevaluation factors through the product. -/
@[reassoc]
theorem coevaluation_prodProj (X : A.carrier) :
    η_ X (Xᘁ : A.carrier) ≫ A.prodProj X (Xᘁ : A.carrier) = η_ X (Xᘁ : A.carrier) := by
  rw [prodProj, Preadditive.comp_sub, Category.comp_id, ← A.oddProj_naturality,
    ← Category.assoc, ← A.oddProj_naturality, A.oddProj_unit]
  simp

end OddAmbient

end Canon

end
