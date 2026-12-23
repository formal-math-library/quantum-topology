import Canon.Other.Proofs.Category.ModularExtension
import Canon.Other.Proofs.Lemmas.Category.Modular.TwistCriterion
import Canon.Other.Proofs.Lemmas.Category.ModularExtension.OddAmbient.Braiding
import Canon.Other.Proofs.Lemmas.Category.ModularExtension.OddAmbient.Centralizer
import Canon.Other.Proofs.Lemmas.Category.ModularExtension.OddAmbient.InclusionMonoidal
import Canon.Other.Proofs.Lemmas.Category.ModularExtension.OddAmbient.Rigid
import Canon.Other.Proofs.Lemmas.Category.ModularExtension.OddAmbient.Unitary

/-!
# The unitary minimal modular extension by the odd objects

The deformed extension is a ribbon category with positive dimensions in which `B` is a braided
full subcategory. It is modular and `B` is the centralizer of the fermion in it, so it is a
unitary minimal modular extension of `B`.

## Main results

* `Canon.OddAmbient.Coefficients.hasPositiveDimensions`
* `Canon.OddAmbient.exists_unitaryExtension`
-/

open CategoryTheory MonoidalCategory ExactPairing Limits ComplexConjugate
open Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace Canon

universe v u

variable {B : Type u} [Category.{v} B] [Abelian B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] [RigidCategory B]

namespace OddAmbient

namespace Coefficients

variable {A : OddAmbient B} (K : A.Coefficients)

/-- The twist of the extension as an isomorphism. -/
def twistIso (X : K.Extension) : X ≅ X :=
  ObjectProperty.isoMk _
    ⟨K.twistHom X.obj, K.twistInv X.obj, K.twistHom_twistInv X.obj, K.twistInv_twistHom X.obj⟩

instance : RibbonCategory K.Extension where
  twist := K.twistIso
  twist_naturality f := K.hom_ext (K.twistHom_naturality f.hom)
  twist_tensor X Y := K.hom_ext (K.twistHom_prodObj X.property Y.property)
  twist_rightDual X := K.hom_ext <|
    (K.twistHom_rightDual X.property).trans (K.rightAdjointMate_hom (K.twistIso X).hom).symm

/-- The Drinfeld morphism of the extension is the ambient one scaled on the odd part. -/
theorem hom_drinfeldMorphism (X : K.Extension) :
    (drinfeldMorphism X).hom = A.oddScale K.phase X.obj ≫ drinfeldMorphism X.obj := by
  have h : drinfeldMorphism X = K.homMk (A.oddScale K.phase X.obj ≫ drinfeldMorphism X.obj) :=
    whiskerRight_comp_evaluation_injective
      ((drinfeldMorphism_whiskerRight_comp_evaluation X).trans
        (K.hom_ext (K.drinfeld_eval X.property)).symm)
  exact congr($(h).hom)

/-- The pivotal structure of the extension is that of the ambient category. -/
theorem hom_pivotalIso (X : K.Extension) :
    (PivotalCategory.pivotalIso X).hom.hom =
      (RibbonCategory.twist X.obj).hom ≫ drinfeldMorphism X.obj := by
  show K.twistHom X.obj ≫ (drinfeldMorphism X).hom = _
  rw [K.hom_drinfeldMorphism, twistHom, Category.assoc, A.oddScale_comp_assoc, mul_comm,
    K.phase_mul_conj, A.oddScale_one, Category.id_comp]

/-- The dimension in the extension is the ambient trace of the multiplication of the odd part by
the inverse of the scalar of the associator. -/
theorem hom_catDim (X : K.Extension) :
    (catDim X).hom = catTrace (A.oddScale K.assocScalar⁻¹ X.obj) := by
  show K.coev X.obj ≫ A.prodHom (PivotalCategory.pivotalIso X).hom.hom (𝟙 (X.objᘁ : A.carrier)) ≫
      K.eval (X.objᘁ : A.carrier) = _
  rw [K.hom_pivotalIso, K.coev_pivotal_eval]
  rfl

/-- The dimensions of the simple objects of the extension are positive. -/
theorem hasPositiveDimensions : HasPositiveDimensions K.Extension := fun X hX => by
  have := K.simple_obj X
  obtain ⟨r, hr, hrX⟩ := A.hasPositiveDimensions X.obj this
  rcases K.prop_obj_or_isOdd X with h | h
  · exact ⟨r, hr, K.hom_ext <| by
      rw [K.hom_catDim, A.oddScale_of_prop _ h, catTrace_id, hrX]
      rfl⟩
  · refine ⟨Real.sqrt K.ratio * r, mul_pos (Real.sqrt_pos.2 K.ratio_pos) hr, K.hom_ext ?_⟩
    rw [K.hom_catDim, A.oddScale_of_isOdd _ h, catTrace_smul, catTrace_id, hrX, smul_smul,
      show K.assocScalar⁻¹ = (Real.sqrt K.ratio : ℂ) by simp [assocScalar], ← Complex.ofReal_mul]
    rfl

instance : K.inclExtension.Braided where
  braided b c := K.hom_ext <| by
    show (A.prodι _ _ ≫ μ A.incl b c) ≫ A.incl.map (β_ b c).hom =
      K.braidHom (A.incl.obj b) (A.incl.obj c) ≫ A.prodι _ _ ≫ μ A.incl c b
    have hb := A.even_prop_obj b
    rw [Category.assoc, Functor.LaxBraided.braided, braidHom, A.oddScale₂_of_even_left _ hb]
    simp [A.prodProj_of_even_left (A.even_prop_obj c)]

instance isModular : IsModularCategory ℂ K.Extension :=
  isModularCategory_of_not_muegerCentre ℂ K.not_muegerCentre

end Coefficients

/-- Coefficients for the odd ambient give a unitary minimal modular extension. -/
theorem exists_unitaryExtension (A : OddAmbient B) (K : A.Coefficients) :
    ∃ M : MinimalModularExtension B, M.IsUnitaryExtension :=
  ⟨{ carrier := K.Extension
     incl := K.inclExtension
     centralizer_eq := K.centralizer_inclExtension }, K.isUnitary, K.hasPositiveDimensions⟩

end OddAmbient

end Canon

end
