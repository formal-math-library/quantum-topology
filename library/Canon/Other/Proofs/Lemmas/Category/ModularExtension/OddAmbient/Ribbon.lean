import Canon.Other.Proofs.Lemmas.Category.ModularExtension.OddAmbient.Braiding
import Canon.Other.Proofs.Lemmas.Category.ModularExtension.OddAmbient.Evaluation

/-!
# The twist of the extension by the odd objects

The twist of the extension is balanced for the deformed braiding and commutes with duals. The
Drinfeld morphism of the extension is that of the ambient category scaled on the odd part, so the
pivotal morphism is unchanged and dimensions of odd objects are multiplied by a positive number.

## Main results

* `Canon.OddAmbient.Coefficients.twistHom_prodObj`
* `Canon.OddAmbient.Coefficients.twistHom_rightDual`
* `Canon.OddAmbient.Coefficients.drinfeld_eval`
* `Canon.OddAmbient.Coefficients.coev_pivotal_eval`
-/

open CategoryTheory MonoidalCategory ExactPairing Limits ComplexConjugate

noncomputable section

namespace Canon

universe v u

variable {B : Type u} [Category.{v} B] [Abelian B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] [RigidCategory B]

namespace OddAmbient

variable (A : OddAmbient B)

/-- Multiplying the odd part by one does nothing. -/
theorem oddScale_one (X : A.carrier) : A.oddScale 1 X = 𝟙 X := by
  simp [oddScale]

/-- Two multiplications of the odd part multiply the scalars. -/
@[reassoc]
theorem oddScale_comp (z w : ℂ) (X : A.carrier) :
    A.oddScale z X ≫ A.oddScale w X = A.oddScale (z * w) X := by
  simp only [oddScale, Preadditive.add_comp, Preadditive.comp_add, Category.id_comp,
    Category.comp_id, Linear.smul_comp, Linear.comp_smul, A.oddProj_idem]
  module

namespace Coefficients

variable {A} (K : A.Coefficients)

/-- The twist of the extension is natural. -/
@[reassoc]
theorem twistHom_naturality {X Y : A.carrier} (f : X ⟶ Y) :
    f ≫ K.twistHom Y = K.twistHom X ≫ f := by
  simp [twistHom, RibbonCategory.twist_naturality_assoc, A.oddScale_naturality]

/-- The twist of the extension is inverted by `twistInv`. -/
@[reassoc]
theorem twistHom_twistInv (X : A.carrier) : K.twistHom X ≫ K.twistInv X = 𝟙 X := by
  rw [twistHom, twistInv, Category.assoc, A.oddScale_comp_assoc, mul_comm, K.phase_mul_conj,
    A.oddScale_one, Category.id_comp, Iso.hom_inv_id]

/-- `twistInv` is inverted by the twist of the extension. -/
@[reassoc]
theorem twistInv_twistHom (X : A.carrier) : K.twistInv X ≫ K.twistHom X = 𝟙 X := by
  rw [twistHom, twistInv, Category.assoc, Iso.inv_hom_id_assoc, A.oddScale_comp,
    K.phase_mul_conj, A.oddScale_one]

/-- The deformed braiding, seen in the ambient category. -/
@[reassoc]
theorem braidHom_prodι (X Y : A.carrier) :
    K.braidHom X Y ≫ A.prodι Y X = A.prodι X Y ≫ A.oddScale₂ K.phase X Y ≫ (β_ X Y).hom := by
  simp only [braidHom, Category.assoc, A.prodπ_ι]
  rw [← A.prodProj_braiding, A.oddScale₂_prodProj_assoc, A.prodι_proj_assoc]

/-- The deformed double braiding, seen in the ambient category. -/
@[reassoc]
theorem braidHom_braidHom_prodι (X Y : A.carrier) :
    K.braidHom X Y ≫ K.braidHom Y X ≫ A.prodι X Y =
      A.prodι X Y ≫ A.oddScale₂ (K.phase * K.phase) X Y ≫ (β_ X Y).hom ≫ (β_ Y X).hom := by
  rw [K.braidHom_prodι, K.braidHom_prodι_assoc, ← A.oddScale₂_braiding_assoc A.braided,
    A.oddScale₂_comp_assoc]

/-- The comparison of the twists of a product of two objects of the extension with the product of
their twists. -/
theorem prodProj_oddScale {X Y : A.carrier} (hX : A.inExtension X) (hY : A.inExtension Y) :
    A.prodProj X Y ≫ A.oddScale (conj K.phase) (X ⊗ Y) =
      A.prodProj X Y ≫ A.oddScale₂ (K.phase * K.phase) X Y ≫
        (A.oddScale (conj K.phase) X ⊗ₘ A.oddScale (conj K.phase) Y) := by
  refine A.tensor_hom_ext_homogeneous hX hY fun H L i j hH hL => ?_
  rw [← A.prodProj_naturality_assoc, ← A.prodProj_naturality_assoc,
    ← A.oddScale₂_naturality_assoc, ← A.oddScale_naturality, tensorHom_comp_tensorHom,
    ← A.oddScale_naturality, ← A.oddScale_naturality, ← tensorHom_comp_tensorHom]
  simp only [← Category.assoc]
  congr 1
  rcases hH with hH | hH <;> rcases hL with hL | hL
  · simp [A.oddScale_of_prop _ (A.even.prop_tensor _ _ hH hL), A.oddScale_of_prop _ hH,
      A.oddScale_of_prop _ hL, A.oddScale₂_of_even_left _ hH]
  · simp [A.oddScale_of_isOdd _ (hL.tensor_left hH), A.oddScale_of_prop _ hH,
      A.oddScale_of_isOdd _ hL, A.oddScale₂_of_even_left _ hH, MonoidalLinear.whiskerLeft_smul,
      tensorHom_def]
  · simp [A.oddScale_of_isOdd _ (hH.tensor_right hL), A.oddScale_of_prop _ hL,
      A.oddScale_of_isOdd _ hH, A.oddScale₂_of_even_right _ _ hL,
      MonoidalLinear.smul_whiskerRight, tensorHom_def]
  · have h : conj K.phase * conj K.phase * (K.phase * K.phase) = 1 := by
      rw [mul_mul_mul_comm, mul_comm (conj K.phase), K.phase_mul_conj, one_mul]
    rw [A.prodProj_of_isOdd hH hL, A.oddScale_of_isOdd _ hH, A.oddScale_of_isOdd _ hL,
      A.oddScale₂_of_isOdd _ hH hL]
    simp [oddScale, oddProj, tensorHom_def, MonoidalLinear.smul_whiskerRight,
      MonoidalLinear.whiskerLeft_smul, smul_smul, h]

/-- The twist of the extension is balanced. -/
theorem twistHom_prodObj {X Y : A.carrier} (hX : A.inExtension X) (hY : A.inExtension Y) :
    K.twistHom (A.prodObj X Y) =
      K.braidHom X Y ≫ K.braidHom Y X ≫ A.prodHom (K.twistHom X) (K.twistHom Y) := by
  have hb : ((β_ X Y).hom ≫ (β_ Y X).hom ≫
      ((RibbonCategory.twist X).hom ⊗ₘ (RibbonCategory.twist Y).hom)) ≫ A.prodProj X Y =
        A.prodProj X Y ≫ (β_ X Y).hom ≫ (β_ Y X).hom ≫
          ((RibbonCategory.twist X).hom ⊗ₘ (RibbonCategory.twist Y).hom) := by
    rw [A.prodProj_braiding_assoc, A.prodProj_braiding_assoc, A.prodProj_naturality]
    simp
  have hs : A.oddScale₂ (K.phase * K.phase) X Y ≫ (β_ X Y).hom ≫ (β_ Y X).hom ≫
      ((RibbonCategory.twist X).hom ⊗ₘ (RibbonCategory.twist Y).hom) =
      ((β_ X Y).hom ≫ (β_ Y X).hom ≫
        ((RibbonCategory.twist X).hom ⊗ₘ (RibbonCategory.twist Y).hom)) ≫
          A.oddScale₂ (K.phase * K.phase) X Y := by
    rw [A.oddScale₂_braiding_assoc A.braided, A.oddScale₂_braiding_assoc A.braided,
        A.oddScale₂_naturality]
    simp
  have h : K.twistHom (A.prodObj X Y) ≫ A.prodι X Y =
      (K.braidHom X Y ≫ K.braidHom Y X ≫ A.prodHom (K.twistHom X) (K.twistHom Y)) ≫
        A.prodι X Y := by
    calc K.twistHom (A.prodObj X Y) ≫ A.prodι X Y
        = (A.prodι X Y ≫ A.prodProj X Y) ≫ ((β_ X Y).hom ≫ (β_ Y X).hom ≫
            ((RibbonCategory.twist X).hom ⊗ₘ (RibbonCategory.twist Y).hom)) ≫
              A.oddScale (conj K.phase) (X ⊗ Y) := by
          rw [← K.twistHom_naturality, A.prodι_proj, twistHom, RibbonCategory.twist_tensor]
      _ = A.prodι X Y ≫ ((β_ X Y).hom ≫ (β_ Y X).hom ≫
            ((RibbonCategory.twist X).hom ⊗ₘ (RibbonCategory.twist Y).hom)) ≫
              A.prodProj X Y ≫ A.oddScale (conj K.phase) (X ⊗ Y) := by
          simp only [Category.assoc, ← reassoc_of% hb]
      _ = A.prodι X Y ≫ A.oddScale₂ (K.phase * K.phase) X Y ≫ (β_ X Y).hom ≫ (β_ Y X).hom ≫
            ((RibbonCategory.twist X).hom ⊗ₘ (RibbonCategory.twist Y).hom) ≫
              (A.oddScale (conj K.phase) X ⊗ₘ A.oddScale (conj K.phase) Y) := by
          rw [K.prodProj_oddScale hX hY]
          simp only [Category.assoc]
          rw [reassoc_of% hb, A.prodι_proj_assoc, reassoc_of% hs]
      _ = _ := by
          simp only [Category.assoc, A.prodHom_prodι, K.braidHom_braidHom_prodι_assoc, twistHom,
            tensorHom_comp_tensorHom]
  calc K.twistHom (A.prodObj X Y) = (K.twistHom (A.prodObj X Y) ≫ A.prodι X Y) ≫ A.prodπ X Y := by
        simp
    _ = _ := by rw [h]; simp

/-- The twist of a dual is the mate of the twist. -/
theorem twistHom_rightDual {X : A.carrier} (hX : A.inExtension X) :
    K.twistHom (Xᘁ : A.carrier) = (K.twistHom X)ᘁ := by
  rw [twistHom, twistHom, comp_rightAdjointMate, A.rightAdjointMate_oddScale _ hX,
    ← RibbonCategory.twist_rightDual, RibbonCategory.twist_naturality]

/-- The evaluation of the extension, with the scalar on the object instead of on its dual. -/
theorem eval_eq {X : A.carrier} (hX : A.inExtension X) :
    K.eval X = A.prodι (Xᘁ : A.carrier) X ≫
      (Xᘁ : A.carrier) ◁ A.oddScale K.assocScalar⁻¹ X ≫ ε_ X (Xᘁ : A.carrier) := by
  rw [eval, A.oddScale_rightDual_evaluation _ hX]

/-- The Drinfeld morphism of the extension is the ambient one scaled on the odd part. -/
theorem drinfeld_eval {X : A.carrier} (hX : A.inExtension X) :
    A.prodHom (A.oddScale K.phase X ≫ drinfeldMorphism X) (𝟙 (Xᘁ : A.carrier)) ≫
        K.eval (Xᘁ : A.carrier) =
      K.braidHom X (Xᘁ : A.carrier) ≫ K.eval X := by
  rw [K.eval_eq hX, K.braidHom_prodι_assoc, eval, A.prodHom_prodι_assoc]
  congr 1
  rw [tensorHom_id, ← comp_whiskerRight_assoc, Category.assoc, ← A.oddScale_naturality,
    A.oddScale_comp_assoc, comp_whiskerRight_assoc,
    drinfeldMorphism_whiskerRight_comp_evaluation, BraidedCategory.braiding_naturality_left_assoc,
    A.oddScale₂_braiding_assoc A.braided, ← A.oddScale_comp,
        MonoidalCategory.whiskerLeft_comp_assoc]
  congr 1
  have e : A.oddScale₂ K.phase (Xᘁ : A.carrier) X ≫
      (Xᘁ : A.carrier) ◁ A.oddScale K.assocScalar⁻¹ X =
        (Xᘁ : A.carrier) ◁ A.oddScale K.assocScalar⁻¹ X ≫
          A.oddScale₂ K.phase (Xᘁ : A.carrier) X := by
    rw [← id_tensorHom, A.oddScale₂_naturality]
  rw [reassoc_of% e, A.oddScale₂_evaluation _ hX, ← MonoidalCategory.whiskerLeft_comp_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, A.oddScale_comp, A.oddScale_comp, mul_comm]

/-- The dimension in the extension of an object coming from `B` is its ambient dimension; that of
an odd object is multiplied by the inverse of the scalar of the associator. -/
theorem coev_pivotal_eval (X : A.carrier) :
    K.coev X ≫ A.prodHom ((RibbonCategory.twist X).hom ≫ drinfeldMorphism X)
        (𝟙 (Xᘁ : A.carrier)) ≫ K.eval (Xᘁ : A.carrier) =
      η_ X (Xᘁ : A.carrier) ≫ (A.oddScale K.assocScalar⁻¹ X ≫
        (RibbonCategory.twist X).hom ≫ drinfeldMorphism X) ▷ (Xᘁ : A.carrier) ≫
          ε_ (Xᘁ : A.carrier) ((Xᘁ : A.carrier)ᘁ : A.carrier) := by
  simp only [coev, eval, A.prodHom_prodι_assoc, Category.assoc, A.prodπ_ι_assoc, tensorHom_id]
  rw [A.coevaluation_prodProj_assoc, ← comp_whiskerRight_assoc, ← A.oddScale_naturality]

end Coefficients

end OddAmbient

end Canon

end
