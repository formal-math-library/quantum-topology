import Canon.Lemmas.TensorCat.Condensation.CenterFactorization
import Canon.Lemmas.TensorCat.Condensation.Transport
import Canon.Lemmas.TensorCat.FPGauss.PhaseBasic
import Canon.Lemmas.TensorCat.WittGroup.ClassMonoid
import Canon.Lemmas.TensorCat.WittDimension

/-!
# The phase of the Frobenius–Perron Gauss sum

For a braided fusion category `C` over `ℂ` the phase `g / ‖g‖` of the Frobenius–Perron Gauss
sum `g`, a substitute for the multiplicative central charge that needs no twist.

The phase itself and its first properties are in `Canon.Lemmas.TensorCat.FPGauss.PhaseBasic`.

* `TensorCat.gaussPhase_revBraided_mul`: reversing the braiding of a category with trivial Müger
  centre inverts the phase.
* `TensorCat.gaussPhase_localMod`: a category with trivial Müger centre and the category of
  local modules over a condensable algebra of it have the same phase.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe u u₁ u₂ u₃

namespace TensorCat

variable {C : Type u₁} [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [IsFusion ℂ C]

section Nondegenerate

open NondegenerateBraidedFusionCat

attribute [local instance] NondegenerateBraidedFusionCat.category
  NondegenerateBraidedFusionCat.preadditive NondegenerateBraidedFusionCat.linear
  NondegenerateBraidedFusionCat.monoidalCategory NondegenerateBraidedFusionCat.braidedCategory
  isFusion_obj

/-- Reversing the braiding of a category with trivial Müger centre inverts the phase. -/
theorem gaussPhase_revBraided_mul [IsFusion ℂ (RevBraided C)] (hC : HasTrivialMugerCenter C) :
    gaussPhase (RevBraided C) * gaussPhase C = 1 := by
  obtain ⟨C₀, h₀⟩ := exists_nondegenerateBraidedFusionCat_isBraidedEquivalent ℂ C hC
  obtain ⟨D₀, hD₀⟩ := exists_isBraidedEquivalent_revBraided C₀
  obtain ⟨P, hP⟩ := exists_isProduct C₀ D₀
  obtain ⟨A, _, _, _, _, _, _, hA, pZ, lZ, hI, hZ⟩ := isCenter_of_isProduct_revBraided hD₀ hP
  obtain rfl := hI.preadditive_eq
  obtain rfl := hI.linear_eq
  have : IsFusion ℂ (DrinfeldCenter A) := DrinfeldCenter.isFusion_of_isFusion_of_charZero ℂ
  obtain ⟨T, hTm, hT, hb⟩ := hP
  have hr : IsBraidedEquivalent ℂ (RevBraided C) D₀.Obj :=
    (show IsBraidedEquivalent ℂ (RevBraided C) (RevBraided C₀.Obj) from h₀.reverse).trans
      hD₀.symm
  rw [hr.gaussPhase_eq, h₀.gaussPhase_eq, mul_comm, ← hT.gaussPhase_eq_mul hb,
    hZ.gaussPhase_eq, gaussPhase_drinfeldCenter A]

end Nondegenerate

/-- The phases of a category with trivial Müger centre and of the centralizer of its image in
the centre of the category of modules over a condensable algebra are inverse to each other. -/
theorem gaussPhase_mul_centralizer_central [MonoidalPreadditive C] [MonoidalLinear ℂ C] {A : C}
    [MonObj A] [IsCommMonObj A]
    [IsFusion ℂ (centralizer (ProjMod.central A).essImage).FullSubcategory]
    (hM : HasTrivialMugerCenter C) (hA : IsCondensable ℂ A) :
    gaussPhase C * gaussPhase (centralizer (ProjMod.central A).essImage).FullSubcategory = 1 := by
  obtain ⟨hT, -, -⟩ := ProjMod.factorization_central ℂ hM hA
  obtain ⟨hZ, -⟩ := ProjMod.isFusion_drinfeldCenter ℂ hA
  have hP : IsFusion ℂ (ProjMod A) := ProjMod.isFusion ℂ hA
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := DrinfeldCenter (ProjMod A))
  have hb : IsProdBraided (((ProjMod.central A).prod
      (centralizer (ProjMod.central A).essImage).ι) ⋙ tensor (DrinfeldCenter (ProjMod A))) :=
    isProdBraided_prod_comp_tensor _ _ fun X Y =>
      (Y.property _ ((ProjMod.central A).obj_mem_essImage X)).symm
  rw [← hT.gaussPhase_eq_mul hb, gaussPhase_drinfeldCenter]

/-- A category with trivial Müger centre and the category of local modules over a condensable
algebra of it have the same phase. -/
theorem gaussPhase_localMod [MonoidalPreadditive C] [MonoidalLinear ℂ C] [HasCoequalizers C]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] {A : C} [MonObj A]
    [IsCommMonObj A] [IsFusion ℂ (LocalMod A)] (hM : HasTrivialMugerCenter C)
    (hA : IsCondensable ℂ A) : gaussPhase (LocalMod A) = gaussPhase C := by
  have : IsIdempotentComplete C :=
    SemisimpleAbelian.isIdempotentComplete_of_isLocallyFinite (k := ℂ)
  obtain ⟨-, hK, hKM⟩ := ProjMod.factorization_central ℂ hM hA
  have : IsFusion ℂ (RevBraided (centralizer (ProjMod.central A).essImage).FullSubcategory) :=
    inferInstanceAs (IsFusion ℂ (centralizer (ProjMod.central A).essImage).FullSubcategory)
  have hL : IsBraidedEquivalent ℂ (LocalMod A)
      (RevBraided (centralizer (ProjMod.central A).essImage).FullSubcategory) :=
    ⟨LocalMod.toCentralizer hA.2.1, inferInstance, IsTensorFunctor.of_isEquivalence _,
      inferInstance⟩
  rw [hL.gaussPhase_eq]
  exact mul_right_cancel₀ (gaussPhase_ne_zero hKM)
    ((gaussPhase_revBraided_mul hKM).trans (gaussPhase_mul_centralizer_central hM hA).symm)

end TensorCat
