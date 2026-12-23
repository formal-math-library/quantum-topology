/-
Uniqueness and rank-one reconstruction on the Deligne–Mumford spaces.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Existence
import Canon.Lemmas.StableMappingClass.Recon.Assembly.Duality
import Canon.Lemmas.StableMappingClass.Recon.Assembly.RankOneCorollary
import Canon.Lemmas.StableMappingClass.Recon.Assembly.Uniqueness

/-!
# Uniqueness and rank-one reconstruction on the Deligne–Mumford spaces

The Deligne–Mumford data exist and have the intersection facts, so uniqueness of the `R`-matrix
follows from independence in large genus, and rank-one reconstruction from reconstruction.

## Main results

* `StableMappingClass.Recon.rMatrix_unique_of_hasIndependentClasses`.
* `StableMappingClass.Recon.exists_rMatrix_exp_of_exists_rMatrix`.
-/

open ModuliIntersectionData

noncomputable section

namespace StableMappingClass.Recon

/-- **Uniqueness of the `R`-matrix**, given independence in large genus. -/
theorem rMatrix_unique_of_hasIndependentClasses
    (hK : ∀ M : ModuliIntersectionData.{1}, M.IsDeligneMumford → HasIndependentClasses M) :
    (∃ M : ModuliIntersectionData.{1}, M.IsDeligneMumford) ∧
    ∀ M : ModuliIntersectionData.{1}, M.IsDeligneMumford →
      ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (F : UnitalCohFT M V),
        F.IsSemisimple → F.IsEven → ∀ (R R' : RMatrix F.pairing)
          (Θ Θ' : ∀ g n, (Fin n → V) → ComplexCohomology (M.space g n)),
          M.IsTranslation (R.translationCoeff F.unit) (fun g n => ⇑(F.degreeZero.omega g n)) Θ →
          M.IsRMatrixAction F.pairing_nondegenerate R Θ (fun g n => ⇑(F.omega g n)) →
          M.IsTranslation (R'.translationCoeff F.unit) (fun g n => ⇑(F.degreeZero.omega g n)) Θ' →
          M.IsRMatrixAction F.pairing_nondegenerate R' Θ' (fun g n => ⇑(F.omega g n)) → R = R' :=
  ⟨Moduli.exists_moduliIntersectionData_isDeligneMumford,
    fun M hM V _ _ _ F hF _ R R' Θ Θ' h₁ h₂ h₃ h₄ => rMatrix_unique_of_facts M
      (intersectionFacts_of_isDeligneMumford hM) (hK M hM) V F hF R R' Θ Θ' h₁ h₂ h₃ h₄⟩

/-- **Reconstruction in rank one**, given reconstruction of semisimple theories. -/
theorem exists_rMatrix_exp_of_exists_rMatrix
    (hrec : ∀ M : ModuliIntersectionData.{1}, M.IsDeligneMumford →
      ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (F : UnitalCohFT M V),
        F.IsSemisimple → ∃ (R : RMatrix F.pairing)
            (Θ : ∀ g n, (Fin n → V) → ComplexCohomology (M.space g n)),
          M.IsTranslation (R.translationCoeff F.unit)
              (fun g n => ⇑(F.degreeZero.omega g n)) Θ ∧
            M.IsRMatrixAction F.pairing_nondegenerate R Θ (fun g n => ⇑(F.omega g n))) :
    (∃ M : ModuliIntersectionData.{1}, M.IsDeligneMumford) ∧
    ∀ M : ModuliIntersectionData.{1}, M.IsDeligneMumford →
      ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (F : UnitalCohFT M V)
        (θ : ℂ), Module.finrank ℂ V = 1 → Submodule.span ℂ {F.unit} = ⊤ →
        F.pairing F.unit F.unit = θ → θ ≠ 0 →
        F.IsSemisimple ∧
        (∀ g n, 2 < 2 * g + n →
          F.degreeZero.omega g n (fun _ => F.unit) = θ ^ (1 - (g : ℤ)) • 1) ∧
        ∃ (a : ℕ → ℂ) (R : RMatrix F.pairing)
          (Θ : ∀ g n, (Fin n → V) → ComplexCohomology (M.space g n)),
          (∀ k, Even k → a k = 0) ∧
          R.series = PowerSeries.map (algebraMap ℂ (Module.End ℂ V))
            ((PowerSeries.exp ℂ).subst (PowerSeries.mk a)) ∧
          (∀ k, R.translationCoeff F.unit k = PowerSeries.coeff k
            (PowerSeries.X * (1 - (PowerSeries.exp ℂ).subst (-PowerSeries.mk a))) • F.unit) ∧
          (∀ k < 2, R.translationCoeff F.unit k = 0) ∧
          M.IsTranslation (R.translationCoeff F.unit) (fun g n => ⇑(F.degreeZero.omega g n)) Θ ∧
          M.IsRMatrixAction F.pairing_nondegenerate R Θ (fun g n => ⇑(F.omega g n)) :=
  ⟨Moduli.exists_moduliIntersectionData_isDeligneMumford,
    fun M hM V _ _ _ F θ hfin hspan hθ h0 => exists_rMatrix_exp_of_reconstruction M
      (intersectionFacts_of_isDeligneMumford hM) F θ hfin hspan hθ h0 fun hF => hrec M hM V F hF⟩

end StableMappingClass.Recon
