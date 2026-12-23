/-
Teleman's classification from the calculus of gluing and forgetting.
-/
import Canon.Lemmas.StableMappingClass.Recon.Assembly.Targets
import Canon.Lemmas.StableMappingClass.Recon.Bridge.Proofs.FreeOfDeligneMumford
import Canon.Lemmas.StableMappingClass.Recon.Semisimple.Target

/-!
# Teleman's classification from the calculus of gluing and forgetting

Freeness in large genus follows from the rules of gluing and forgetting, so these rules give
reconstruction, also in the explicit form of rank one.

## Main results

* `StableMappingClass.Recon.hasFreeClasses_of_gluingCalculus`: freeness in large genus.
* `StableMappingClass.Recon.exists_rMatrix_of_gluingCalculus`: reconstruction.
* `StableMappingClass.Recon.exists_rMatrix_exp_of_gluingCalculus`: rank one.
-/

open ModuliIntersectionData

noncomputable section

namespace StableMappingClass.Recon

variable (hG : ∀ M : ModuliIntersectionData.{1}, M.IsDeligneMumford → ForgetFacts M)
  (hB : ∀ M : ModuliIntersectionData.{1}, M.IsDeligneMumford → GluingBaseChange M)
  (hC : ∀ M : ModuliIntersectionData.{1}, M.IsDeligneMumford → GluingCalculus M)

include hG hB hC

/-- Freeness in large genus. -/
theorem hasFreeClasses_of_gluingCalculus (M : ModuliIntersectionData.{1})
    (hM : M.IsDeligneMumford) : HasFreeClasses M :=
  exists_isFreeUpTo_of_isDeligneMumford hM (hC M hM).toPsiGluingFacts (hG M hM) (hB M hM)

/-- **Teleman's reconstruction**, given the calculus of gluing and forgetting. -/
theorem exists_rMatrix_of_gluingCalculus :
    (∃ M : ModuliIntersectionData.{1}, M.IsDeligneMumford) ∧
    ∀ M : ModuliIntersectionData.{1}, M.IsDeligneMumford →
      ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (F : UnitalCohFT M V),
        F.IsSemisimple → ∃ (R : RMatrix F.pairing)
            (Θ : ∀ g n, (Fin n → V) → ComplexCohomology (M.space g n)),
          M.IsTranslation (R.translationCoeff F.unit)
              (fun g n => ⇑(F.degreeZero.omega g n)) Θ ∧
            M.IsRMatrixAction F.pairing_nondegenerate R Θ (fun g n => ⇑(F.omega g n)) :=
  exists_rMatrix_of_facts hG hB hC (hasFreeClasses_of_gluingCalculus hG hB hC)

/-- **Reconstruction in rank one**, given the calculus of gluing and forgetting. -/
theorem exists_rMatrix_exp_of_gluingCalculus :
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
  exists_rMatrix_exp_of_exists_rMatrix (exists_rMatrix_of_gluingCalculus hG hB hC).2

end StableMappingClass.Recon
