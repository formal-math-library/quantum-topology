/-
Rank-one reconstruction as a corollary of reconstruction.
-/
import Canon.Lemmas.StableMappingClass.Recon.Assembly.Line
import Canon.Lemmas.StableMappingClass.Recon.Assembly.ScalarMatrix

/-!
# Rank one from reconstruction

An `R`-matrix on a line is scalar, and a scalar series with `f(z) f(-z) = 1` is the exponential
of an odd series.  So reconstruction of a semisimple theory gives, on a line, the form
`exp (∑ a_k z^k)` of the `R`-matrix.

## Main results

* `StableMappingClass.Recon.exists_odd_series_eq`: an `R`-matrix on a line.
* `StableMappingClass.Recon.exists_rMatrix_exp_of_reconstruction`: the corollary.
-/

open PowerSeries

noncomputable section

namespace StableMappingClass.Recon

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {η : LinearMap.BilinForm ℂ V}

/-- **An `R`-matrix on a line is the exponential of an odd series.** -/
theorem exists_odd_series_eq (φ : V →ₗ[ℂ] ℂ) {one : V} (hφ : ∀ v, φ v • one = v)
    (hone : η one one ≠ 0) (R : RMatrix η) :
    ∃ a : ℕ → ℂ, (∀ k, Even k → a k = 0) ∧
      R.series = PowerSeries.map (algebraMap ℂ (Module.End ℂ V)) ((exp ℂ).subst (mk a)) := by
  have hone' : one ≠ 0 := fun h => hone (by rw [h, map_zero])
  have hφ1 : φ one = 1 := smul_left_injective ℂ hone' ((hφ one).trans (one_smul ℂ one).symm)
  let f : ℂ⟦X⟧ := mk fun k => φ (coeff k R.series one)
  have hend : ∀ k, coeff k R.series = algebraMap ℂ (Module.End ℂ V) (coeff k f) := fun k =>
    LinearMap.ext fun v => by
      rw [Module.algebraMap_end_apply, coeff_mk]
      conv_lhs => rw [← hφ v, map_smul, ← hφ (coeff k R.series one), smul_comm, hφ v]
  have h0 : constantCoeff f = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk, coeff_zero_series, Module.End.one_apply, hφ1]
  have hinv : evalNegHom f * f = 1 := by
    ext k
    have h := R.symplectic k one one
    rw [mul_comm, coeff_mul, coeff_one]
    simp only [hend, Module.algebraMap_end_apply, map_smul, LinearMap.smul_apply, smul_eq_mul] at h
    refine mul_right_cancel₀ hone ?_
    rw [Finset.sum_mul, ite_mul, one_mul, zero_mul, ← h]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [evalNegHom, coeff_rescale]
    ring
  obtain ⟨a, ha, hf⟩ := exists_odd_exp_subst_eq h0 hinv
  refine ⟨a, ha, PowerSeries.ext fun k => ?_⟩
  rw [coeff_map, ← hf]
  exact hend k

/-- **Reconstruction in rank one, from reconstruction.** -/
theorem exists_rMatrix_exp_of_reconstruction (M : ModuliIntersectionData.{1})
    (H : IntersectionFacts M) {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (F : UnitalCohFT M V) (θ : ℂ) (hfin : Module.finrank ℂ V = 1)
    (hspan : Submodule.span ℂ {F.unit} = ⊤) (hθ : F.pairing F.unit F.unit = θ) (h0 : θ ≠ 0)
    (hrec : F.IsSemisimple → ∃ (R : RMatrix F.pairing) (Θ : M.ClassFamily V),
      M.IsTranslation (R.translationCoeff F.unit) (fun g n => ⇑(F.degreeZero.omega g n)) Θ ∧
        M.IsRMatrixAction F.pairing_nondegenerate R Θ (fun g n => ⇑(F.omega g n))) :
    F.IsSemisimple ∧
      (∀ g n, 2 < 2 * g + n →
        F.degreeZero.omega g n (fun _ => F.unit) = θ ^ (1 - (g : ℤ)) • 1) ∧
      ∃ (a : ℕ → ℂ) (R : RMatrix F.pairing) (Θ : M.ClassFamily V),
        (∀ k, Even k → a k = 0) ∧
        R.series = PowerSeries.map (algebraMap ℂ (Module.End ℂ V))
          ((PowerSeries.exp ℂ).subst (PowerSeries.mk a)) ∧
        (∀ k, R.translationCoeff F.unit k = PowerSeries.coeff k
          (PowerSeries.X * (1 - (PowerSeries.exp ℂ).subst (-PowerSeries.mk a))) • F.unit) ∧
        (∀ k < 2, R.translationCoeff F.unit k = 0) ∧
        M.IsTranslation (R.translationCoeff F.unit) (fun g n => ⇑(F.degreeZero.omega g n)) Θ ∧
        M.IsRMatrixAction F.pairing_nondegenerate R Θ (fun g n => ⇑(F.omega g n)) := by
  have hne : F.unit ≠ 0 := fun h => h0 (by rw [← hθ, h, map_zero])
  obtain ⟨φ, hφ, hφ1⟩ := exists_lineCoord hne hspan
  have hF := isSemisimple_of_line φ hφ hθ h0 hφ1 H.pathConnectedSpace_zero_three hfin
  refine ⟨hF, fun g n h => ?_, ?_⟩
  · rw [degreeZero_of_line φ hφ H hF hθ hφ1 hfin h]
    simp [hφ1]
  obtain ⟨R, Θ, hΘ, hΩ⟩ := hrec hF
  obtain ⟨a, ha, hR⟩ := exists_odd_series_eq φ hφ (hθ.symm ▸ h0) R
  exact ⟨a, R, Θ, ha, hR, translationCoeff_scalar R (ha 0 Even.zero) hR F.unit,
    fun k hk => translationCoeff_of_lt_two R F.unit hk, hΘ, hΩ⟩

end StableMappingClass.Recon
