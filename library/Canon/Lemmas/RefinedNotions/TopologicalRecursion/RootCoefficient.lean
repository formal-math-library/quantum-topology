/-
The first coefficient of the non-perturbative root.
-/
import Canon.Lemmas.FurtherTheory.FinitePart.Series
import Canon.Lemmas.FurtherTheory.RamifiedRoot.Cases

/-!
# The first coefficient of the series `J^np`

## Main result

* `RefinedNotions.TopologicalRecursion.coeff_one_of_isRamifiedRoot`: the first coefficient of the
  series from a ramification point, through the first coefficients of the series of integrals.
-/

noncomputable section

open PowerSeries TopologicalRecursion FurtherTheory

namespace RefinedNotions.TopologicalRecursion

/-- The first coefficient of a mean over the terms of a theta function. -/
theorem coeff_one_thetaMean {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (μ ν z : Fin g → ℂ)
    (F : (Fin g → ℂ) → ℂ⟦X⟧) : coeff 1 (thetaMean τ μ ν z F) =
      -((∑' p : Fin g → ℤ, RiemannSurface.thetaTerm τ μ ν z p * coeff 1 (F fun i => p i + μ i)) /
        RiemannSurface.thetaWithCharacteristic τ μ ν z) := by
  rw [thetaMean, evalNegHom, coeff_rescale, coeff_mk, pow_one, neg_one_mul]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {x ℓ : X → ℂ} {g : ℕ} {A B : Fin g → ℝ → X}
  {S : EynardOrantin.SpectralCurve x ℓ A B} {η : Fin g → X → ℂ} {τ : Matrix (Fin g) (Fin g) ℂ}
  {σ : X → X} {hη : IsPeriodData A B η τ} {hσ : IsInversion x ℓ σ} {vA vB : Fin g → ℝ → ℂ}
  {μ ν : Fin g → ℂ} {γ : ℝ → X} {v z : ℝ → ℂ} {ħ r : ℂ} {T : ℂ⟦X⟧}

/-- Twice the first coefficient of the series `J^np` from a ramification point is the mean of the
first coefficients for the cycles `B`, less that for these cycles and the two paths. -/
theorem coeff_one_of_isRamifiedRoot (h : IsRamifiedRoot S hη hσ vA vB μ ν γ v z ħ r T)
    (h0 : γ 0 ∈ S.ramification) :
    let action (γ : ℝ → X) (v : ℝ → ℂ) : ℂ := ∫ t in (0 : ℝ)..1, v t * formAlong S.du γ t
    let ζ := thetaArgument τ (fun i => action (A i) (vA i)) (fun i => action (B i) (vB i)) ħ
    let a : Fin g → ℂ := fun i => integralAlong (η i) γ + integralAlong (η i) (σ ∘ γ)
    let mean (z : Fin g → ℂ) (F : (Fin g → ℂ) → ℂ) : ℂ :=
      (∑' p : Fin g → ℤ, RiemannSurface.thetaTerm τ μ ν z p * F fun i => p i + μ i) /
        RiemannSurface.thetaWithCharacteristic τ μ ν z
    RiemannSurface.thetaWithCharacteristic τ μ ν ζ ≠ 0 ∧
      RiemannSurface.thetaWithCharacteristic τ μ ν (ζ + a) ≠ 0 ∧
      2 * coeff 1 T = (mean ζ fun p => coeff 1 (chainSeries S p B)) - mean (ζ + a) fun p =>
        coeff 1 (finitePartSeries S z (Sum.elim (fun _ => 1) p) (Sum.elim ![γ, σ ∘ γ] B)) := by
  intro action ζ a mean
  obtain ⟨_, _, _, _, _, _, _, _, hT, hT0⟩ :=
    Supplements.RamifiedRoot.isRamifiedRoot_and_mem_iff.1 ⟨h, h0⟩
  rw [IsRamifiedRoot.thetaQuotient] at hT
  have h1 := (exists_sq_eq_thetaMean_iff (fun p => constantCoeff_finitePartSeries S z _ _)
    fun p => constantCoeff_chainSeries S p B).1 ⟨T, hT, hT0⟩
  refine ⟨h1.2, h1.1, ?_⟩
  have h2 := constantCoeff_thetaMean τ μ ν (ζ + a) fun p =>
    constantCoeff_finitePartSeries S z (Sum.elim (fun _ => 1) p) (Sum.elim ![γ, σ ∘ γ] B)
  have h3 := constantCoeff_thetaMean τ μ ν ζ fun p => constantCoeff_chainSeries S p B
  rw [div_self h1.1] at h2
  rw [div_self h1.2] at h3
  have h4 := congrArg (coeff 1) ((congrArg (· * _) hT).trans
    ((mul_assoc _ _ _).trans (congrArg _ (PowerSeries.inv_mul_cancel _ (h3 ▸ one_ne_zero)))))
  rw [mul_one, sq, coeff_one_mul, coeff_one_mul, map_mul, hT0, h3, coeff_one_thetaMean,
    coeff_one_thetaMean] at h4
  linear_combination h4

end RefinedNotions.TopologicalRecursion

end
