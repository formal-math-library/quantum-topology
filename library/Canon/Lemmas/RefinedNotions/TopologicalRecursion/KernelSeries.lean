/-
The series of the non-perturbative kernels in the forms that belong to `v du`.
-/
import Canon.Lemmas.AdditionalLemmas.TopologicalRecursion.EvalNeg
import Canon.Lemmas.FurtherTheory.NonperturbativeKernel

/-!
# The formula for the kernels with the forms of `v du`

The series of `TopologicalRecursion.nonperturbativeKernel` is made of the forms `S.form`, taken at
`-ħ`.  It is the series of Borot and Eynard at `ħ`, made of the forms `(-1)^n S.form h n`, and there
is no other sign in it.

## Main results

* `RefinedNotions.TopologicalRecursion.evalNegHom_chainSeries`: the exponential of the integrals.
* `RefinedNotions.TopologicalRecursion.nonperturbativeKernel_snd_eq`: the series of the kernels.
-/

noncomputable section

namespace RefinedNotions.TopologicalRecursion

open Filter Set PowerSeries _root_.TopologicalRecursion
open scoped Topology Manifold ContDiff Real

/-- Replacing the variable by its negative in an exponential. -/
theorem evalNegHom_exp_subst {F : ℂ⟦X⟧} (hF : constantCoeff F = 0) :
    evalNegHom ((exp ℂ).subst F) = (exp ℂ).subst (evalNegHom F) := by
  have h (G : ℂ⟦X⟧) : evalNegHom G = G.subst ((-1 : ℂ) • (X : ℂ⟦X⟧)) := rescale_eq_subst (-1) G
  rw [h, h, subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' hF) (HasSubst.smul_X' (-1))]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The integral of a multiple of a form in `n` points. -/
theorem iteratedIntegral_smul (c : ℂ) : ∀ (n : ℕ) (γ : Fin n → ℝ → X) (f : (Fin n → X) → ℂ),
    iteratedIntegral n γ (c • f) = c * iteratedIntegral n γ f
  | 0, _, _ => rfl
  | n + 1, γ, f => by
    have h (p : X) : iteratedIntegral n (Fin.tail γ) (fun q => (c • f) (Fin.cons p q)) =
        c * iteratedIntegral n (Fin.tail γ) fun q => f (Fin.cons p q) :=
      iteratedIntegral_smul c n (Fin.tail γ) fun q => f (Fin.cons p q)
    simp only [iteratedIntegral, h, integralAlong, mul_assoc, intervalIntegral.integral_const_mul]

variable [RiemannSurface X] [CompactSpace X] [ConnectedSpace X] {x ℓ : X → ℂ} {g : ℕ}
  {A B : Fin g → ℝ → X} (S : EynardOrantin.SpectralCurve x ℓ A B)

/-- The exponential of the integrals of the forms `S.form`, taken at `-ħ`, is the exponential of
`∑ ħ^(2h-2+n) / n! ∫_c ⋯ ∫_c ω^h_n` for the forms `ω^h_n = (-1)^n S.form h n`. -/
theorem evalNegHom_chainSeries {ι : Type*} [Fintype ι] (w : ι → ℂ) (γ : ι → ℝ → X) :
    evalNegHom (chainSeries S w γ) = (exp ℂ).subst (PowerSeries.mk fun χ => if χ = 0 then 0 else
      ∑ h ∈ Finset.range (χ + 2), ((χ + 2 - 2 * h).factorial : ℂ)⁻¹ *
        ∑ e : Fin (χ + 2 - 2 * h) → ι, (∏ i, w (e i)) *
          iteratedIntegral (χ + 2 - 2 * h) (γ ∘ e)
            ((-1 : ℂ) ^ (χ + 2 - 2 * h) • S.form h (χ + 2 - 2 * h))) := by
  unfold chainSeries
  rw [evalNegHom_exp_subst (by simp)]
  congr 1
  ext χ
  rw [AdditionalLemmas.TopologicalRecursion.coeff_evalNegHom, coeff_mk, coeff_mk]
  split_ifs with hχ
  · exact mul_zero _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [mul_left_comm, Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun e _ => ?_)
  rw [iteratedIntegral_smul, mul_left_comm]
  refine congrArg _ ?_
  obtain hn | hn := Nat.eq_zero_or_pos (χ + 2 - 2 * h)
  · have h0 : iteratedIntegral (χ + 2 - 2 * h) (γ ∘ e) (S.form h (χ + 2 - 2 * h)) = 0 := by
      revert e
      rw [hn]
      intro e
      simp [iteratedIntegral, EynardOrantin.SpectralCurve.form]
    rw [h0, mul_zero, mul_zero]
  · have h1 : χ + 2 - 2 * h + 2 * h = χ + 2 := by omega
    have h2 : (-1 : ℂ) ^ χ = (-1) ^ (χ + 2 - 2 * h) := by
      have h3 := congrArg (fun m => (-1 : ℂ) ^ m) h1
      simpa [pow_add, pow_mul] using h3.symm
    rw [h2]

/-- The mean over the terms of the theta function of series that are taken at `-ħ`. -/
theorem thetaMean_eq (τ : Matrix (Fin g) (Fin g) ℂ) (μ ν z : Fin g → ℂ)
    (F : (Fin g → ℂ) → ℂ⟦X⟧) : thetaMean τ μ ν z F = PowerSeries.mk fun χ =>
      (∑' p : Fin g → ℤ, RiemannSurface.thetaTerm τ μ ν z p *
        coeff χ (evalNegHom (F fun i => p i + μ i))) /
          RiemannSurface.thetaWithCharacteristic τ μ ν z := by
  ext χ
  simp only [thetaMean, coeff_mk, AdditionalLemmas.TopologicalRecursion.coeff_evalNegHom]
  rw [← mul_div_assoc, ← tsum_mul_left]
  simp only [mul_left_comm]

/-- **The formula of Borot and Eynard for the series of the kernels**, with the forms
`ω^h_n = (-1)^n S.form h n`: the exponential of `∑ ħ^(2h-2+n) / n! ∫ ⋯ ∫ ω^h_n`, integrated over
the paths and over the cycles `B`, divided by that over the cycles alone.  On the terms of the theta
function the derivatives `∇ / 2πi` are the weights `p + μ` of the cycles.  The variable is `ħ`
itself. -/
theorem nonperturbativeKernel_snd_eq {η : Fin g → X → ℂ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (hη : IsPeriodData A B η τ) {vA vB : Fin g → ℝ → ℂ} {N : ℕ} {γ : Fin N → ℝ → X}
    {v : Fin N → ℝ → ℂ} (h : ∀ i, IsLogBranch ℓ (A i) (vA i) ∧ IsLogBranch ℓ (B i) (vB i))
    (hv : ∀ k, IsLogBranch ℓ (γ k) (v k)) (μ ν : Fin g → ℂ) (ħ : ℂ) :
    let action (γ : ℝ → X) (v : ℝ → ℂ) : ℂ := ∫ t in (0 : ℝ)..1, v t * formAlong S.du γ t
    let ζ := thetaArgument τ (fun i => action (A i) (vA i)) (fun i => action (B i) (vB i)) ħ
    let a : Fin g → ℂ := fun i => ∑ k, integralAlong (η i) (γ k)
    let form (k n : ℕ) : (Fin n → X) → ℂ := (-1 : ℂ) ^ n • S.form k n
    let series {ι : Type} [Fintype ι] (w : ι → ℂ) (γ : ι → ℝ → X) : ℂ⟦X⟧ :=
      (exp ℂ).subst (PowerSeries.mk fun χ => if χ = 0 then 0 else
        ∑ k ∈ Finset.range (χ + 2), ((χ + 2 - 2 * k).factorial : ℂ)⁻¹ *
          ∑ e : Fin (χ + 2 - 2 * k) → ι, (∏ i, w (e i)) *
            iteratedIntegral (χ + 2 - 2 * k) (γ ∘ e) (form k (χ + 2 - 2 * k)))
    let mean (z : Fin g → ℂ) (F : (Fin g → ℂ) → ℂ⟦X⟧) : ℂ⟦X⟧ := PowerSeries.mk fun χ =>
      (∑' p : Fin g → ℤ, RiemannSurface.thetaTerm τ μ ν z p * coeff χ (F fun i => p i + μ i)) /
        RiemannSurface.thetaWithCharacteristic τ μ ν z
    (nonperturbativeKernel S h hv μ ν ħ).2 =
      mean (ζ + a) (fun p => series (Sum.elim (fun _ => 1) p) (Sum.elim γ B)) *
        (mean ζ fun p => series p B)⁻¹ := by
  intro action ζ a form series mean
  rw [FurtherTheory.nonperturbativeKernel_eq S μ ν ħ h hv hη]
  simp only [thetaMean_eq, evalNegHom_chainSeries]
  rfl

end RefinedNotions.TopologicalRecursion
