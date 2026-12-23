/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.NonperturbativeKernel
import Canon.Lemmas.Supplements.RamifiedRoot.Involution

/-!
# The non-perturbative root is an exponential

The square root of the kernel at a pair of points and its image under the involution is
`exp (∑_(χ ≥ -1) j_χ ħ^χ)`, and its leading exponent is the integral of `v du` from the base point
to the point.

## Main results

* `TopologicalRecursion.isNonperturbativeRoot_iff_exp`: the square roots as such exponentials.
-/

open FurtherTheory Set
open scoped Manifold ContDiff

namespace TopologicalRecursion

variable {g : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  [CompactSpace X] [ConnectedSpace X] {x ℓ : X → ℂ} {A B : Fin g → ℝ → X}
  {S : EynardOrantin.SpectralCurve x ℓ A B} {η : Fin g → X → ℂ} {τ : Matrix (Fin g) (Fin g) ℂ}
  {σ : X → X} {hσ : IsInversion x ℓ σ} {vA vB : Fin g → ℝ → ℂ} {μ ν ζ a : Fin g → ℂ} {γ : ℝ → X}
  {v : ℝ → ℂ} {ħ r : ℂ} {T : PowerSeries ℂ}

/-- Along the image of a path `v du` has the same integral, because `u` and `v` change their
signs. -/
theorem integral_mul_formAlong_involution (hσ : IsInversion x ℓ σ)
    (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) :
    ∫ t in (0 : ℝ)..1, (-v) t * formAlong S.du (σ ∘ γ) t =
      ∫ t in (0 : ℝ)..1, v t * formAlong S.du γ t := by
  simp only [Supplements.RamifiedRoot.formAlong_du_comp hσ hγ, Pi.neg_apply, neg_mul_neg]

/-- **The square root of the kernel is an exponential.**  For a path `γ` from `o` to `p` the square
roots `r T` are the series `exp (∑_(χ ≥ -1) j_χ ħ^χ)` with the leading exponent `∫_o^p v du`, for
which `exp (2 j₀)` consists of the prime forms and the quotient of the theta functions, and the
other terms are half the logarithm of the series of the kernel. -/
theorem isNonperturbativeRoot_iff_exp (hη : IsPeriodData A B η τ)
    (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ)
    (hζ : ζ = thetaArgument τ (fun i => ∫ t in (0 : ℝ)..1, vA i t * formAlong S.du (A i) t)
      (fun i => ∫ t in (0 : ℝ)..1, vB i t * formAlong S.du (B i) t) ħ)
    (ha : a = fun i => integralAlong (η i) γ + integralAlong (η i) (σ ∘ γ)) :
    IsNonperturbativeRoot S hσ vA vB μ ν γ v ħ r T ↔
      (∀ i, IsLogBranch ℓ (A i) (vA i) ∧ IsLogBranch ℓ (B i) (vB i)) ∧ IsLogBranch ℓ γ v ∧
        ∃ (j₀ : ℂ) (j : PowerSeries ℂ), PowerSeries.constantCoeff j = 0 ∧
          r = Complex.exp ((∫ t in (0 : ℝ)..1, v t * formAlong S.du γ t) / ħ + j₀) ∧
          T = (PowerSeries.exp ℂ).subst j ∧
          Complex.exp (2 * j₀) = primeFactor S ![γ, σ ∘ γ] *
            (RiemannSurface.thetaWithCharacteristic τ μ ν (ζ + a) /
              RiemannSurface.thetaWithCharacteristic τ μ ν ζ) ∧
          (PowerSeries.exp ℂ).subst j ^ 2 = thetaMean τ μ ν (ζ + a)
            (fun p => chainSeries S (Sum.elim (fun _ => 1) p) (Sum.elim ![γ, σ ∘ γ] B)) *
              (thetaMean τ μ ν ζ fun p => chainSeries S p B)⁻¹ := by
  set I := ∫ t in (0 : ℝ)..1, v t * formAlong S.du γ t with hI
  have key (h : ∀ i, IsLogBranch ℓ (A i) (vA i) ∧ IsLogBranch ℓ (B i) (vB i))
      (hv : ∀ k, IsLogBranch ℓ (![γ, σ ∘ γ] k) (![v, -v] k)) :=
    nonperturbativeKernel_eq S μ ν ħ h hv hη
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    integral_mul_formAlong_involution hσ hγ, ← hI, ← hζ, ← ha, ← two_mul] at key
  constructor
  · rintro ⟨h, hv, hr, hr2, hT, hT0⟩
    rw [key] at hr2 hT
    refine ⟨h, hv, Complex.log r - I / ħ, PowerSeries.logOf T, PowerSeries.constantCoeff_logOf hT0,
      ?_, (PowerSeries.exp_subst_logOf hT0).symm, ?_, ?_⟩
    · rw [add_sub_cancel, Complex.exp_log hr]
    · have h1 : Complex.exp (2 * (Complex.log r - I / ħ)) * Complex.exp (2 * I / ħ) = r ^ 2 := by
        rw [← Complex.exp_add, ← Complex.exp_log hr, ← Complex.exp_nat_mul, Complex.exp_log hr]
        congr 1
        push_cast
        ring
      refine mul_right_cancel₀ (Complex.exp_ne_zero (2 * I / ħ)) (h1.trans (hr2.trans ?_))
      ring
    · rw [PowerSeries.exp_subst_logOf hT0]
      exact hT
  · rintro ⟨h, hv, j₀, j, hj, rfl, rfl, h1, h2⟩
    refine ⟨h, hv, Complex.exp_ne_zero _, ?_, ?_, PowerSeries.constantCoeff_exp_subst hj⟩
    · rw [key, mul_assoc, ← h1, ← Complex.exp_add, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    · rw [key]
      exact h2

end TopologicalRecursion
