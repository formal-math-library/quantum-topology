/-
The connection for which a spinor without zeros is harmonic.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.FieldStrength

/-!
# Harmonic spinors

A spinor without zeros on the product of the line with a three-manifold determines a connection, for
which it solves the Dirac equation. For a section of the line bundle of a unit field `v` and a
perturbation along `v` of any length this is the connection of the vacuum.

## Main definition

* `SeibergWitten.VortexSurface.harmonicForm`: the connection.

## Main results

* `SeibergWitten.VortexSurface.pathDirac_harmonicForm`: the Dirac equation.
* `SeibergWitten.VortexSurface.vacuumForm_add_strengthForm`: the vacuum of a section.
-/

open Manifold MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The one-form of the connection for which the spinor `ψ` solves the Dirac equation. -/
def harmonicForm (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (ψ : ℝ → Y → ℍ[ℝ]) (t : ℝ) (y : Y) : ℍ[ℝ] :=
  -(2 * (‖ψ t y‖ ^ 2)⁻¹) •
    star (pathDirac he u 0 ψ t y * imQ (direction he u y) * star (ψ t y))

variable {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ}
  {σ ψ : ℝ → Y → ℍ[ℝ]} {t : ℝ} {y : Y}

/-- **The Dirac equation** for a spinor without zeros. -/
theorem pathDirac_harmonicForm (hn1 : direction he u y ⬝ᵥ direction he u y = 1) (h0 : ψ t y ≠ 0) :
    pathDirac he u (harmonicForm he u ψ) ψ t y = 0 := by
  have h1 : star (ψ t y) * ψ t y = ((‖ψ t y‖ ^ 2 : ℝ) : ℍ[ℝ]) := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, sq]
  have h2 : ‖ψ t y‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 h0)
  rw [pathDirac_eq_sub 0, Pi.zero_apply, Pi.zero_apply, sub_zero, harmonicForm,
    Quaternion.star_smul, star_star, smul_mul_assoc, smul_mul_assoc, mul_assoc _ (star _), h1,
    Quaternion.mul_coe_eq_smul, smul_mul_assoc, mul_assoc, imQ_mul_self_of_dotProduct_self hn1,
    smul_smul, smul_smul, mul_neg_one, smul_neg, sub_neg_eq_add]
  have h3 : 1 / 2 * -(2 * (‖ψ t y‖ ^ 2)⁻¹) * ‖ψ t y‖ ^ 2 = -1 := by field_simp
  rw [h3, neg_one_smul, add_neg_cancel]

/-- **The vacuum of a section** for a perturbation of variable length. -/
theorem vacuumForm_add_strengthForm
    (hμ : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) (fun p : ℝ × Y => μ p.1 p.2) (t, y))
    (hμ0 : 0 < μ t y)
    (hσ : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × Y => σ p.1 p.2) (t, y))
    (hσv : imQ (v t y) * σ t y = σ t y * imQ (direction he u y)) (h0 : σ t y ≠ 0) :
    vacuumForm he u v σ t y + strengthForm e v μ t y =
      harmonicForm he u (fun s z => (√(μ s z) / ‖σ s z‖) • σ s z) t y := by
  have hN : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) (fun p : ℝ × Y => ‖σ p.1 p.2‖ ^ 2)
      (t, y) := (hasStrictFDerivAt_norm_sq _).hasFDerivAt.differentiableAt.mdifferentiableAt.comp
    (t, y) hσ
  have h1 := norm_pos_iff.2 h0
  have h2 := Real.sqrt_pos.2 hμ0
  -- the gradient of the factor
  have hs := Real.hasDerivAt_sqrt hμ0.ne'
  have hr : HasDerivAt (fun x : ℝ => (√x)⁻¹) (-(2 * ‖σ t y‖ ^ 3)⁻¹) (‖σ t y‖ ^ 2) := by
    refine ((Real.hasDerivAt_sqrt (pow_pos h1 2).ne').fun_inv
      (Real.sqrt_pos.2 (pow_pos h1 2)).ne').congr_deriv ?_
    rw [Real.sqrt_sq h1.le]
    field_simp
  have hμ1 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) (fun p : ℝ × Y => √(μ p.1 p.2))
      (t, y) := hs.differentiableAt.mdifferentiableAt.comp (t, y) hμ
  have hN1 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ)
      (fun p : ℝ × Y => (√(‖σ p.1 p.2‖ ^ 2))⁻¹) (t, y) :=
    .comp (g := fun x : ℝ => (√x)⁻¹) (t, y) hr.differentiableAt.mdifferentiableAt hN
  have hc (s : ℝ) (z : Y) : √(μ s z) / ‖σ s z‖ = √(μ s z) * (√(‖σ s z‖ ^ 2))⁻¹ := by
    rw [Real.sqrt_sq (norm_nonneg _), div_eq_mul_inv]
  have hc1 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ)
      (fun p : ℝ × Y => √(μ p.1 p.2) / ‖σ p.1 p.2‖) (t, y) := by
    simp only [hc]
    exact hμ1.mul hN1
  have h3 : pathGradient e (fun s z => √(μ s z) / ‖σ s z‖) t y = (√(μ t y) / ‖σ t y‖ / 2) •
      (pathGradient e (fun s z => Real.log (μ s z)) t y -
        (‖σ t y‖ ^ 2)⁻¹ • pathGradient e (fun s z => ‖σ s z‖ ^ 2) t y) := by
    have h4 (w : ℍ[ℝ]) : pathDeriv e (fun s z => √(μ s z) / ‖σ s z‖) t y w =
        √(μ t y) / ‖σ t y‖ / 2 * (pathDeriv e (fun s z => Real.log (μ s z)) t y w -
          (‖σ t y‖ ^ 2)⁻¹ * pathDeriv e (fun s z => ‖σ s z‖ ^ 2) t y w) := by
      have k1 := pathDeriv_comp (e := e) hμ hs.differentiableAt w
      have k2 := pathDeriv_comp (e := e) hμ (Real.hasDerivAt_log hμ0.ne').differentiableAt w
      have k3 := pathDeriv_comp (e := e) (f := fun s z => ‖σ s z‖ ^ 2) hN hr.differentiableAt w
      have k4 := pathDeriv_bilin (e := e) (.mul ℝ ℝ) (f := fun s z => √(μ s z))
        (g := fun s z => (√(‖σ s z‖ ^ 2))⁻¹) hμ1 hN1 w
      simp only [ContinuousLinearMap.mul_apply', ← hc] at k4
      rw [k4, k1, k2, k3, hs.hasFDerivAt.fderiv, hr.hasFDerivAt.fderiv,
        (Real.hasDerivAt_log hμ0.ne').hasFDerivAt.fderiv, Real.sqrt_sq h1.le]
      simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
      field_simp
      rw [Real.sq_sqrt hμ0.le]
      ring
    simp only [pathGradient, h4, Finset.smul_sum, ← Finset.sum_sub_distrib, smul_sub, smul_smul,
      mul_sub, sub_smul]
  have h4 : ‖(√(μ t y) / ‖σ t y‖) • σ t y‖ ^ 2 = μ t y := by
    rw [norm_smul, norm_div, norm_norm, div_mul_cancel₀ _ h1.ne', Real.norm_of_nonneg h2.le,
      Real.sq_sqrt hμ0.le]
  have h5 : σ t y * imQ (direction he u y) * star (σ t y) = ‖σ t y‖ ^ 2 • imQ (v t y) := by
    rw [← hσv, mul_assoc, Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, ← sq,
      Quaternion.mul_coe_eq_smul]
  rw [harmonicForm, h4, pathDirac_smul hc1 hσ, h3, vacuumForm, strengthForm]
  generalize pathGradient e (fun s z => Real.log (μ s z)) t y = G
  generalize pathGradient e (fun s z => ‖σ s z‖ ^ 2) t y = H
  generalize pathDirac he u 0 σ t y = D
  have h6 (X : ℍ[ℝ]) : X * σ t y * imQ (direction he u y) * star (σ t y) =
      ‖σ t y‖ ^ 2 • (X * imQ (v t y)) := by
    rw [mul_assoc X, mul_assoc X, h5, mul_smul_comm]
  have h7 : (√(μ t y) / ‖σ t y‖) * (√(μ t y) / ‖σ t y‖) = μ t y * (‖σ t y‖ ^ 2)⁻¹ := by
    rw [div_mul_div_comm, Real.mul_self_sqrt hμ0.le, ← sq, div_eq_mul_inv]
  have h8 : -(2 * (μ t y)⁻¹) * (√(μ t y) / ‖σ t y‖ * (√(μ t y) / ‖σ t y‖)) =
      -(2 * (‖σ t y‖ ^ 2)⁻¹) := by
    rw [h7]
    field_simp
  have h9 : -(2 * (μ t y)⁻¹) * (√(μ t y) / ‖σ t y‖ * (√(μ t y) / ‖σ t y‖ / 2 * ‖σ t y‖ ^ 2)) =
      -1 := by
    rw [← mul_assoc (√(μ t y) / ‖σ t y‖), mul_div_assoc', h7]
    field_simp
  rw [two_mul (D * _ * _), ← two_smul ℝ (D * _ * _)]
  simp only [add_mul, smul_mul_assoc, Quaternion.star_smul, mul_smul_comm, h6, star_add, star_sub,
    star_mul, star_star, star_imQ, smul_add, smul_smul, h8, h9]
  simp only [mul_sub, mul_smul_comm, neg_mul, mul_neg]
  module

end SeibergWitten.VortexSurface
