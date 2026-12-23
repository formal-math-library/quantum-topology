/-
The vacuum of a section in another gauge.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.VacuumCurvature

/-!
# The vacuum in another gauge

A section of the line bundle `v σ = σ n` has the same vacuum as its positive multiples. A phase of
the section changes the vacuum by a gauge transformation.

## Main result

* `SeibergWitten.VortexSurface.vacuumForm_gauge`.
-/

open Complex Manifold MonopoleFloer SeibergWitten.LargeField
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {t : ℝ} {y : Y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {σ : ℝ → Y → ℍ[ℝ]}
  {θ h : ℝ → Y → ℝ}

/-- **The vacuum in another gauge.** -/
theorem vacuumForm_gauge (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
    (hσv : ∀ t y, imQ (v t y) * σ t y = σ t y * imQ (direction he u y))
    (hθ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => θ p.1 p.2)
    (hh : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => h p.1 p.2)
    (hh0 : ∀ t y, 0 < h t y) (h0 : σ t y ≠ 0) :
    vacuumForm he u v σ t y = vacuumForm he u v (fun t y =>
      spinorSMul (direction he u y) (exp (-(θ t y * I))) ((h t y)⁻¹ • σ t y)) t y -
        2 * pathGradient e θ t y := by
  have hr : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => (h p.1 p.2)⁻¹ := fun p =>
    ContDiffAt.comp_contMDiffAt (f := fun p : ℝ × Y => h p.1 p.2)
      (contDiffAt_inv ℝ (hh0 p.1 p.2).ne') (hh p)
  have hc : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => Real.cos (θ p.1 p.2) :=
    Real.contDiff_cos.comp_contMDiff hθ
  have hs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => Real.sin (θ p.1 p.2) :=
    Real.contDiff_sin.comp_contMDiff hθ
  have hd {F : ℝ × Y → ℝ} (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ F) :=
    hF.mdifferentiableAt (x := (t, y)) (by simp)
  have h1 : ((h t y)⁻¹ * Real.cos (θ t y)) ^ 2 + ((h t y)⁻¹ * Real.sin (θ t y)) ^ 2 =
      ((h t y)⁻¹) ^ 2 := by
    linear_combination ((h t y)⁻¹) ^ 2 * Real.cos_sq_add_sin_sq (θ t y)
  have h2 : pathGradient e (fun s z => Real.cos (θ s z)) t y =
      -Real.sin (θ t y) • pathGradient e θ t y := pathGradient_eq_smul fun w => by
    rw [pathDeriv_comp (hd hθ) Real.differentiableAt_cos, fderiv_eq_smul_deriv, Real.deriv_cos,
      smul_eq_mul, mul_comm]
  have h3 : pathGradient e (fun s z => Real.sin (θ s z)) t y =
      Real.cos (θ t y) • pathGradient e θ t y := pathGradient_eq_smul fun w => by
    rw [pathDeriv_comp (hd hθ) Real.differentiableAt_sin, fderiv_eq_smul_deriv, Real.deriv_sin,
      smul_eq_mul, mul_comm]
  have h4 := vacuumForm_smul_add_smul (v := v) hn hn1 hσ hσv
    (a := fun s z => (h s z)⁻¹ * Real.cos (θ s z)) (b := fun s z => (h s z)⁻¹ * Real.sin (θ s z))
    (hr.mul hc) (hr.mul hs) (t := t) (y := y) h0
    (by rw [h1]; exact pow_ne_zero 2 (inv_ne_zero (hh0 t y).ne'))
  rw [h1, pathGradient_mul (g := fun s z => Real.cos (θ s z)) (hd hr) (hd hc),
    pathGradient_mul (g := fun s z => Real.sin (θ s z)) (hd hr) (hd hs), h2, h3] at h4
  have h5 (s : ℝ) (z : Y) : spinorSMul (direction he u z) (exp (-(θ s z * I))) ((h s z)⁻¹ • σ s z) =
      ((h s z)⁻¹ * Real.cos (θ s z)) • σ s z +
        ((h s z)⁻¹ * Real.sin (θ s z)) • (σ s z * imQ (direction he u z)) := by
    have h6 : exp (-(θ s z * I)) = exp ((-θ s z : ℝ) * I) := by
      push_cast
      ring_nf
    rw [spinorSMul, h6, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg,
      mul_sub, Quaternion.mul_coe_eq_smul, smul_mul_assoc, mul_smul_comm, smul_smul]
    module
  simp only [h5]
  have h6 (r c d : ℝ) (G H : ℍ[ℝ]) : (r * c) • (r • (c • G) + d • H) -
      (r * d) • (r • (-d • G) + c • H) = (r ^ 2 * (c ^ 2 + d ^ 2)) • G := by
    module
  have h7 : (h t y)⁻¹ ≠ 0 := inv_ne_zero (hh0 t y).ne'
  rw [h4, h6, Real.cos_sq_add_sin_sq, mul_one, smul_smul, mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero 2 h7), mul_one, two_smul, two_mul, add_sub_cancel_right]

end SeibergWitten.VortexSurface
