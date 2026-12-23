/-
The errors of the explicit field along a holomorphic curve in the Seiberg-Witten equations.
-/
import Canon.Lemmas.SeibergWitten.PlaneVortex.RadialGauge
import Canon.Lemmas.SeibergWitten.VortexSurface.RadialVortex
import Canon.Lemmas.SeibergWitten.VortexSurface.Vacuum

/-!
# The equations for the vortex along a curve

The vortex along the zeros of a section `σ` is smooth, and its errors in the Seiberg-Witten
equations are given by formulas. Off the zeros its connection is between the given one and that of
the vacuum. The weight of the latter is the integral of the curvature of the radial vortex over a
disc, divided by `2π`.

## Main results

* `SeibergWitten.VortexSurface.contMDiff_vortexForm_vortexSpinor`: the vortex is smooth.
* `SeibergWitten.VortexSurface.pathDirac_vortex`: the Dirac equation.
* `SeibergWitten.VortexSurface.pathCurvature_vortex`: the curvature equation.
-/

open Manifold FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The integral of the curvature of a radial vortex over a disc, divided by `2π`. -/
theorem hasDerivAt_sq_mul_slope {κ : ℝ} {g : ℂ → ℝ} (hg : IsProfile κ g) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun r => -(r ^ 2 * slope g r)) (κ * r * (1 - (r * Real.exp (g r)) ^ 2)) r := by
  have h2 := PlaneVortex.hasDerivAt_radialGauge (R := r + 1) (z := 1) (s := r)
    (hg.isVortex.contDiff_connection.differentiable (by simp)).differentiableOn
    (fun z _ => by rw [hg.realConnection_eq]; simp; ring) (by simp [abs_of_pos hr])
  refine (h2.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [lt_mem_nhds hr] with t ht
    rw [hg.realConnection_eq]
    simp [abs_of_pos ht]
    ring
  · rw [mul_one, hg.isVortex.curvature_eq, profileSection]
    simp [abs_of_pos hr]
    ring

/-- The vector of a sum of spinors of the two complex lines. -/
theorem mul_imQ_mul_star_add {v n : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) {σ β : ℍ[ℝ]}
    (hσ : imQ v * σ = σ * imQ n) (hβ : imQ v * β = -(β * imQ n)) (c d : ℝ) :
    (c • σ + d • β) * imQ n * star (c • σ + d • β) =
      (c ^ 2 * ‖σ‖ ^ 2 - d ^ 2 * ‖β‖ ^ 2) • imQ v + (2 * c * d) • (β * imQ n * star σ) := by
  have h1 (q : ℍ[ℝ]) : q * star q = ((‖q‖ ^ 2 : ℝ) : ℍ[ℝ]) := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, sq]
  have h2 : σ * imQ n * star σ = ‖σ‖ ^ 2 • imQ v := by
    rw [← hσ, mul_assoc, h1, Quaternion.mul_coe_eq_smul]
  have h3 : β * imQ n * star β = -(‖β‖ ^ 2 • imQ v) := by
    rw [← neg_eq_iff_eq_neg.2 hβ, neg_mul, mul_assoc, h1, Quaternion.mul_coe_eq_smul]
  have h4 : σ * imQ n * star β = β * imQ n * star σ := by
    have h5 := Quaternion.star_eq_neg.2 (re_mul_star_eq_zero hv hσ (β := β * imQ n)
      (by rw [← mul_assoc, hβ, neg_mul]))
    rw [star_mul, star_mul, star_star, star_imQ, neg_mul, mul_neg, ← mul_assoc] at h5
    exact neg_inj.1 h5
  rw [star_add, Quaternion.star_smul, Quaternion.star_smul]
  simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, h2, h3, h4]
  module

/-- The vector of the spinor of the vortex. -/
theorem vortexSpinor_mul_imQ_mul_star {Y : Type*} {σ B : ℝ → Y → ℍ[ℝ]} {κ ρ : ℝ} {g : ℂ → ℝ}
    (hκ : 0 < κ) {w n : Fin 3 → ℝ} (hw : w ⬝ᵥ w = 1) {t : ℝ} {y : Y}
    (hσ : imQ w * σ t y = σ t y * imQ n) (hB : imQ w * B t y = -(B t y * imQ n)) :
    vortexSpinor κ g ρ σ B t y * imQ n * star (vortexSpinor κ g ρ σ B t y) =
      (2 * κ * ρ ^ 2 * (ρ * ‖σ t y‖ * Real.exp (g (ρ * ‖σ t y‖ : ℝ))) ^ 2 -
        κ / 2 * (1 - (ρ * ‖σ t y‖ * Real.exp (g (ρ * ‖σ t y‖ : ℝ))) ^ 2) ^ 2 *
          Real.exp (-g (ρ * ‖σ t y‖ : ℝ)) ^ 2 * ‖B t y‖ ^ 2) • imQ w +
      (2 * κ * ρ ^ 2 * (1 - (ρ * ‖σ t y‖ * Real.exp (g (ρ * ‖σ t y‖ : ℝ))) ^ 2)) •
        (B t y * imQ n * star (σ t y)) := by
  rw [vortexSpinor, mul_imQ_mul_star_add hw hσ hB]
  generalize g (ρ * ‖σ t y‖ : ℝ) = x
  have e1 : √(2 * κ) ^ 2 = 2 * κ := Real.sq_sqrt (by positivity)
  have e2 : √(κ / 2) ^ 2 = κ / 2 := Real.sq_sqrt (by positivity)
  have e3 : √(2 * κ) * √(κ / 2) = κ := by
    rw [← Real.sqrt_mul (by positivity), show 2 * κ * (κ / 2) = κ ^ 2 by ring,
      Real.sqrt_sq hκ.le]
  have e4 : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  congr 2
  · linear_combination (ρ ^ 4 * Real.exp x ^ 2 * ‖σ t y‖ ^ 2) * e1 -
      ((1 - (ρ * ‖σ t y‖ * Real.exp x) ^ 2) ^ 2 * Real.exp (-x) ^ 2 * ‖B t y‖ ^ 2) * e2
  · linear_combination (2 * ρ ^ 2 * (1 - (ρ * ‖σ t y‖ * Real.exp x) ^ 2) *
      (Real.exp x * Real.exp (-x))) * e3 +
        2 * κ * ρ ^ 2 * (1 - (ρ * ‖σ t y‖ * Real.exp x) ^ 2) * e4

/-- The product of the form of the vortex with a sum of spinors of the two complex lines. -/
private theorem form_mul_spinor {v n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) {σ β : ℍ[ℝ]}
    (hσ : imQ v * σ = σ * imQ n) (hβ : imQ v * β = -(β * imQ n)) (A D : ℍ[ℝ]) (L c d : ℝ) :
    ((2 * L) • (D * imQ n * star σ) - L • (A * imQ v)) * (c • σ + d • β) * imQ n =
      (L * c) • (A * σ) - (2 * L * c * ‖σ‖ ^ 2) • D +
        ((2 * L * d) • (D * imQ n * star σ * β * imQ n) - (L * d) • (A * β)) := by
  have h1 := imQ_mul_self_of_dotProduct_self hn
  have h2 : star σ * σ = ((‖σ‖ ^ 2 : ℝ) : ℍ[ℝ]) := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, sq]
  have h3 : A * imQ v * σ * imQ n = -(A * σ) := by
    rw [mul_assoc A, hσ, mul_assoc, mul_assoc, h1, mul_neg_one, mul_neg]
  have h4 : D * imQ n * star σ * σ * imQ n = -(‖σ‖ ^ 2 • D) := by
    rw [mul_assoc _ (star σ), h2, Quaternion.mul_coe_eq_smul, smul_mul_assoc, mul_assoc, h1,
      mul_neg_one, smul_neg]
  have h5 : A * imQ v * β * imQ n = A * β := by
    rw [mul_assoc A, hβ, mul_neg, neg_mul, mul_assoc, mul_assoc, h1, mul_neg_one, mul_neg, neg_neg]
  simp only [mul_add, add_mul, sub_mul, smul_mul_assoc, mul_smul_comm, h3, h4, h5]
  module

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {κ ρ : ℝ} {g : ℂ → ℝ}
  {σ P B : ℝ → Y → ℍ[ℝ]}

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The gradient of the length of a section, off its zeros. -/
theorem pathGradient_norm {t : ℝ} {y : Y}
    (hN : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) (fun p : ℝ × Y => ‖σ p.1 p.2‖ ^ 2) (t, y))
    (h0 : σ t y ≠ 0) : pathGradient e (fun s z => ‖σ s z‖) t y =
      (2 * ‖σ t y‖)⁻¹ • pathGradient e (fun s z => ‖σ s z‖ ^ 2) t y := by
  refine pathGradient_eq_smul fun w => ?_
  have h1 := Real.hasDerivAt_sqrt (pow_pos (norm_pos_iff.2 h0) 2).ne'
  have h2 := pathDeriv_comp (e := e) (f := fun s z => ‖σ s z‖ ^ 2) hN h1.differentiableAt w
  simpa only [Real.sqrt_sq (norm_nonneg _), fderiv_eq_smul_deriv, h1.deriv, smul_eq_mul, one_div,
    mul_comm (pathDeriv _ _ _ _ _)] using h2

section Radial

variable (hg : IsProfile κ g) (hρ : 0 < ρ)
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)
  (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
  (hσv : ∀ t y, imQ (v t y) * σ t y = σ t y * imQ (direction he u y))

include hg hρ hn hn1 hv hv1 hσ hσv

omit hρ in
/-- The profile at the distance from the zeros of `σ` is smooth. -/
theorem contMDiff_profile :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => g (ρ * ‖σ p.1 p.2‖ : ℝ) := by
  intro p₀
  obtain ⟨τ, ζ, -, hζ, h⟩ := exists_coordinate hn hn1 hv hv1 hσ hσv p₀
  have h1 : ContDiff ℝ ∞ fun z : ℂ => g (ρ • z) := hg.contDiff.comp (by fun_prop)
  refine (h1.contDiffAt.comp_contMDiffAt hζ).congr_of_eventuallyEq ?_
  filter_upwards [h] with p hp
  refine hg.eq_of_norm_eq _ _ ?_
  simp [hp.2]

/-- The derivatives of the profile at the distance from the zeros of `σ`. -/
theorem pathDeriv_profile (t : ℝ) (y : Y) (w : ℍ[ℝ]) :
    pathDeriv e (fun s z => g (ρ * ‖σ s z‖ : ℝ)) t y w =
      ρ ^ 2 * slope g (ρ * ‖σ t y‖) / 2 * pathDeriv e (fun s z => ‖σ s z‖ ^ 2) t y w := by
  obtain ⟨τ, ζ, -, hζ, h⟩ := exists_coordinate hn hn1 hv hv1 hσ hσv (t, y)
  have h1 : ContDiff ℝ ∞ fun z : ℂ => g (ρ • z) := hg.contDiff.comp (by fun_prop)
  rw [pathDeriv_congr (f := fun s z => g (ρ * ‖σ s z‖ : ℝ)) (g := fun s z => g (ρ • ζ s z)),
    pathDeriv_congr (f := fun s z => ‖σ s z‖ ^ 2) (g := fun s z => ‖ζ s z‖ ^ 2),
    pathDeriv_comp (g := fun z : ℂ => g (ρ • z)) (hζ.mdifferentiableAt (by simp))
      (h1.differentiable (by simp) _),
    pathDeriv_comp (g := fun z : ℂ => ‖z‖ ^ 2) (hζ.mdifferentiableAt (by simp))
      (hasStrictFDerivAt_norm_sq _).hasFDerivAt.differentiableAt]
  · rw [fderiv_comp_smul, (hasStrictFDerivAt_norm_sq _).hasFDerivAt.fderiv, smul_apply,
      hg.fderiv_eq, norm_smul,
      Real.norm_of_nonneg hρ.le, h.self_of_nhds.2, real_inner_smul_left]
    simp
    ring
  · filter_upwards [h] with p hp
    rw [hp.2]
  · filter_upwards [h] with p hp
    refine hg.eq_of_norm_eq _ _ ?_
    simp [hp.2]

/-- The derivative of the profile at the distance from the zeros of `σ` is smooth. -/
theorem contMDiff_slope_smul :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun p : ℝ × Y => slope g (ρ * ‖σ p.1 p.2‖) • σ p.1 p.2 := by
  intro p₀
  obtain ⟨τ, ζ, hτ, hζ, h⟩ := exists_coordinate hn hn1 hv hv1 hσ hσv p₀
  have hτn : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      (fun p : ℝ × Y => τ p * imQ (direction he u p.2)) p₀ :=
    (ContinuousLinearMap.mul ℝ ℍ[ℝ]).isBoundedBilinearMap.contDiff.contDiffAt.comp_contMDiffAt
      (hτ.prodMk_space ((imQCLM.contMDiff.comp hn).comp contMDiff_snd p₀))
  have h1 (w : ℂ) : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × Y => ρ⁻¹ * fderiv ℝ g (ρ • ζ p.1 p.2) w) p₀ := by
    have h2 : ContDiff ℝ ∞ fun z : ℂ => ρ⁻¹ * fderiv ℝ g (ρ • z) w :=
      contDiff_const.mul (((hg.contDiff.fderiv_right (m := ∞) (by simp)).comp
        (contDiff_const_smul ρ)).clm_apply contDiff_const)
    exact h2.contDiffAt.comp_contMDiffAt hζ
  refine (((h1 1).smul hτ).add ((h1 Complex.I).smul hτn)).congr_of_eventuallyEq ?_
  filter_upwards [h] with p hp
  have h2 (w : ℂ) : ρ⁻¹ * fderiv ℝ g (ρ • ζ p.1 p.2) w =
      slope g (ρ * ‖σ p.1 p.2‖) * ⟪ζ p.1 p.2, w⟫ := by
    rw [hg.fderiv_eq, norm_smul,
      Real.norm_of_nonneg hρ.le, hp.2, real_inner_smul_left]
    field_simp
  simp only [Pi.add_apply, Pi.smul_apply', h2]
  nth_rw 2 [hp.1]
  simp [Complex.inner, smul_smul]

/-- The connection of the vortex is between the given one and that of the vacuum. -/
theorem vortexForm_eq (P : ℝ → Y → ℍ[ℝ]) : vortexForm he u v g ρ P σ = fun t y => P t y +
    -((ρ * ‖σ t y‖) ^ 2 * slope g (ρ * ‖σ t y‖)) • (vacuumForm he u v σ t y - P t y) := by
  funext t y
  have h1 : pathGradient e (fun s z => g (ρ * ‖σ s z‖ : ℝ)) t y =
      (ρ ^ 2 * slope g (ρ * ‖σ t y‖) / 2) • pathGradient e (fun s z => ‖σ s z‖ ^ 2) t y :=
    pathGradient_eq_smul (pathDeriv_profile hg hρ hn hn1 hv hv1 hσ hσv t y)
  rcases eq_or_ne (σ t y) 0 with h0 | h0
  · have h2 : pathGradient e (fun s z => ‖σ s z‖ ^ 2) t y = 0 := by
      have h3 (w : ℍ[ℝ]) := pathDeriv_comp (e := e) (g := fun q : ℍ[ℝ] => ‖q‖ ^ 2)
        (hσ.mdifferentiableAt (x := (t, y)) (by simp))
        (hasStrictFDerivAt_norm_sq _).hasFDerivAt.differentiableAt w
      simp only [(hasStrictFDerivAt_norm_sq _).hasFDerivAt.fderiv, h0] at h3
      simp [pathGradient, h3]
    rw [vortexForm, h1, h2, h0]
    simp
  · have h2 : (ρ * ‖σ t y‖) ^ 2 * slope g (ρ * ‖σ t y‖) * (‖σ t y‖ ^ 2)⁻¹ =
        ρ ^ 2 * slope g (ρ * ‖σ t y‖) := by
      have := norm_ne_zero_iff.2 h0
      field_simp
    rw [vacuumForm_sub P h0 (hn1 y), vortexForm, h1, smul_smul, neg_mul, h2, mul_smul_comm,
      mul_smul_comm, two_mul (_ * _), two_mul (_ * _)]
    simp only [star_sub, star_add, star_mul, star_imQ, star_star, mul_neg, neg_mul, mul_assoc]
    module

end Radial

section Vortex

variable (hg : IsProfile κ g) (hκ : 0 < κ) (hρ : 0 < ρ)
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)
  (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
  (hP : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => P p.1 p.2)
  (hB : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => B p.1 p.2)
  (hσv : ∀ t y, imQ (v t y) * σ t y = σ t y * imQ (direction he u y))
  (hBv : ∀ t y, imQ (v t y) * B t y = -(B t y * imQ (direction he u y)))

include hg hκ hρ hn hn1 hv hv1 hσ hP hB hσv hBv

omit hκ hBv in
/-- The vortex along the zeros of `σ` is smooth. -/
theorem contMDiff_vortexForm_vortexSpinor :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
        (fun p : ℝ × Y => vortexForm he u v g ρ P σ p.1 p.2) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
        (fun p : ℝ × Y => vortexSpinor κ g ρ σ B p.1 p.2) := by
  have hG := contMDiff_profile (ρ := ρ) hg hn hn1 hv hv1 hσ hσv
  constructor
  · have h1 : IsSmoothFunctionFamily fun t y => imQ (v t y) *
        pathGradient e (fun s z => g (ρ * ‖σ s z‖ : ℝ)) t y :=
      isSmoothFunctionFamily_bilin (.mul ℝ ℍ[ℝ])
        (IsSmoothFunctionFamily.clm_comp (u := v) hv imQCLM)
        (contMDiff_pathGradient he hG)
    have h2 : IsSmoothFunctionFamily fun t y => slope g (ρ * ‖σ t y‖) • σ t y *
        imQ (direction he u y) * star (pathDirac he u P σ t y) :=
      isSmoothFunctionFamily_bilin (.mul ℝ ℍ[ℝ]) (isSmoothFunctionFamily_bilin (.mul ℝ ℍ[ℝ])
        (contMDiff_slope_smul hg hρ hn hn1 hv hv1 hσ hσv)
        (LargeField.isSmoothFunctionFamily_const (imQCLM.contMDiff.comp hn)))
        (IsSmoothFunctionFamily.clm_comp (contMDiff_pathDirac hn hP hσ) starQuaternionCLM)
    have h3 : IsSmoothFunctionFamily P := hP
    refine ((h3.add (h1.const_smul 2)).sub (h2.const_smul (2 * ρ ^ 2))).congr fun p => ?_
    simp only [vortexForm, smul_mul_assoc, smul_smul]
    congr 2
    simp [two_smul, two_mul]
  · have h1 : IsSmoothFunctionFamily σ := hσ
    have h2 : IsSmoothFunctionFamily B := hB
    have h3 : IsSmoothFunctionFamily fun t y => g (ρ * ‖σ t y‖ : ℝ) := hG
    have h4 {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
        IsSmoothFunctionFamily fun t y => f (g (ρ * ‖σ t y‖ : ℝ)) := hf.comp_contMDiff hG
    have h5 := isSmoothFunctionFamily_norm_sq h1
    refine (((h4 (f := fun x => ρ ^ 2 * √(2 * κ) * Real.exp x) (by fun_prop)).smul h1).add
      ((((h4 (f := fun x => √(κ / 2) * Real.exp (-x)) (by fun_prop))).sub
        ((h4 (f := fun x => √(κ / 2) * ρ ^ 2 * Real.exp x ^ 2 * Real.exp (-x))
          (by fun_prop)).smul h5)).smul h2)).congr fun p => ?_
    simp only [vortexSpinor, smul_eq_mul]
    congr 2
    ring

omit hP in
/-- **The Dirac equation** for the vortex along the zeros of `σ`. -/
theorem pathDirac_vortex (t : ℝ) (y : Y) :
    pathDirac he u (vortexForm he u v g ρ P σ) (vortexSpinor κ g ρ σ B) t y =
      (ρ ^ 2 * √(2 * κ) * Real.exp (g (ρ * ‖σ t y‖ : ℝ)) *
          (1 + (ρ * ‖σ t y‖) ^ 2 * slope g (ρ * ‖σ t y‖))) • (pathDirac he u P σ t y -
        (1 / 2 : ℝ) • (star (pathGradient e (fun s z => ‖σ s z‖ ^ 2) t y) * B t y)) +
      (√(κ / 2) * (1 - (ρ * ‖σ t y‖ * Real.exp (g (ρ * ‖σ t y‖ : ℝ))) ^ 2) *
          Real.exp (-g (ρ * ‖σ t y‖ : ℝ))) • (pathDirac he u P B t y -
        (ρ ^ 2 * slope g (ρ * ‖σ t y‖)) • (pathDirac he u P σ t y * imQ (direction he u y) *
          star (σ t y) * B t y * imQ (direction he u y))) := by
  have hG := contMDiff_profile (ρ := ρ) hg hn hn1 hv hv1 hσ hσv
  have hN : IsSmoothFunctionFamily fun t y => ‖σ t y‖ ^ 2 := isSmoothFunctionFamily_norm_sq hσ
  have hd := pathDeriv_profile hg hρ hn hn1 hv hv1 hσ hσv t y
  set L := ρ ^ 2 * slope g (ρ * ‖σ t y‖) with hL
  have hc (x N : ℝ) : √(κ / 2) * (1 - (ρ * N * Real.exp x) ^ 2) * Real.exp (-x) =
      √(κ / 2) * Real.exp (-x) + -(√(κ / 2) * ρ ^ 2) * Real.exp x * N ^ 2 := by
    rw [Real.exp_neg]
    field_simp
    ring
  have hs : √(2 * κ) = 2 * √(κ / 2) := by
    rw [show 2 * κ = 2 ^ 2 * (κ / 2) by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq zero_le_two]
  have hF {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ)
      (fun p : ℝ × Y => F (g (ρ * ‖σ p.1 p.2‖ : ℝ))) (t, y) :=
    (hF.comp_contMDiff hG).mdifferentiableAt (by simp)
  have hcomp {F : ℝ → ℝ} {F' : ℝ} (hF : HasDerivAt F F' (g (ρ * ‖σ t y‖ : ℝ))) (w : ℍ[ℝ]) :
      pathDeriv e (fun s z => F (g (ρ * ‖σ s z‖ : ℝ))) t y w =
        F' * (L / 2) * pathDeriv e (fun s z => ‖σ s z‖ ^ 2) t y w := by
    rw [pathDeriv_comp (f := fun s z => g (ρ * ‖σ s z‖ : ℝ)) (hG.mdifferentiableAt (by simp))
      hF.differentiableAt, fderiv_eq_smul_deriv, hF.deriv, hd, smul_eq_mul]
    ring
  have h1 : pathGradient e (fun s z => g (ρ * ‖σ s z‖ : ℝ)) t y = (L / 2) •
      pathGradient e (fun s z => ‖σ s z‖ ^ 2) t y := pathGradient_eq_smul hd
  have h2 : vortexSpinor κ g ρ σ B = fun s z =>
      (ρ ^ 2 * √(2 * κ) * Real.exp (g (ρ * ‖σ s z‖ : ℝ))) • σ s z +
        (√(κ / 2) * Real.exp (-g (ρ * ‖σ s z‖ : ℝ)) + -(√(κ / 2) * ρ ^ 2) *
          Real.exp (g (ρ * ‖σ s z‖ : ℝ)) * ‖σ s z‖ ^ 2) • B s z := by
    funext s z
    rw [← hc]
    rfl
  have h3 : pathGradient e (fun s z => ρ ^ 2 * √(2 * κ) * Real.exp (g (ρ * ‖σ s z‖ : ℝ))) t y =
      (ρ ^ 2 * √(2 * κ) * Real.exp (g (ρ * ‖σ t y‖ : ℝ)) * (L / 2)) •
        pathGradient e (fun s z => ‖σ s z‖ ^ 2) t y :=
    pathGradient_eq_smul (hcomp ((Real.hasDerivAt_exp _).const_mul _))
  have h4 : pathGradient e (fun s z => √(κ / 2) * Real.exp (-g (ρ * ‖σ s z‖ : ℝ)) +
      -(√(κ / 2) * ρ ^ 2) * Real.exp (g (ρ * ‖σ s z‖ : ℝ)) * ‖σ s z‖ ^ 2) t y =
      (-√(κ / 2) * Real.exp (-g (ρ * ‖σ t y‖ : ℝ)) * (L / 2) - √(κ / 2) * ρ ^ 2 *
        Real.exp (g (ρ * ‖σ t y‖ : ℝ)) * (1 + ‖σ t y‖ ^ 2 * (L / 2))) •
        pathGradient e (fun s z => ‖σ s z‖ ^ 2) t y := by
    refine pathGradient_eq_smul fun w => ?_
    have h5 := pathDeriv_bilin (e := e) (ContinuousLinearMap.mul ℝ ℝ)
      (f := fun s z => -(√(κ / 2) * ρ ^ 2) * Real.exp (g (ρ * ‖σ s z‖ : ℝ)))
      (g := fun s z => ‖σ s z‖ ^ 2)
      (hF (F := fun x => -(√(κ / 2) * ρ ^ 2) * Real.exp x) (by fun_prop))
      (hN.mdifferentiableAt (x := (t, y)) (by simp)) w
    have h6 := hcomp ((Real.hasDerivAt_exp _).const_mul (-(√(κ / 2) * ρ ^ 2))) w
    have h7 := hcomp (((hasDerivAt_neg _).exp).const_mul (√(κ / 2))) w
    simp only [ContinuousLinearMap.mul_apply'] at h5
    rw [pathDeriv_add (hF (F := fun x => √(κ / 2) * Real.exp (-x)) (by fun_prop))
      ((hF (F := fun x => -(√(κ / 2) * ρ ^ 2) * Real.exp x) (by fun_prop)).mul
        (hN.mdifferentiableAt (x := (t, y)) (by simp))), h5, h6, h7]
    ring
  have hc1 := hF (F := fun x => ρ ^ 2 * √(2 * κ) * Real.exp x) (by fun_prop)
  have hc2 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) (fun p : ℝ × Y =>
      √(κ / 2) * Real.exp (-g (ρ * ‖σ p.1 p.2‖ : ℝ)) + -(√(κ / 2) * ρ ^ 2) *
        Real.exp (g (ρ * ‖σ p.1 p.2‖ : ℝ)) * ‖σ p.1 p.2‖ ^ 2) (t, y) :=
    (hF (F := fun x => √(κ / 2) * Real.exp (-x)) (by fun_prop)).add
      ((hF (F := fun x => -(√(κ / 2) * ρ ^ 2) * Real.exp x) (by fun_prop)).mul
        (hN.mdifferentiableAt (x := (t, y)) (by simp)))
  have hσ1 := hσ.mdifferentiableAt (x := (t, y)) (by simp)
  have hB1 := hB.mdifferentiableAt (x := (t, y)) (by simp)
  rw [pathDirac_eq_sub P, h2, pathDirac_add (hc1.smul hσ1) (hc2.smul hB1), pathDirac_smul hc1 hσ1,
    pathDirac_smul hc2 hB1, h3, h4, hc, hs]
  have h5 : star (vortexForm he u v g ρ P σ t y - P t y) =
      (2 * L) • (pathDirac he u P σ t y * imQ (direction he u y) * star (σ t y)) -
        L • (star (pathGradient e (fun s z => ‖σ s z‖ ^ 2) t y) * imQ (v t y)) := by
    have h6 : vortexForm he u v g ρ P σ t y - P t y =
        L • (imQ (v t y) * pathGradient e (fun s z => ‖σ s z‖ ^ 2) t y) -
          (2 * L) • (σ t y * imQ (direction he u y) * star (pathDirac he u P σ t y)) := by
      rw [vortexForm, h1, mul_smul_comm, hL, ← mul_assoc 2, two_mul (_ • _)]
      module
    rw [h6, star_sub, Quaternion.star_smul, Quaternion.star_smul]
    simp only [star_mul, star_imQ, star_star, mul_neg, neg_mul, smul_neg, mul_assoc]
    module
  rw [h5, form_mul_spinor (hn1 y) (hσv t y) (hBv t y), Quaternion.star_smul, Quaternion.star_smul,
    smul_mul_assoc, smul_mul_assoc]
  module

omit hB in
/-- **The curvature equation** for the vortex along the zeros of `σ`. -/
theorem pathCurvature_vortex (t : ℝ) (y : Y) (h0 : σ t y ≠ 0) :
    pathCurvature he u (vortexForm he u v g ρ P σ) t y - vortexSpinor κ g ρ σ B t y *
        imQ (direction he u y) * star (vortexSpinor κ g ρ σ B t y) + (2 * κ * ρ ^ 2) • imQ (v t y) =
      (1 + (ρ * ‖σ t y‖) ^ 2 * slope g (ρ * ‖σ t y‖)) • pathCurvature he u P t y -
        ((ρ * ‖σ t y‖) ^ 2 * slope g (ρ * ‖σ t y‖)) •
          pathCurvature he u (vacuumForm he u v σ) t y +
        (κ / 2 * (1 - (ρ * ‖σ t y‖ * Real.exp (g (ρ * ‖σ t y‖ : ℝ))) ^ 2) ^ 2 *
          Real.exp (-g (ρ * ‖σ t y‖ : ℝ)) ^ 2 * ‖B t y‖ ^ 2) • imQ (v t y) +
        (2 * κ * ρ ^ 2 * (1 - (ρ * ‖σ t y‖ * Real.exp (g (ρ * ‖σ t y‖ : ℝ))) ^ 2)) •
          ((1 - ‖pathGradient e (fun s z => ‖σ s z‖) t y‖ ^ 2) • (imQ (v t y) -
              B t y * imQ (direction he u y) * star (σ t y)) +
            ‖σ t y‖⁻¹ • (pathGradient e (fun s z => ‖σ s z‖) t y * (pathDirac he u P σ t y -
              (1 / 2 : ℝ) • (star (pathGradient e (fun s z => ‖σ s z‖ ^ 2) t y) * B t y)) *
              imQ (direction he u y) * star (σ t y)).im) := by
  have hs : 0 < ‖σ t y‖ := norm_pos_iff.2 h0
  have hN : IsSmoothFunctionFamily fun t y => ‖σ t y‖ ^ 2 := isSmoothFunctionFamily_norm_sq hσ
  have hN1 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ)
      (fun p : ℝ × Y => ‖σ p.1 p.2‖ ^ 2) (t, y) := hN.mdifferentiableAt (by simp)
  -- the weight of the vacuum
  have h1 : HasDerivAt (fun x : ℝ => -((ρ * √x) ^ 2 * slope g (ρ * √x)))
      (κ * ρ ^ 2 / 2 * (1 - (ρ * ‖σ t y‖ * Real.exp (g (ρ * ‖σ t y‖ : ℝ))) ^ 2)) (‖σ t y‖ ^ 2) := by
    have h2 := (Real.hasDerivAt_sqrt (pow_pos hs 2).ne').const_mul ρ
    have h3 := hasDerivAt_sq_mul_slope hg (r := ρ * √(‖σ t y‖ ^ 2)) (by positivity)
    refine (h3.comp (h := fun x => ρ * √x) (‖σ t y‖ ^ 2) h2).congr_deriv ?_
    rw [Real.sqrt_sq hs.le]
    field_simp
  have h2 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ)
      (fun p : ℝ × Y => -((ρ * ‖σ p.1 p.2‖) ^ 2 * slope g (ρ * ‖σ p.1 p.2‖))) (t, y) := by
    have h3 := h1.differentiableAt.comp_mdifferentiableAt (f := fun p : ℝ × Y => ‖σ p.1 p.2‖ ^ 2)
      (x := (t, y)) hN1
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using h3
  have h3 : pathGradient e (fun s z => -((ρ * ‖σ s z‖) ^ 2 * slope g (ρ * ‖σ s z‖))) t y =
      (κ * ρ ^ 2 / 2 * (1 - (ρ * ‖σ t y‖ * Real.exp (g (ρ * ‖σ t y‖ : ℝ))) ^ 2)) •
        pathGradient e (fun s z => ‖σ s z‖ ^ 2) t y := by
    refine pathGradient_eq_smul fun w => ?_
    have h4 := pathDeriv_comp (e := e) (f := fun s z => ‖σ s z‖ ^ 2) hN1 h1.differentiableAt w
    simpa only [Real.sqrt_sq (norm_nonneg _), fderiv_eq_smul_deriv, h1.deriv, smul_eq_mul,
      mul_comm (pathDeriv _ _ _ _ _)] using h4
  obtain ⟨V, hV, hV'⟩ := exists_contMDiff_eq_vacuumForm (he := he) (p := (t, y)) hn hv hσ h0
  have hV := ((hV (t, y)).congr_of_eventuallyEq hV').mdifferentiableAt (by simp)
  have hP1 := hP.mdifferentiableAt (x := (t, y)) (by simp)
  rw [vortexForm_eq hg hρ hn hn1 hv hv1 hσ hσv P, pathCurvature_add_smul hP1 hV h2, h3,
    vacuumForm_sub P h0 (hn1 y)]
  -- the imaginary parts
  have h6 (q : ℍ[ℝ]) : q * star q = ((‖q‖ ^ 2 : ℝ) : ℍ[ℝ]) := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, sq]
  have h7 : (B t y * imQ (direction he u y) * star (σ t y)).im =
      B t y * imQ (direction he u y) * star (σ t y) := by
    have h8 := re_mul_star_eq_zero (hv1 t y) (hσv t y) (β := B t y * imQ (direction he u y))
      (by rw [← mul_assoc, hBv, neg_mul])
    conv_rhs => rw [← Quaternion.re_add_im (_ * _), h8, Quaternion.coe_zero, zero_add]
  have h8 (q : ℍ[ℝ]) (c : ℝ) : (c • q).im = c • q.im := Quaternion.im_smul _ _
  have h9 (w : Fin 3 → ℝ) : (imQ w).im = imQ w := rfl
  rw [pathGradient_norm hN1 h0, vortexSpinor_mul_imQ_mul_star hκ (hv1 t y) (hσv t y) (hBv t y)]
  generalize pathGradient e (fun s z => ‖σ s z‖ ^ 2) t y = A
  generalize pathDirac he u P σ t y = D
  have h10 (k l : ℝ) : (k • A * star (l • star (star A * imQ (v t y) -
      2 * (D * imQ (direction he u y) * star (σ t y))))).im = (k * l * ‖A‖ ^ 2) • imQ (v t y) -
        (2 * k * l) • (A * D * imQ (direction he u y) * star (σ t y)).im := by
    rw [Quaternion.star_smul, star_star, smul_mul_smul_comm, mul_sub, ← mul_assoc, h6,
      Quaternion.coe_mul_eq_smul, two_mul (_ * _), mul_add, h8, Quaternion.im_sub,
      Quaternion.im_add, h8, h9]
    simp only [mul_assoc]
    module
  have h11 (k : ℝ) : (k • A * (D - (1 / 2 : ℝ) • (star A * B t y)) * imQ (direction he u y) *
      star (σ t y)).im = k • (A * D * imQ (direction he u y) * star (σ t y)).im -
        (k * ‖A‖ ^ 2 / 2) • (B t y * imQ (direction he u y) * star (σ t y)) := by
    have h12 : A * (star A * B t y) = ‖A‖ ^ 2 • B t y := by
      rw [← mul_assoc, h6, Quaternion.coe_mul_eq_smul]
    simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, h12, Quaternion.im_sub, h8, h7]
    module
  rw [h10, h11, norm_smul, Real.norm_of_nonneg (by positivity)]
  module

end Vortex

end SeibergWitten.VortexSurface
