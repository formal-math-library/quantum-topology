/-
Bounds for the connection of a steady vortex on a part of a three-manifold with a flat frame.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.FlatCalculus
import Canon.Lemmas.SeibergWitten.VortexSurface.HarmonicForm
import Canon.Lemmas.SeibergWitten.VortexSurface.VortexFactors

/-!
# Steady vacua in flat coordinates

Where its section has no zeros the connection of a vortex is a multiple of that of the vacuum. In
flat coordinates the latter is bounded by the first derivatives of the section, if these do not
depend on the time.

## Main results

* `SeibergWitten.VortexSurface.vortexForm_eq_smul`: the connection of the vortex.
* `SeibergWitten.VortexSurface.IsFlatRegion.norm_vacuumForm_le`,
  `SeibergWitten.VortexSurface.IsFlatRegion.norm_strengthForm_le`: bounds for the vacuum.
-/

open Complex Filter Manifold MonopoleFloer FurtherProofs.MonopoleKnot
open SeibergWitten.LargeField SeibergWitten.VortexLine Topology
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v' : ℝ → Y → Fin 3 → ℝ} {t : ℝ}

/-- Where the section is not zero the vortex is a multiple of the vacuum. -/
theorem vortexForm_eq_smul {κ ρ : ℝ} {g : ℂ → ℝ} (hg : IsProfile κ g) (hρ : 0 < ρ)
    {σ P : ℝ → Y → ℍ[ℝ]} {y : Y}
    (hσ : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × Y => σ p.1 p.2) (t, y))
    (h0 : σ t y ≠ 0) (hP : P t y = 0) : vortexForm he u v' g ρ P σ t y =
      -((ρ * ‖σ t y‖) ^ 2 * slope g (ρ * ‖σ t y‖)) • vacuumForm he u v' σ t y := by
  have h1 := norm_pos_iff.2 h0
  have h2 := (pathGradient_radial (e := e) hσ h0 (hasDerivAt_profile hg (mul_pos hρ h1))).2
  have h3 : pathDirac he u P σ t y = pathDirac he u 0 σ t y := by simp [pathDirac, hP]
  have h4 : ρ * (ρ * ‖σ t y‖ * slope g (ρ * ‖σ t y‖)) / (2 * ‖σ t y‖) =
      ρ ^ 2 * slope g (ρ * ‖σ t y‖) / 2 := by field_simp
  have h5 : -((ρ * ‖σ t y‖) ^ 2 * slope g (ρ * ‖σ t y‖)) * (‖σ t y‖ ^ 2)⁻¹ =
      -(ρ ^ 2 * slope g (ρ * ‖σ t y‖)) := by field_simp
  rw [vortexForm, h2, h3, hP, vacuumForm, smul_smul, h4, h5, zero_add,
    two_mul (pathDirac _ _ _ _ _ _ * _ * _), two_mul (imQ _ * _)]
  simp only [star_sub, star_add, star_mul, star_imQ, star_star, mul_neg, neg_mul, mul_assoc,
    mul_smul_comm]
  module

namespace IsFlatRegion

variable {v m n : Fin 3 → ℝ} {D : Set (ℝ × ℂ)} {f : ℝ × ℂ → Y} {p : ℝ × ℂ}
  (hf : IsFlatRegion e v m D f) (hp : p ∈ D)
include hf hp

include he in
/-- The gradient of a function that does not depend on the time. -/
theorem norm_pathGradient_le {g : ℝ → Y → ℝ} {G : ℝ × ℂ → ℝ}
    (h : ∀ᶠ q in 𝓝 p, ∀ s, g s (f q) = G q) (hG : DifferentiableAt ℝ G p) :
    ‖pathGradient e g t (f p)‖ ≤ 3 * ‖fderiv ℝ G p‖ := by
  have h1 := differentiableAt_and_mdifferentiableAt
    (hf.mdifferentiableAt_of_steady (he := he) hp h hG t)
  have h2 : (fun q => g t (f q)) =ᶠ[𝓝 p] G := h.mono fun q hq => hq t
  have h3 : deriv (fun s => g s (f p)) t = 0 := by
    rw [show (fun s => g s (f p)) = fun _ => G p from funext h.self_of_nhds, deriv_const]
  have hv := norm_imQ hf.dotProduct_line
  have hm := norm_imQ hf.dotProduct_plane
  have h4 (x : ℝ × ℂ) (hx : ‖x‖ = 1) : ‖fderiv ℝ G p x‖ ≤ ‖fderiv ℝ G p‖ := by
    simpa [hx] using (fderiv ℝ G p).le_opNorm x
  rw [hf.pathGradient_apply hp h1.2, h3, h2.fderiv_eq, Quaternion.coe_zero, zero_add]
  refine (norm_add₃_le).trans ?_
  rw [norm_smul, norm_smul, norm_smul, norm_mul, hv, hm, mul_one, mul_one, mul_one, mul_one]
  linarith [h4 (1, 0) (by simp), h4 (0, 1) (by simp), h4 (0, I) (by simp)]

/-- The Dirac operator on a spinor that does not depend on the time. -/
theorem norm_pathDirac_le (hn : ∀ q ∈ D, direction he u (f q) = n) {σ : ℝ → Y → ℍ[ℝ]}
    {G : ℝ × ℂ → ℍ[ℝ]} (h : ∀ᶠ q in 𝓝 p, ∀ s, σ s (f q) = G q) (hG : DifferentiableAt ℝ G p) :
    ‖pathDirac he u 0 σ t (f p)‖ ≤ 3 * ‖fderiv ℝ G p‖ := by
  have h1 := differentiableAt_and_mdifferentiableAt
    (hf.mdifferentiableAt_of_steady (he := he) hp h hG t)
  have h2 : (fun q => σ t (f q)) =ᶠ[𝓝 p] G := h.mono fun q hq => hq t
  have h3 : deriv (fun s => σ s (f p)) t = 0 := by
    rw [show (fun s => σ s (f p)) = fun _ => G p from funext h.self_of_nhds, deriv_const]
  have hv := norm_imQ hf.dotProduct_line
  have hm := norm_imQ hf.dotProduct_plane
  have h4 (x : ℝ × ℂ) (hx : ‖x‖ = 1) : ‖fderiv ℝ G p x‖ ≤ ‖fderiv ℝ G p‖ := by
    simpa [hx] using (fderiv ℝ G p).le_opNorm x
  rw [hf.pathDirac_apply hp hn h1.2, h3, h2.fderiv_eq, zero_sub, norm_neg]
  refine (norm_add₃_le).trans ?_
  rw [norm_mul, norm_mul, norm_mul, norm_mul, hv, hm, one_mul, one_mul, one_mul, one_mul]
  linarith [h4 (1, 0) (by simp), h4 (0, 1) (by simp), h4 (0, I) (by simp)]

include he in
/-- The change of the connection for a steady perturbation of variable length. -/
theorem norm_strengthForm_le (hv : v' t (f p) ⬝ᵥ v' t (f p) = 1) {l : ℝ → Y → ℝ} {L : ℝ × ℂ → ℝ}
    (h : ∀ᶠ q in 𝓝 p, ∀ s, l s (f q) = L q) (hL : DifferentiableAt ℝ (fun q => Real.log (L q)) p) :
    ‖strengthForm e v' l t (f p)‖ ≤ 3 * ‖fderiv ℝ (fun q => Real.log (L q)) p‖ := by
  rw [strengthForm, norm_mul, norm_imQ hv, one_mul]
  exact hf.norm_pathGradient_le (he := he) hp
    (h.mono fun q hq s => congrArg Real.log (hq s)) hL

/-- The connection of a steady vacuum. -/
theorem norm_vacuumForm_le (hn : ∀ q ∈ D, direction he u (f q) = n) (hn1 : n ⬝ᵥ n = 1)
    (hv : v' t (f p) ⬝ᵥ v' t (f p) = 1) {σ : ℝ → Y → ℍ[ℝ]} {G : ℝ × ℂ → ℍ[ℝ]}
    (h : ∀ᶠ q in 𝓝 p, ∀ s, σ s (f q) = G q) (hG : DifferentiableAt ℝ G p) (h0 : G p ≠ 0) :
    ‖vacuumForm he u v' σ t (f p)‖ ≤ 12 * ‖fderiv ℝ G p‖ / ‖G p‖ := by
  have h1 := norm_pos_iff.2 h0
  have h2 := hf.norm_pathGradient_le (he := he) (t := t) hp (g := fun s y => ‖σ s y‖ ^ 2)
    (G := fun q => ‖G q‖ ^ 2) (h.mono fun q hq s => by rw [hq]) (hG.norm_sq ℝ)
  have h3 : ‖fderiv ℝ (fun q => ‖G q‖ ^ 2) p‖ ≤ 2 * ‖G p‖ * ‖fderiv ℝ G p‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    rw [hG.hasFDerivAt.norm_sq.fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, nsmul_eq_mul,
      Nat.cast_ofNat, norm_mul, Real.norm_ofNat, Real.norm_eq_abs]
    rw [mul_assoc 2, mul_assoc 2, mul_assoc ‖G p‖]
    exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left ((fderiv ℝ G p).le_opNorm x) (norm_nonneg _))) zero_le_two
  have h4 := hf.norm_pathDirac_le (he := he) (t := t) hp hn h hG
  rw [vacuumForm, h.self_of_nhds, norm_smul, norm_star, norm_inv, norm_pow, norm_norm,
    inv_mul_le_iff₀ (by positivity)]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_star, norm_star, norm_imQ hv, hn p hp,
    norm_imQ hn1, mul_one, mul_one,
    show ‖(2 : ℍ[ℝ])‖ = 2 from (Quaternion.norm_coe 2).trans abs_two]
  have h5 : ‖G p‖ ^ 2 * (12 * ‖fderiv ℝ G p‖ / ‖G p‖) = 12 * ‖fderiv ℝ G p‖ * ‖G p‖ := by
    field_simp
  rw [h5]
  nlinarith [mul_le_mul_of_nonneg_right h4 h1.le]

end IsFlatRegion

end SeibergWitten.VortexSurface
