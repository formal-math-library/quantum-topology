import Canon.Lemmas.RiemannSurface.SphereUnitDisc
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Rotations of the Riemann sphere

For a unit complex number `u` the rotation `z ↦ u⁻¹ z` of the Riemann sphere `OnePoint ℂ` (fixing
`0` and `∞`) is `w ↦ u w` in the coordinate `w = 1 / z`.  It is holomorphic, preserves the disc
`|z| ≥ 1` around `∞`, and rotates its boundary circle by `u`.
-/

open Set Topology OnePoint Complex
open scoped Manifold ContDiff ComplexConjugate
open Canon.Models.RiemannSphereOnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace RiemannSphereDisc

/-- The rotation `z ↦ u⁻¹ z` of the Riemann sphere, fixing `∞`; in the coordinate `1 / z` it is
the multiplication by `u`. -/
def sphereRot (u : Circle) : OnePoint ℂ ≃ₜ OnePoint ℂ :=
  Homeomorph.onePointCongr (Homeomorph.mulLeft₀ ((u : ℂ)⁻¹) (inv_ne_zero u.coe_ne_zero))

/-- The rotation multiplies the points of the plane by `u⁻¹`. -/
theorem sphereRot_coe (u : Circle) (z : ℂ) :
    sphereRot u (z : OnePoint ℂ) = (((u : ℂ)⁻¹ * z : ℂ) : OnePoint ℂ) := rfl

/-- The rotation fixes `∞`. -/
theorem sphereRot_infty (u : Circle) : sphereRot u (∞ : OnePoint ℂ) = (∞ : OnePoint ℂ) := rfl

/-- The rotation maps the disc around `∞` into itself. -/
theorem sphereRot_mem_outerDisc (u : Circle) {x : OnePoint ℂ} (hx : x ∈ outerDisc) :
    sphereRot u x ∈ outerDisc := by
  induction x using OnePoint.rec with
  | infty => exact infty_mem_outerDisc
  | coe z =>
    rw [sphereRot_coe, coe_mem_outerDisc_iff, norm_mul, norm_inv, Circle.norm_coe, inv_one,
      one_mul]
    exact (coe_mem_outerDisc_iff z).1 hx

/-- The rotation maps the disc around `∞` bijectively onto itself. -/
theorem bijOn_sphereRot_outerDisc (u : Circle) : BijOn (sphereRot u) outerDisc outerDisc := by
  refine ⟨fun _ hx => sphereRot_mem_outerDisc u hx, (sphereRot u).injective.injOn, fun y hy => ?_⟩
  induction y using OnePoint.rec with
  | infty => exact ⟨(∞ : OnePoint ℂ), infty_mem_outerDisc, rfl⟩
  | coe z =>
    refine ⟨(((u : ℂ) * z : ℂ) : OnePoint ℂ), (coe_mem_outerDisc_iff _).2 ?_, ?_⟩
    · rw [norm_mul, Circle.norm_coe, one_mul]
      exact (coe_mem_outerDisc_iff z).1 hy
    · rw [sphereRot_coe, inv_mul_cancel_left₀ u.coe_ne_zero]

/-- The rotation maps the boundary point `z = ζ⁻¹` to the boundary point `z = (u ζ)⁻¹`. -/
theorem sphereRot_symm_inv_circle (u ζ : Circle) :
    sphereRot u (chartZero.symm (ζ : ℂ)⁻¹) = chartZero.symm ((u * ζ : Circle) : ℂ)⁻¹ := by
  rw [chartZero_symm_apply, chartZero_symm_apply, sphereRot_coe, Circle.coe_mul, mul_inv]

/-- In the coordinate `1 / z` the rotation is the multiplication by `u`. -/
theorem sphereRot_eq_of_mem_source (u : Circle) {x : OnePoint ℂ} (hx : x ∈ chartInfty.source) :
    sphereRot u x = chartInfty.symm ((u : ℂ) * chartInfty x) := by
  rw [chartInfty_source] at hx
  induction x using OnePoint.rec with
  | infty => simp [chartInfty_infty, chartInfty_symm_apply, sphereRot_infty]
  | coe z =>
    have hz : z ≠ 0 := by
      rintro rfl
      obtain ⟨w, hw⟩ := hx
      simp at hw
    rw [chartInfty_coe hz, chartInfty_symm_apply, sphereInv_coe_of_ne
      (mul_ne_zero u.coe_ne_zero (inv_ne_zero hz)), sphereRot_coe, mul_inv, inv_inv]

/-- The rotation is holomorphic where the coordinate `1 / z` is defined. -/
theorem mdifferentiableOn_sphereRot (u : Circle) :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (sphereRot u) chartInfty.source := by
  have hmem : chartInfty ∈ atlas ℂ (OnePoint ℂ) := Or.inr rfl
  have h1 : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) chartInfty chartInfty.source :=
    mdifferentiableOn_atlas (I := 𝓘(ℂ)) hmem
  have h2 : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun w : ℂ => (u : ℂ) * w) univ :=
    (differentiable_id.const_mul (u : ℂ)).mdifferentiable.mdifferentiableOn
  have h3 : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) chartInfty.symm chartInfty.target :=
    mdifferentiableOn_atlas_symm (I := 𝓘(ℂ)) hmem
  have h4 := h3.comp (h2.comp h1 (fun _ _ => mem_univ _))
    (fun x _ => by rw [chartInfty_target]; exact mem_univ _)
  exact h4.congr fun x hx => sphereRot_eq_of_mem_source u hx

end RiemannSphereDisc
