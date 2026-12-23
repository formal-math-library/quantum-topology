import Canon.Lemmas.Complex.DiscMoebiusMap
import Canon.Lemmas.RiemannSurface.SphereUnitDisc
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Möbius transformations of the disc around `∞` of the Riemann sphere

For `‖a‖ < 1` and `‖c‖ = 1` the Möbius transformation `w ↦ (c w + a) / (1 + ā c w)` of the unit
disc, read in the coordinate `w = 1 / z`, is a map of the disc `|z| ≥ 1` around `∞` of the Riemann
sphere `OnePoint ℂ` onto itself.  It is bijective with the transformation for `-c̄ a`, `c̄` as
inverse, continuous, holomorphic inside, and moves the boundary point `z = ζ⁻¹` to the boundary
point `z = η⁻¹`, where `η` is the image of `ζ` under the transformation of the circle.
-/

open Set Topology OnePoint Complex
open scoped Manifold ContDiff ComplexConjugate
open Canon.Models.RiemannSphereOnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace RiemannSphereDisc

/-- The map of the Riemann sphere that is the Möbius transformation `w ↦ (c w + a) / (1 + ā c w)`
in the coordinate `w = 1 / z`. -/
def sphereMoebius (a c : ℂ) (x : OnePoint ℂ) : OnePoint ℂ :=
  chartInfty.symm (discMoebius a c (chartInfty x))

/-- The inverse of the coordinate `1 / z` maps the closed unit disc into the disc around `∞`, and
the coordinate undoes it. -/
theorem chartInfty_symm_mem_outerDisc {w : ℂ} (hw : w ∈ Metric.closedBall (0 : ℂ) 1) :
    chartInfty.symm w ∈ outerDisc ∧ chartInfty (chartInfty.symm w) = w := by
  obtain ⟨x, hx, rfl⟩ := bijOn_chartInfty_outerDisc.surjOn hw
  rw [chartInfty.left_inv (outerDisc_subset_source hx)]
  exact ⟨hx, rfl⟩

variable {a c : ℂ}

/-- The transformation maps the disc around `∞` into itself. -/
theorem sphereMoebius_mem_outerDisc (ha : ‖a‖ < 1) (hc : ‖c‖ = 1) {x : OnePoint ℂ}
    (hx : x ∈ outerDisc) : sphereMoebius a c x ∈ outerDisc :=
  (chartInfty_symm_mem_outerDisc ((bijOn_discMoebius_closedBall ha hc).mapsTo
    (bijOn_chartInfty_outerDisc.mapsTo hx))).1

/-- The transformation for `-c̄ a`, `c̄` undoes the transformation for `a`, `c` on the disc around
`∞`. -/
theorem sphereMoebius_inv_apply (ha : ‖a‖ < 1) (hc : ‖c‖ = 1) {x : OnePoint ℂ}
    (hx : x ∈ outerDisc) : sphereMoebius (-(conj c * a)) (conj c) (sphereMoebius a c x) = x := by
  have h1 := bijOn_chartInfty_outerDisc.mapsTo hx
  have h2 := (bijOn_discMoebius_closedBall ha hc).mapsTo h1
  rw [sphereMoebius, sphereMoebius, (chartInfty_symm_mem_outerDisc h2).2,
    discMoebius_inv_apply ha hc (mem_closedBall_zero_iff.1 h1),
    chartInfty.left_inv (outerDisc_subset_source hx)]

/-- The transformation for `a`, `c` undoes the transformation for `-c̄ a`, `c̄` on the disc around
`∞`. -/
theorem sphereMoebius_apply_inv (ha : ‖a‖ < 1) (hc : ‖c‖ = 1) {x : OnePoint ℂ}
    (hx : x ∈ outerDisc) : sphereMoebius a c (sphereMoebius (-(conj c * a)) (conj c) x) = x := by
  have h1 := bijOn_chartInfty_outerDisc.mapsTo hx
  have h2 := (bijOn_discMoebius_closedBall (norm_neg_conj_mul_lt_one ha hc).1
    (norm_neg_conj_mul_lt_one ha hc).2).mapsTo h1
  rw [sphereMoebius, sphereMoebius, (chartInfty_symm_mem_outerDisc h2).2,
    discMoebius_apply_inv ha hc (mem_closedBall_zero_iff.1 h1),
    chartInfty.left_inv (outerDisc_subset_source hx)]

/-- The two transformations are inverse to each other on the disc around `∞`. -/
theorem invOn_sphereMoebius (ha : ‖a‖ < 1) (hc : ‖c‖ = 1) :
    InvOn (sphereMoebius (-(conj c * a)) (conj c)) (sphereMoebius a c) outerDisc outerDisc :=
  ⟨fun _ hx => sphereMoebius_inv_apply ha hc hx, fun _ hx => sphereMoebius_apply_inv ha hc hx⟩

/-- The transformation maps the disc around `∞` bijectively onto itself. -/
theorem bijOn_sphereMoebius_outerDisc (ha : ‖a‖ < 1) (hc : ‖c‖ = 1) :
    BijOn (sphereMoebius a c) outerDisc outerDisc :=
  (invOn_sphereMoebius ha hc).bijOn (fun _ hx => sphereMoebius_mem_outerDisc ha hc hx)
    (fun _ hx => sphereMoebius_mem_outerDisc (norm_neg_conj_mul_lt_one ha hc).1
      (norm_neg_conj_mul_lt_one ha hc).2 hx)

/-- The transformation is continuous on the disc around `∞`. -/
theorem continuousOn_sphereMoebius (ha : ‖a‖ < 1) (hc : ‖c‖ = 1) :
    ContinuousOn (sphereMoebius a c) outerDisc := by
  have h3 : ContinuousOn chartInfty.symm univ := by
    rw [← chartInfty_target]
    exact chartInfty.continuousOn_symm
  exact h3.comp ((continuousOn_discMoebius ha hc).comp continuousOn_chartInfty_outerDisc
    bijOn_chartInfty_outerDisc.mapsTo) (fun _ _ => mem_univ _)

/-- The transformation is holomorphic on the interior of the disc around `∞`. -/
theorem mdifferentiableOn_sphereMoebius (ha : ‖a‖ < 1) (hc : ‖c‖ = 1) :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (sphereMoebius a c) (interior outerDisc) := by
  have hmem : chartInfty ∈ atlas ℂ (OnePoint ℂ) := Or.inr rfl
  have h2 : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (discMoebius a c) (Metric.ball 0 1) :=
    (differentiableOn_discMoebius ha hc).mdifferentiableOn
  have h3 : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) chartInfty.symm chartInfty.target :=
    mdifferentiableOn_atlas_symm (I := 𝓘(ℂ)) hmem
  exact h3.comp (h2.comp mdifferentiableOn_chartInfty_interior_outerDisc
    bijOn_chartInfty_interior_outerDisc.mapsTo)
    (fun x _ => by rw [chartInfty_target]; exact mem_univ _)

/-- The transformation moves the boundary point `z = ζ⁻¹` to the boundary point `z = η⁻¹`, where
`η` is the image of `ζ` under the transformation of the unit circle. -/
theorem sphereMoebius_symm_inv_circle (ha : ‖a‖ < 1) (hc : ‖c‖ = 1) (ζ : Circle) :
    sphereMoebius a c (chartZero.symm (ζ : ℂ)⁻¹) =
      chartZero.symm ((discMoebiusCircle a c ha hc ζ : ℂ)⁻¹) := by
  have hη : ∀ η : Circle, chartInfty.symm (η : ℂ) = chartZero.symm (η : ℂ)⁻¹ := fun η => by
    have hmem : chartZero.symm (η : ℂ)⁻¹ ∈ outerDisc := by
      rw [chartZero_symm_apply, coe_mem_outerDisc_iff, norm_inv, Circle.norm_coe, inv_one]
    have h := chartInfty.left_inv (outerDisc_subset_source hmem)
    rwa [chartInfty_symm_inv_circle] at h
  rw [sphereMoebius, chartInfty_symm_inv_circle, ← coe_discMoebiusCircle a c ha hc, hη]

end RiemannSphereDisc
