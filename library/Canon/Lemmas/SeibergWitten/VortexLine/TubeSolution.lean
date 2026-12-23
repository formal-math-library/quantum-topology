/-
Solutions of the Seiberg-Witten equations in a tube with linear flow, with the bounds for large
perturbations.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.Basic

/-!
# Solutions in tubes with linear flow

In a linear tube, in lengths `ρ⁻¹` and for the perturbation `r = 2 κ ρ²`, a connection has a part
`s` along the first field of the frame and a part `q` along the plane, and a spinor has the parts
`α` and `b / ρ`. For large `ρ` the equations in the plane are those of vortices, and the
derivatives along the line are given by `b`.

## Main definitions

* `SeibergWitten.VortexLine.IsTubeSolution`: the equations and the a priori bounds.
* `SeibergWitten.VortexLine.HasWinding`: the winding number of a section on an annulus.
-/

open Complex SeibergWitten.PlaneVortex StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.VortexLine

/-- Solutions in a tube of radius `d`, in lengths `ρ⁻¹`, with the bounds for large `ρ`. -/
structure IsTubeSolution (κ K ρ d : ℝ) (ν : ℝ → ℝ) (μ : ℝ → ℂ) (s : ℝ → ℂ → ℝ)
    (q α b : ℝ → ℂ → ℂ) : Prop where
  contDiffOn_line : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => s p.1 p.2) {p | ‖p.2‖ < d}
  contDiffOn_connection : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => q p.1 p.2) {p | ‖p.2‖ < d}
  contDiffOn_first : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => α p.1 p.2) {p | ‖p.2‖ < d}
  contDiffOn_second : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => b p.1 p.2) {p | ‖p.2‖ < d}
  curvature_line (t : ℝ) (z : ℂ) (hz : ‖z‖ < d) : deriv (fun t' => q t' z) t +
    fderiv ℝ (q t) z (flow (ν t) (μ t) z) - I * ν t * q t z + μ t * conj (q t z) -
      2 * wirtingerBar (fun w => (s t w : ℂ)) z = -(2 * κ * conj (α t z) * b t z)
  deriv_first (t : ℝ) (z : ℂ) (hz : ‖z‖ < d) : I * (deriv (fun t' => α t' z) t +
    fderiv ℝ (α t) z (flow (ν t) (μ t) z) - I * s t z * α t z) = del (q t) (b t) z
  curvature_plane (t : ℝ) (z : ℂ) (hz : ‖z‖ < d) :
    2 * (wirtinger (q t) z).im = κ * (1 - ‖α t z‖ ^ 2 + ‖b t z‖ ^ 2 / ρ ^ 2)
  deriv_second (t : ℝ) (z : ℂ) (hz : ‖z‖ < d) : I * (deriv (fun t' => b t' z) t +
    fderiv ℝ (b t) z (flow (ν t) (μ t) z) - I * (s t z + ν t) * b t z) =
      ρ ^ 2 * dbar (q t) (α t) z
  norm_first_sq_le (t : ℝ) (z : ℂ) (hz : ‖z‖ < d) : ‖α t z‖ ^ 2 ≤ 1 + K / ρ ^ 2
  norm_second_sq_le (t : ℝ) (z : ℂ) (hz : ‖z‖ < d) :
    ‖b t z‖ ^ 2 ≤ K * (1 - ‖α t z‖ ^ 2 + K / ρ ^ 2)
  norm_del_first_sq_le (t : ℝ) (z : ℂ) (hz : ‖z‖ < d) :
    ‖del (q t) (α t) z‖ ^ 2 ≤ K * (1 - ‖α t z‖ ^ 2 + K / ρ ^ 2)
  norm_dbar_first_le (t : ℝ) (z : ℂ) (hz : ‖z‖ < d) : ‖dbar (q t) (α t) z‖ ≤ K / ρ
  norm_second_deriv_le (t : ℝ) (z : ℂ) (hz : ‖z‖ < d) :
    ‖del (q t) (b t) z‖ ≤ K ∧ ‖dbar (q t) (b t) z‖ ≤ K

/-- The section winds `m` times about the annulus. -/
def HasWinding (m : ℤ) (r r' : ℝ) (α : ℂ → ℂ) : Prop :=
  ∃ θ : ℂ → ℝ, ContinuousOn θ {z | r ≤ ‖z‖ ∧ ‖z‖ < r'} ∧ ∀ z, r ≤ ‖z‖ → ‖z‖ < r' →
    α z = ‖α z‖ * (z / ‖z‖) ^ m * exp (I * θ z)

end SeibergWitten.VortexLine
