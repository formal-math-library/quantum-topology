/-
The sphere with `m = z` as a spectral curve in exponential variables.
-/
import Canon.Lemmas.RiemannSurface.SphereCharts
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# The curve `ℂ ∪ {∞}` with `m = z`

The coordinate in the two charts and the kernel `dz dw / (z - w)²`, written against
`d log z = dz / z` in each variable.
-/

noncomputable section

open Filter Set
open scoped Topology Manifold OnePoint

namespace TopologicalRecursion.SphereCurve

open Canon.Models.RiemannSphereOnePoint

attribute [local instance] sphereChartedSpace

/-- The coordinate `z` of the sphere, with the value `0` at `∞`. -/
def coord (x : OnePoint ℂ) : ℂ :=
  x.elim 0 id

theorem coord_chartZero : coord ∘ chartZero.symm = id :=
  funext fun _ => rfl

theorem coord_chartInfty : coord ∘ chartInfty.symm = fun w : ℂ => w⁻¹ := by
  funext w
  rw [Function.comp_apply, chartInfty_symm_apply]
  by_cases hw : w = 0
  · subst hw
    simp [coord]
  · rw [sphereInv_coe_of_ne hw]
    rfl

theorem coord_chartAt_infty :
    coord ∘ (chartAt ℂ (∞ : OnePoint ℂ)).symm = fun w : ℂ => w⁻¹ :=
  coord_chartInfty

theorem chartInfty_infty : chartAt ℂ (∞ : OnePoint ℂ) (∞ : OnePoint ℂ) = 0 := by
  show chartInfty (∞ : OnePoint ℂ) = 0
  rw [chartInfty_apply, sphereInv_infty, chartZero_coe]

theorem logDeriv_coord (z : ℂ) : logDeriv (coord ∘ chartZero.symm) z = z⁻¹ := by
  rw [coord_chartZero, logDeriv_apply, deriv_id]
  simp

theorem logDeriv_coord_infty {w : ℂ} (hw : w ≠ 0) :
    logDeriv (coord ∘ chartInfty.symm) w = -w⁻¹ := by
  rw [coord_chartInfty, logDeriv_apply, deriv_inv]
  field_simp

/-- The kernel `dz dw / (z - w)²` against `du = dz / z`. -/
def sphereKernel (p q : OnePoint ℂ) : ℂ :=
  coord p * coord q / (coord p - coord q) ^ 2

theorem kernel_coe_coe {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    sphereKernel z w * z⁻¹ * w⁻¹ = 1 / (z - w) ^ 2 := by
  show z * w / (z - w) ^ 2 * z⁻¹ * w⁻¹ = _
  field_simp

theorem kernel_coe_inv {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    sphereKernel z (w⁻¹ : ℂ) * z⁻¹ * -w⁻¹ = -(1 / (z * w - 1) ^ 2) := by
  show z * w⁻¹ / (z - w⁻¹) ^ 2 * z⁻¹ * -w⁻¹ = _
  field_simp

theorem kernel_inv_inv {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    sphereKernel (z⁻¹ : ℂ) (w⁻¹ : ℂ) * -z⁻¹ * -w⁻¹ = 1 / (z - w) ^ 2 := by
  show z⁻¹ * w⁻¹ / (z⁻¹ - w⁻¹) ^ 2 * -z⁻¹ * -w⁻¹ = _
  rw [inv_sub_inv hz hw, show (w - z) = -(z - w) by ring]
  field_simp

theorem sphereKernel_symm (p q : OnePoint ℂ) : sphereKernel p q = sphereKernel q p := by
  rw [sphereKernel, sphereKernel, mul_comm, show (coord p - coord q) ^ 2 = (coord q - coord p) ^ 2
    by ring]

end TopologicalRecursion.SphereCurve

end
