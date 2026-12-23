/-
Gauge transformations of the first component.
-/
import Canon.Lemmas.SeibergWitten.LargeField.Parts

/-!
# Gauge transformations of the first component

A gauge transformation multiplies the first component of the spinor.
-/

open MonopoleFloer SeibergWitten.LargeField Set
open scoped ContDiff Manifold Quaternion

namespace SeibergWitten.VortexLine

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : Y → Fin 3 → ℝ}

/-- The part `α` of a gauge transform. -/
theorem alphaPath_gaugeField (x : MonopoleFloer.Field Y) (γ : Y → ℂ) (y : Y) :
    alphaPath he u v (fun _ => gaugeField he u γ x) 0 y =
      spinorSMul (direction he u y) (γ y) (alphaPath he u v (fun _ => x) 0 y) := by
  have h : imQ (direction he u y) * (((γ y).re : ℍ[ℝ]) - (γ y).im • imQ (direction he u y)) =
      (((γ y).re : ℍ[ℝ]) - (γ y).im • imQ (direction he u y)) * imQ (direction he u y) := by
    rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, Quaternion.coe_commutes]
  simp only [alphaPath, alphaPart, gaugeField, spinorSMul]
  rw [smul_mul_assoc, sub_mul, mul_assoc _ (imQ (direction he u y)), h]
  simp only [mul_assoc]

end SeibergWitten.VortexLine
