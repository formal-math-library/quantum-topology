/-
First lemmas: monopoles near the vortices of a model.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.SeibergWitten.VortexLine.VacuumDistance
import Canon.Lemmas.SeibergWitten.LargeField.Parts

/-!
# Monopoles near the vortices of a model: first lemmas
-/

open Complex Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexLine

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

variable [IsManifold (𝓡 3) ∞ Y] {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u X : (y : Y) → TangentSpace (𝓡 3) y} {v b l W : Y → Fin 3 → ℝ} {κ E L : ℝ} {σ k : Y → ℍ[ℝ]}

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
