/-
The equations see only the direction of the field of the spin-c structure.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.PathColumns

/-!
# Fields with the same direction

The vector field of the spin-c structure enters the Seiberg-Witten equations by its direction only.
So two fields with the same direction have the same solutions.

## Main results

* `SeibergWitten.VortexSurface.gradient_eq_of_direction_eq`,
  `SeibergWitten.VortexSurface.gaugeField_eq_of_direction_eq`: the gradient and gauge
  transformations.
* `SeibergWitten.VortexSurface.IsPerturbedLine.of_direction_eq`: solutions.
* `SeibergWitten.VortexSurface.HasMonopoleEnds.of_direction_eq`: their perturbations.
* `SeibergWitten.VortexSurface.IsRigidWith.of_direction_eq`,
  `SeibergWitten.VortexSurface.HasColumns.of_direction_eq`: isolated solutions, and their number.
-/

open Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u u' : (y : Y) → TangentSpace (𝓡 3) y} (h : direction he u = direction he u')
  {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y} {x y : MonopoleFloer.Field Y}
  {z : ℝ → MonopoleFloer.Field Y}
include h

private theorem dirac_eq : dirac he u = dirac he u' := by
  unfold dirac SeibergWitten.spinorDeriv
  rw [h]

/-- The curvature for fields with the same direction. -/
theorem starCurvature_eq_of_direction_eq : starCurvature he u = starCurvature he u' := by
  unfold starCurvature curvature
  rw [h]

/-- **The gradient** for fields with the same direction. -/
theorem gradient_eq_of_direction_eq :
    MonopoleFloer.gradient he u = MonopoleFloer.gradient he u' := by
  unfold MonopoleFloer.gradient diracOperator
  rw [starCurvature_eq_of_direction_eq h, h, dirac_eq h]

/-- **Gauge transformations** for fields with the same direction. -/
theorem gaugeField_eq_of_direction_eq :
    MonopoleFloer.gaugeField he u = MonopoleFloer.gaugeField he u' := by
  unfold MonopoleFloer.gaugeField
  rw [h]

/-- **Solutions** for fields with the same direction. -/
theorem IsPerturbedLine.of_direction_eq {p : ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    (hz : IsPerturbedLine he u p x y z) : IsPerturbedLine he u' p x y z := by
  obtain ⟨h1, h2, h3, h4⟩ := hz
  rw [gradient_eq_of_direction_eq h] at h2
  rw [gaugeField_eq_of_direction_eq h] at h4
  exact ⟨h1, h2, h3, h4⟩

variable [MeasurableSpace Y] [BorelSpace Y]

/-- Tame perturbations for fields with the same direction. -/
theorem isTame_of_direction_eq [T2Space Y] [CompactSpace Y] (hq : IsTame he u q) :
    IsTame he u' q := by
  have h1 : covariantNormSq he u = covariantNormSq he u' := by
    unfold covariantNormSq SeibergWitten.spinorDeriv
    rw [h]
  exact { hq with
    exists_gradient := gaugeField_eq_of_direction_eq h ▸ hq.exists_gradient
    covariant_bound := h1 ▸ hq.covariant_bound }

/-- **Perturbations that move for a while**, for fields with the same direction. -/
theorem HasMonopoleEnds.of_direction_eq [T2Space Y] [CompactSpace Y] {w : ℝ → Y → Fin 3 → ℝ}
    (hw : HasMonopoleEnds he u w x y) : HasMonopoleEnds he u' w x y := by
  obtain ⟨h0, S, w₀, w₁, h2, h3, h4⟩ := hw
  refine ⟨h0, S, w₀, w₁, h2, h3, fun p hp => ?_⟩
  obtain ⟨h5, ⟨⟨h6, h7⟩, h8⟩, h9⟩ := h4 p hp
  rw [gradient_eq_of_direction_eq h] at h7
  have h10 (q) : blownGradient he u q = blownGradient he u' q := by
    unfold blownGradient rate spinorGradient diracOperator
    rw [gradient_eq_of_direction_eq h, dirac_eq h]
  unfold MonopoleFloer.IsNondegenerate MonopoleFloer.IsCriticalPoint IsOrbitTangent hessian
    gaugeDirection at h9 ⊢
  rw [h10, h] at h9
  exact ⟨isTame_of_direction_eq h h5, ⟨⟨h6, h7⟩, h8⟩, h9⟩

omit [MeasurableSpace Y] [BorelSpace Y] in
private theorem pathHessian_direction_eq : pathHessian he u = pathHessian he u' := by
  have h1 : linearizationSymbol he u = linearizationSymbol he u' := by
    unfold linearizationSymbol linearizationSpinor linearizationForm linearizationFunction
    rw [h, dirac_eq h]
  have h3 : sliceTerm u 0 he = sliceTerm u' 0 he := funext fun y =>
    ContinuousLinearMap.ext fun v => congrArg (fun f => tripleValue
      (f y ((2 : ℝ) • (0 : MonopoleFloer.Field Y).2 y) ((0 : MonopoleFloer.Field Y).1 y)
        (valueTriple v, 0))) h1
  unfold pathHessian
  rw [h3, h]

/-- **Isolated solutions** for fields with the same direction. -/
theorem IsRigidWith.of_direction_eq {m : ℕ} {W : Fin m → ℝ → Y → SpinorPair}
    (hz : IsRigidWith he u W z) : IsRigidWith he u' W z := by
  obtain ⟨h3, h4⟩ := hz
  rw [pathHessian_direction_eq h] at h3 h4
  exact ⟨h3, h4⟩

/-- Columns for fields with the same direction. -/
theorem HasColumns.of_direction_eq {n : ℕ} {A φ : ℝ → Y → ℍ[ℝ]} (hz : HasColumns he u n A φ) :
    HasColumns he u' n A φ := by
  unfold HasColumns at hz ⊢
  rwa [pathHessian_direction_eq h] at hz

end SeibergWitten.VortexSurface
