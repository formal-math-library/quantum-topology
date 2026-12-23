/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.VanishingField

/-!
# Bounded solutions on the line are trajectories

Where the vector field of a solution bounded with all derivatives in local gauges almost vanishes,
the solution comes near critical points up to gauge.  So if these have gaps it has exponential
limits at both ends.

## Main results

* `FarTopology.InstantonClosed.exists_isFlowLine_of_bounded`: a bounded solution is a trajectory.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter MeasureTheory

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M] [ConnectedSpace M] {e : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element}

/-- **A solution on the line with bounded functional is a trajectory**, if near each time all its
derivatives are bounded in some gauge and the critical points have gaps. -/
theorem exists_isFlowLine_of_bounded {A : ℝ → Form M} (hA : IsSmoothPath A)
    (hA' : ∀ t, IsConnection (A t)) (hflow : ∀ t, formVelocity A t = vectorField P π (A t))
    {B : ℕ → List (Fin 3) → ℝ} (hjets : ∀ t, ∃ h ∈ gaugeGroup M, ∀ s ∈ Icc t (t + 1),
      ∀ k u i x, ‖e.iteratedDeriv u
        (formVelocity^[k] (fun r => gaugeTransform e h (A r)) s i) x‖ ≤ B k u)
    {m : ℝ} (hm : ∀ t, |perturbedChernSimons P π (A t)| ≤ m)
    (hgap : ∀ γ ∈ criticalSet P π, ∃ C₀ > 0, ∀ u, IsSmoothPair u → u.1 = 0 →
      ∫ x, pairInner u u x ∂Manifold.frameVolume e.toFun ≤ C₀ *
        ∫ x, pairInner (hessian P π γ u) (hessian P π γ u) x ∂Manifold.frameVolume e.toFun) :
    ∃ α ∈ criticalSet P π, ∃ β ∈ criticalSet P π, IsFlowLine P π α β A := by
  have hB : ∃ B₀ : List (Fin 3) → ℝ, ∀ t ∈ (univ : Set ℝ), ∃ g ∈ gaugeGroup M,
      ∀ w i x, ‖e.iteratedDeriv w (gaugeTransform e g (A t) i) x‖ ≤ B₀ w :=
    ⟨B 0, fun t _ => (hjets t).imp fun g hg =>
      ⟨hg.1, fun w i x => hg.2 t ⟨le_rfl, (lt_add_one t).le⟩ 0 w i x⟩⟩
  have hcompact := fun (s : ℕ → ℝ) hv =>
    exists_gauge_near_critical_along (P := P) (π := π) hA' hB (s := s) (fun n => mem_univ _) hv
  obtain ⟨α, hα, hαs⟩ := exists_end_atBot hA hA' (b := 0) (fun t _ => hflow t) (fun t _ => hjets t)
    (fun t _ => (abs_le.1 (hm t)).2) (fun s _ => hcompact s) hgap
  obtain ⟨β, hβ, hβs⟩ := exists_end_atTop hA hA' (a := 0) (fun t _ => hflow t) (fun t _ => hjets t)
    (fun t _ => (abs_le.1 (hm t)).1) (fun s _ => hcompact s) hgap
  exact ⟨α, hα, β, hβ, hA', hA, fun t i x => congrFun (congrFun (hflow t) i) x, hαs, hβs⟩

end FarTopology.InstantonClosed
