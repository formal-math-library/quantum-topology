/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.ContinuationEnergy
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.VanishingField

/-!
# The ends of a bounded solution of interpolating data

Before the time `0` and after the time `1` a solution of interpolating data solves the flow
equation of the respective data.  So if there it is bounded with all derivatives in local gauges
and the functional is bounded on the side it falls from or towards, it has exponential limits at
critical points with gaps.

## Main results

* `FarTopology.InstantonClosed.exists_isFlowLine_homotopy_of_bounded`: a bounded solution runs
  between critical points.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter MeasureTheory

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M] [ConnectedSpace M] {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  (H : Homotopy P π P' π')

/-- **A bounded solution of interpolating data runs between critical points.**  It is enough that
on each side all derivatives are bounded near each time in some gauge, that the functional is
bounded above on the left and below on the right, and that the critical points have gaps. -/
theorem exists_isFlowLine_homotopy_of_bounded {A : ℝ → Form M} (hA : IsSmoothPath A)
    (hA' : ∀ t, IsConnection (A t))
    (hflow : ∀ t, formVelocity A t =
      matForm (H.frameVelocity t) (A t) + starCurvature (H.frame t) (A t) + H.gradient t (A t))
    {B : ℕ → List (Fin 3) → ℝ} (hjets : ∀ t ≤ 0, ∃ h ∈ gaugeGroup M, ∀ s ∈ Icc t (t + 1),
      ∀ k u i x, ‖e.iteratedDeriv u
        (formVelocity^[k] (fun r => gaugeTransform e h (A r)) s i) x‖ ≤ B k u)
    {B' : ℕ → List (Fin 3) → ℝ} (hjets' : ∀ t ≥ 1, ∃ h ∈ gaugeGroup M, ∀ s ∈ Icc t (t + 1),
      ∀ k u i x, ‖e'.iteratedDeriv u
        (formVelocity^[k] (fun r => gaugeTransform e' h (A r)) s i) x‖ ≤ B' k u)
    {m m' : ℝ} (hm : ∀ t ≤ 0, perturbedChernSimons P π (A t) ≤ m)
    (hm' : ∀ t ≥ 1, m' ≤ perturbedChernSimons P' π' (A t))
    (hgap : ∀ γ ∈ criticalSet P π, ∃ C₀ > 0, ∀ u, IsSmoothPair u → u.1 = 0 →
      ∫ x, pairInner u u x ∂Manifold.frameVolume e.toFun ≤ C₀ *
        ∫ x, pairInner (hessian P π γ u) (hessian P π γ u) x ∂Manifold.frameVolume e.toFun)
    (hgap' : ∀ γ ∈ criticalSet P' π', ∃ C₀ > 0, ∀ u, IsSmoothPair u → u.1 = 0 →
      ∫ x, pairInner u u x ∂Manifold.frameVolume e'.toFun ≤ C₀ *
        ∫ x, pairInner (hessian P' π' γ u) (hessian P' π' γ u) x ∂Manifold.frameVolume e'.toFun) :
    ∃ α ∈ criticalSet P π, ∃ β ∈ criticalSet P' π', H.IsFlowLine α β A := by
  have hleft : ∀ t ≤ (0 : ℝ), formVelocity A t = vectorField P π (A t) := fun t ht =>
    formVelocity_eq_of_closure hA hA'
      (fun s (hs : s ∈ Iio (0 : ℝ)) => (hflow s).trans (flowField_of_neg H hs _))
      t (by rw [closure_Iio]; exact ht)
  have hright : ∀ t ≥ (1 : ℝ), formVelocity A t = vectorField P' π' (A t) := fun t ht =>
    formVelocity_eq_of_closure hA hA'
      (fun s (hs : s ∈ Ioi (1 : ℝ)) => (hflow s).trans (flowField_of_one_lt H hs _))
      t (by rw [closure_Ioi]; exact ht)
  obtain ⟨α, hα, hαs⟩ := exists_end_atBot hA hA' hleft hjets hm (fun s hs =>
    exists_gauge_near_critical_along (S := Iic 0) hA'
      ⟨B 0, fun t ht => (hjets t ht).imp fun g hg =>
        ⟨hg.1, fun w i x => hg.2 t ⟨le_rfl, (lt_add_one t).le⟩ 0 w i x⟩⟩ hs) hgap
  obtain ⟨β, hβ, hβs⟩ := exists_end_atTop hA hA' hright hjets' hm' (fun s hs =>
    exists_gauge_near_critical_along (S := Ici 1) hA'
      ⟨B' 0, fun t ht => (hjets' t ht).imp fun g hg =>
        ⟨hg.1, fun w i x => hg.2 t ⟨le_rfl, (lt_add_one t).le⟩ 0 w i x⟩⟩ hs) hgap'
  refine ⟨α, hα, β, hβ, hA', hA, fun t a x => congrFun (congrFun (hflow t) a) x, hαs, ?_⟩
  have h := isExpSmall_turnPair (e := e') (e' := e) (T := fun _ => 1)
    (fun _ _ => contMDiff_const) (isSmoothPairPath_sub hA hβ.1) hβs
  simpa only [turnPair, matForm_one] using h

end FarTopology.InstantonClosed
