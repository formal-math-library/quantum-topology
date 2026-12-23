/-
Flow lines of pairs move against the gradient on the blow-up.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.CoulombDerivative
import Canon.Lemmas.MonopoleFloer.Limits.Basic

/-!
# Flow lines on the blow-up

A flow line of pairs whose spinors are not zero is covered by a path on the blow-up, which moves
against the gradient there.  The perturbation may depend on the time.

## Main result

* `MonopoleFloer.isTrajectoryOn_blowUp`: **the path over a flow line.**
-/

open scoped Manifold ContDiff
open Set
open SeibergWitten (direction)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

/-- **The path over a flow line** moves against the gradient on the blow-up. -/
theorem isTrajectoryOn_blowUp {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
    [BorelSpace Y] [CompactSpace Y] [T2Space Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {u : (x : Y) → TangentSpace (𝓡 3) x}
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) {q : ℝ → Field Y → Field Y}
    (hq : ∀ t, IsTame he u (q t)) {z : ℝ → Field Y} (hz : IsSmoothFamily z) {I : Set ℝ}
    (hd : ∀ t ∈ I, timeDeriv 1 z t = -gradient he u (q t) (z t)) (h0 : ∀ t, (z t).2 ≠ 0) :
    IsTrajectoryOn he u q I fun t => blowUp e (z t) where
  isSmoothTangentPath := isSmoothTangentPath_blowUp he hz h0
  isConfiguration t := (isConfiguration_blowUp he (isSmoothField_slice hz t) (h0 t)).1
  tangentTimeDeriv_eq t ht := by
    have hc := isConfiguration_blowUp he (isSmoothField_slice hz t) (h0 t)
    have h1 := isTangent_neg_blownGradient hn (hq t).smooth hc.1 hc.2.ne'
    rw [tangentTimeDeriv_blowUp he hz h0, hd t ht,
      ← liftTangent_pushTangent he hc.1 hc.2.ne' h1.1.2.continuous h1.2]
    congr 1
    have h2 := pushTangent_blownGradient (he := he) (u := u) (q := q t) hc.2.ne' hc.1.1.2
    rw [blowDown_blowUp he (isSmoothField_slice hz t) (h0 t)] at h2
    rw [← h2]
    refine Prod.ext rfl ?_
    simp [pushTangent, add_comm]

end MonopoleFloer
