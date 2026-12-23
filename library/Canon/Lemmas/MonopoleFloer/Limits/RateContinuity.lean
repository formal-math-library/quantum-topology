/-
The rate along triples that converge.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.RateLimits
import Canon.Lemmas.MonopoleFloer.Limits.OrbitPoints

/-!
# The rate along triples that converge

The rate of a point on the blow-up depends continuously on its triple, if all orders are used.

## Main results

* `MonopoleFloer.tendsto_rate_pairPoint`: **the rate is continuous**.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)} {q : Field Y → Field Y}

/-- **The rate is continuous** along triples that converge in every order. -/
theorem tendsto_rate_pairPoint (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    (hq : IsTame e.isFrame u q) {v : ℕ → FrameFields e.isFrame SpinorPair}
    {v' : FrameFields e.isFrame SpinorPair}
    (hr : ∀ n, 0 ≤ (pairPoint e.toFun (extendedSection.symm ⇑(v n)).2).radius)
    (hr' : 0 ≤ (pairPoint e.toFun (extendedSection.symm ⇑v').2).radius)
    (hlim : ∀ m, Tendsto (fun n => hT.embed m (v n)) atTop (𝓝 (hT.embed m v'))) :
    Tendsto (fun n => rate e.isFrame u q (pairPoint e.toFun (extendedSection.symm ⇑(v n)).2)) atTop
      (𝓝 (rate e.isFrame u q (pairPoint e.toFun (extendedSection.symm ⇑v').2))) :=
  have h (v : FrameFields e.isFrame SpinorPair) := (isSmoothExtended_symm v.contMDiff).2
  (tendsToPair_pairPoint (isJetScale_freeOperator hu hu0 hn hT) hlim hr hr').tendsto_rate hu hu0 hq
    (.of_forall fun n => isConfiguration_pairPoint e.isFrame (h (v n)) (hr n))
    (isConfiguration_pairPoint e.isFrame (h v') hr')

end MonopoleFloer
