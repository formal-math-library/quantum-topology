/-
The limits of paths on the blow-up in Coulomb gauge.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.CoulombPath
import Canon.Lemmas.MonopoleFloer.Push.Nearby

/-!
# The limits of paths in Coulomb gauge

The gauge transformations which bring a path on the blow-up into Coulomb gauge are exponentials, and
they converge at the ends.  So the limits in Coulomb gauge are gauge transforms of the limits of the
path by exponentials.

## Main result

* `MonopoleFloer.IsCoulombGauge.exists_pairPoint_eq`: **the limits in Coulomb gauge**.
-/

open scoped Manifold ContDiff Topology
open Set Manifold UniformSpace Filter
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o} {u : (x : Y) → TangentSpace (𝓡 3) x}
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)}

/-- **The limits of a path in Coulomb gauge** are gauge transforms of the limits of the path by
exponentials. -/
theorem IsCoulombGauge.exists_pairPoint_eq (hj : IsJetScale hT) (hu0 : ∀ x, u x ≠ 0)
    {γ : ℝ → BlownUp Y} {θ : ℝ → Y → ℝ} (hθ : IsCoulombGauge e.isFrame u γ θ)
    {v : ℝ → FrameFields e.isFrame SpinorPair} (hv : IsCoulombPath u γ θ v)
    (hγ : ∀ t, IsConfiguration e.toFun (γ t)) {l : Filter ℝ} [l.NeBot] (hl : l = atBot ∨ l = atTop)
    {c : BlownUp Y} (hc : IsConfiguration e.toFun c) (h : TendsToPoint e.toFun l γ c)
    {x : FrameFields e.isFrame SpinorPair}
    (hx : Tendsto (fun t => hT.embed 0 (v t)) l (𝓝 (hT.embed 0 x))) :
    ∃ f : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧ pairPoint e.toFun (extendedSection.symm ⇑x).2 =
      c.gauge e.isFrame u fun y => Complex.exp (f y * Complex.I) := by
  obtain ⟨f, hf, h1, h2⟩ := hθ.exists_tendsSmoothly hl
  have hg : (fun y => Complex.exp (f y * Complex.I)) ∈ gaugeGroup Y := by
    simpa only [one_mul] using exp_mem_gaugeGroup hf 1
  have hc' := hc.gauge hn hg hu0
  let z : FrameFields e.isFrame SpinorPair := .mk e.isFrame _ (contMDiff_extendedSection
    (w := (0, _)) ⟨contMDiff_const, hc'.isSmoothField_toPair⟩)
  obtain rfl : x = z := hT.embed_injective 0 (tendsto_nhds_unique hx
    (hv.tendsto_embed hj hγ hc hf h h1 h2 (x := z) rfl 0))
  refine ⟨f, hf, ?_⟩
  rw [show ⇑z = extendedSection (0, _) from rfl, LinearEquiv.symm_apply_apply]
  exact pairPoint_toPair hc'

end MonopoleFloer
