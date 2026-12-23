import Canon.Lemmas.Analysis.SemilinearFlow.RestPoint
import Canon.Lemmas.MonopoleFloer.BlownUp.AdjointSolutions
import Canon.Lemmas.MonopoleFloer.BlownUp.CoulombPath
import Canon.Lemmas.MonopoleFloer.BlownUp.Hyperbolic
import Canon.Lemmas.MonopoleFloer.Push.Nearby
import Canon.Lemmas.MonopoleFloer.Reducible.Nondegenerate

/-!
# Trajectories in a given Coulomb gauge

A trajectory on the blow-up, in a gauge with the Coulomb condition on the cylinder, is a flow line
in the Hilbert space between hyperbolic points.

## Main results

* `MonopoleFloer.IsCoulombFlow.exists_isFlowLine_of_isCoulombGauge`: flow lines from Coulomb gauges.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory UniformSpace Filter
open SemilinearFlow (IsFlowLine IsHyperbolicAt)
open FarTopology.InstantonClosed (FrameFields hasDerivAt_timePartial contMDiff_slice
  contMDiff_timeDeriv)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open FurtherProofs.MonopoleKnot hiding IsFlowLine

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)}
  {J : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
    Completion (FrameFields e.isFrame SpinorPair)}
  {ι P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {b : HilbertBasis ι ℝ (Completion (FrameFields e.isFrame SpinorPair))} {lam : ι → ℝ} {s : ℝ}
  {q : P → Field Y → Field Y}
  {N : ℕ → P → Completion (FrameFields e.isFrame SpinorPair) →
    Completion (FrameFields e.isFrame SpinorPair)} (h : IsCoulombFlow hT b lam J s q N)
  (hq : ∀ ε, IsTame e.isFrame u (q ε)) {ε : P}

include hu hu0 h hq

/-- **Trajectories in a given Coulomb gauge** are flow lines between hyperbolic points. -/
theorem IsCoulombFlow.exists_isFlowLine_of_isCoulombGauge
    {a a' : CriticalClass e.isFrame u (q ε)} (hnd : ∀ c, a.IsRepresentedBy e.isFrame u (q ε) c ∨
      a'.IsRepresentedBy e.isFrame u (q ε) c → IsNondegenerate e.isFrame u (q ε) c)
    {γ : ℝ → BlownUp Y}
    (hγ : IsTrajectory e.isFrame u (q ε) a a' γ) (hs : s = 1 ∨ s = 0 ∧ ∀ t, (γ t).radius = 0)
    {θ : ℝ → Y → ℝ} (hθ : IsCoulombGauge e.isFrame u γ θ) {v : ℝ → FrameFields e.isFrame SpinorPair}
    (hv : IsCoulombPath u γ θ v) :
    (∃ θ₀ θ₁, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ₀ ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ₁ ∧
      TendsSmoothly e.toFun atBot θ θ₀ ∧ TendsSmoothly e.toFun atTop θ θ₁) ∧
    ∃ (c c' : BlownUp Y) (x x' : FrameFields e.isFrame SpinorPair),
      a.IsRepresentedBy e.isFrame u (q ε) c ∧ a'.IsRepresentedBy e.isFrame u (q ε) c' ∧
      ⇑x = extendedSection (0, c.toPair) ∧ ⇑x' = extendedSection (0, c'.toPair) ∧
      IsFlowLine b lam (N 0 ε) (hT.embed 2 x) (hT.embed 2 x') (fun t => hT.embed 2 (v t)) ∧
      IsHyperbolicAt b lam J (N 0 ε) (hT.embed 2 x) ∧
      IsHyperbolicAt b lam J (N 0 ε) (hT.embed 2 x') := by
  have hj := isJetScale_freeOperator hu hu0 hn hT
  have hE : FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(v t) := by
    rw [funext hv.coe_eq]
    exact isSmoothFamily_coulomb hu hu0 hγ.1 hv.contMDiff
  have hg {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
      (fun y => Complex.exp (f y * Complex.I)) ∈ gaugeGroup Y := by
    simpa only [one_mul] using exp_mem_gaugeGroup hf 1
  obtain ⟨c₀, hc₀, h₀⟩ := hγ.2.2.2.1
  obtain ⟨c₁, hc₁, h₁⟩ := hγ.2.2.2.2
  obtain ⟨θ₀, hθ₀, hl₀, hd₀⟩ := hθ.exists_tendsSmoothly (.inl rfl)
  obtain ⟨θ₁, hθ₁, hl₁, hd₁⟩ := hθ.exists_tendsSmoothly (.inr rfl)
  have hp {c : BlownUp Y} (hc : IsConfiguration e.toFun c) {f : Y → ℝ}
      (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) := (hc.gauge hn (hg hf) hu0).isSmoothField_toPair
  have h₀' := hc₀.gauge hu hu0 (hq ε) (hg hθ₀)
  have h₁' := hc₁.gauge hu hu0 (hq ε) (hg hθ₁)
  have hy : IsFlowLine b lam (N 0 ε) (hT.embed 2 (pairSection e.isFrame (hp hc₀.1.1 hθ₀)))
      (hT.embed 2 (pairSection e.isFrame (hp hc₁.1.1 hθ₁))) fun t => hT.embed 2 (v t) :=
    ⟨hj.continuous_embed hE 2, h.isSolution_embed hu hu0 hq hγ (hs.imp_right And.right) hv
      hθ.integral_deriv hθ.iteratedDeriv_two,
      hv.tendsto_embed hj hγ.2.1 hc₀.1.1 hθ₀ h₀ hl₀ hd₀ rfl 2,
      hv.tendsto_embed hj hγ.2.1 hc₁.1.1 hθ₁ h₁ hl₁ hd₁ rfl 2⟩
  have hU {c : BlownUp Y} (hc : IsConfiguration e.toFun c) {x : FrameFields e.isFrame SpinorPair}
      (hx : ⇑x = extendedSection (0, c.toPair)) : J (hT.embed 2 x) ≠ 0 := fun h0 => by
    rw [h.apply_embed_eq_zero_iff hu0, hx, LinearEquiv.symm_apply_apply] at h0
    exact smul_ne_zero (by linarith [hc.2.1]) (spinor_ne_zero hc) h0
  have hr {l : Filter ℝ} [l.NeBot] {c : BlownUp Y} (hl : TendsToPoint e.toFun l γ c) :
      s = 1 ∨ s = 0 ∧ c.radius = 0 :=
    hs.imp_right fun h1 => ⟨h1.1, tendsto_nhds_unique hl.2.1 (by simp [h1.2])⟩
  exact ⟨⟨θ₀, θ₁, hθ₀, hθ₁, hl₀, hl₁⟩, _, _, _, _, h₀', h₁', rfl, rfl, hy,
    h.isHyperbolicAt hu hu0 hq (hnd _ (.inl h₀')) (hr h₀ :) rfl
      (hy.isDiagonal_left (h.contDiffAt 0 ε (hU h₀'.1.1 rfl)).continuousAt),
    h.isHyperbolicAt hu hu0 hq (hnd _ (.inr h₁')) (hr h₁ :) rfl
      (hy.isDiagonal_right (h.contDiffAt 0 ε (hU h₁'.1.1 rfl)).continuousAt)⟩

end MonopoleFloer
