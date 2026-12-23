/-
Rigid trajectories of the blown-up gradient persist.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.ReplacedFamilies
import Canon.Lemmas.MonopoleFloer.Push.PersistentTrajectories
import Canon.Lemmas.MonopoleFloer.Push.RigidClock

/-!
# Rigid trajectories persist

A regular trajectory in dimension one that moves has a clock, a function which does not see the
circles and changes along the trajectory.  So if other terms replace those of its equation, then
there are trajectories of the new equations which tend to it, and all of them agree in the end up to
gauge transformations and translations.

## Main results

* `MonopoleFloer.exists_tendsToPath_of_rigid`: **existence**.
* `MonopoleFloer.eventually_mem_unparametrisedOrbit_of_rigid`: **uniqueness**.
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction
open Filter Metric Set Manifold UniformSpace
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open SemilinearFlow (IsFlowLine ReplacesTerm)
open FurtherProofs.MonopoleKnot hiding IsFlowLine

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)}
  {J : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
    Completion (FrameFields e.isFrame SpinorPair)}
  {ι P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {b : HilbertBasis ι ℝ (Completion (FrameFields e.isFrame SpinorPair))} {lam : ι → ℝ} {s : ℝ}
  {q : P → Field Y → Field Y}
  {N : ℕ → P → Completion (FrameFields e.isFrame SpinorPair) →
    Completion (FrameFields e.isFrame SpinorPair)} (h : IsCoulombFlow hT b lam J s q N)
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hq : ∀ ε, IsTame e.isFrame u (q ε)) {ε : P} {q' : ℕ → Field Y → Field Y}
  (hq' : ∀ i, IsTame e.isFrame u (q' i))
  {W : ℕ → ℕ → Completion (FrameFields e.isFrame SpinorPair) →
    Completion (FrameFields e.isFrame SpinorPair)} {R : ℕ → (ℝ → ℝ) → Prop}
  {a a' : CriticalClass e.isFrame u (q ε)} (hc : ∀ c, a.IsRepresentedBy e.isFrame u (q ε) c ∨
    a'.IsRepresentedBy e.isFrame u (q ε) c → IsNondegenerate e.isFrame u (q ε) c)
  {γ : ℝ → BlownUp Y} (hγ : IsTrajectory e.isFrame u (q ε) a a' γ) {T : Set (ℝ → Tangent Y)}
  (hs : s = 1 ∧ T = univ ∨ s = 0 ∧ (∀ t, (γ t).radius = 0) ∧ T = boundaryVariations)
  (hr : IsRegularWithin e.isFrame u (q ε) T γ) {θ : ℝ → Y → ℝ}
  {v : ℝ → FrameFields e.isFrame SpinorPair} (hv : IsCoulombPath u γ θ v)
  (hθ : IsCoulombGauge e.isFrame u γ θ) {x x' : FrameFields e.isFrame SpinorPair}
  (hx : (extendedSection.symm ⇑x).2.2 ≠ 0) (hx' : (extendedSection.symm ⇑x').2.2 ≠ 0)
  {y : ℕ → ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair)}
  (hy : ∀ n, (∀ t, y n t = hT.embed (n + 2) (v t)) ∧
    IsFlowLine b lam (N n ε) (hT.embed (n + 2) x) (hT.embed (n + 2) x') (y n))
  (hd : HasDimensionWithin e.isFrame u (q ε) T γ 1) (hne : ¬ IsConstantModuloGauge e.isFrame u γ)

include h hu hu0 hq hq' hc hγ hs hr hv hθ hx hx' hy hd hne

/-- **Rigid trajectories persist.** -/
theorem exists_tendsToPath_of_rigid
    (hW : ∀ i, IsCoulombFlow hT b lam J 1 (fun _ : ℝ => q' i) fun n _ => W n i)
    (hc' : ∀ i c, IsCriticalPoint e.isFrame u (q' i) c → IsNondegenerate e.isFrame u (q' i) c)
    (hR : ∀ i ρ, R i ρ → ∀ t, 0 ≤ ρ t)
    (hM : ∀ n, ∃ r M, ReplacesTerm b lam J (N n ε) (y n) atTop (W n)
      (fun i z => R i fun t => orderRadius hT J (n + 2) (z t)) r M) :
    ∃ γ' : ℕ → ℝ → BlownUp Y, TendsToPath e.isFrame u γ' γ ∧ ∀ᶠ i in atTop,
      (R i fun t => (γ' i t).radius) ∧
        ∃ a b : CriticalClass e.isFrame u (q' i), IsTrajectory e.isFrame u (q' i) a b (γ' i) := by
  obtain ⟨γ', θ', w, h1, h2⟩ := exists_tendsToPath_of_replacesTerm h hu hu0 hq hq' hγ hθ hv hx hx'
    hW hy hc' hR hM (V := ℝ) (K := fun _ _ => True) (n₀ := 0) fun n _ => by
    obtain ⟨f, hf, hfJ, -, hfs⟩ := h.exists_invariant hu hu0 hq hc hγ hs hr hv hθ n
      (fun t => ((hy n).1 t).symm) hd hne
    exact ⟨_, _, .of_invariant hf hfJ hfs atTop, 1, one_pos, .of_forall fun _ _ _ _ _ _ => trivial⟩
  exact ⟨γ', h1, h2.mono fun i hi => ⟨hi.1, hi.2.2.2⟩⟩

/-- **Trajectories near a rigid one are unique** up to translations. -/
theorem eventually_mem_unparametrisedOrbit_of_rigid {s' : ℝ}
    (hW : ∀ i, IsCoulombFlow hT b lam J s' (fun _ : ℝ => q' i) fun n _ => W n i) {r : ℝ} {M : _}
    (hM : ReplacesTerm b lam J (N 0 ε) (y 0) atTop (W 0)
      (fun i z => R i fun t => orderRadius hT J 2 (z t)) r M) {γ' : Fin 2 → ℕ → ℝ → BlownUp Y}
    (hlim : ∀ j, TendsToPath e.isFrame u (γ' j) γ)
    (hγ' : ∀ j, ∀ᶠ i in atTop, (∃ a b : CriticalClass e.isFrame u (q' i),
      IsTrajectory e.isFrame u (q' i) a b (γ' j i)) ∧ (s' = 1 ∨ ∀ t, (γ' j i t).radius = 0))
    (hR : ∀ j, ∀ᶠ i in atTop, ∀ τ, R i fun t => (γ' j i (t + τ)).radius) :
    ∀ᶠ i in atTop, γ' 1 i ∈ unparametrisedOrbit (e := e.toFun) e.isFrame u (γ' 0 i) := by
  have hj := isJetScale_freeOperator hu hu0 hn hT
  have hJ := h.isCircleAction_phase hu0
  obtain ⟨f, hf, hfJ, ⟨d, hd0, hfy⟩, hfs⟩ := h.exists_invariant hu hu0 hq hc hγ hs hr hv hθ 0
    (fun t => ((hy 0).1 t).symm) hd hne
  have h1 := eventually_exists_mem_gaugeOrbit h hu hu0 hq hq' hW hγ hθ hv hx hx' (hy 0).1 (hy 0).2
    hM (.of_invariant hf hfJ hfs atTop) hlim hγ' (S := univ) fun j w hw hwy δ hδ => by
    filter_upwards [hR j, hJ.eventually_exists_apply_eq
      (SemilinearFlow.uniformContinuous_of_tendsto (y 0).continuous (hy 0).2.tendsto_atBot
        (hy 0).2.tendsto_atTop) hf.continuous hfJ hd0 hfy (z := fun i t => hT.embed 2 (w i t))
      (hw.mono fun i hi => hj.continuous_embed hi.1.isSmoothFamily 2) hwy hδ] with i h2 ⟨τ, h3, h4⟩
    refine ⟨τ, mem_univ τ, h3, h2 τ, fun z hz => ?_⟩
    rw [hz, zero_add τ]
    exact sub_eq_zero.2 h4
  filter_upwards [h1] with i ⟨τ, _, τ', _, h2⟩
  exact ⟨τ - τ', h2⟩

end MonopoleFloer
