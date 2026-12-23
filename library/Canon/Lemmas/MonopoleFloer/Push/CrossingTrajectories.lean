/-
Trajectories of the blown-up gradient near a critical point.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.RestPointOrders
import Canon.Lemmas.MonopoleFloer.BlownUp.ConstantTrajectory
import Canon.Lemmas.MonopoleFloer.Push.PersistentTrajectories
import Canon.Lemmas.MonopoleFloer.Push.RigidClock
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Trajectories near a critical point

At a non-degenerate critical point the linearised equation has exactly one bounded solution, in
every order.  So if other terms replace those of the equation, then there are trajectories of the
new equations which tend to the point, and all of them agree in the end up to gauge transformations
and translations.

## Main results

* `MonopoleFloer.IsCoulombFlow.singlesOut_const`: the linearised equation.
* `MonopoleFloer.exists_tendsToPath_of_const`: **existence**.
* `MonopoleFloer.eventually_mem_unparametrisedOrbit_of_const`: **uniqueness**.
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction
open Filter Metric Set Manifold UniformSpace
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open SemilinearFlow (IsFlowLine ReplacesTerm SinglesOut)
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
  {a : CriticalClass e.isFrame u (q ε)} {c : BlownUp Y} (ha : a.IsRepresentedBy e.isFrame u (q ε) c)
  (hc : ∀ c, a.IsRepresentedBy e.isFrame u (q ε) c → IsNondegenerate e.isFrame u (q ε) c)
  (hs : s = 1 ∨ s = 0 ∧ c.radius = 0) (hθ : IsCoulombGauge e.isFrame u (fun _ => c) 0)
  {x : FrameFields e.isFrame SpinorPair} (hx : ⇑x = extendedSection (0, c.toPair))

include h hu hu0 hq ha hc hs hθ hx

omit h hu hq ha hc hs hθ hu0 [T2Space Y] [ConnectedSpace Y] [CompactSpace Y] [BorelSpace Y]
  [MeasurableSpace Y] in
/-- The triples of a constant path. -/
private theorem isCoulombPath_const : IsCoulombPath u (fun _ => c) 0 fun _ => x where
  contMDiff := contMDiff_const
  coe_eq t := by
    refine hx.trans (congrArg extendedSection (Prod.ext (funext fun y => by simp) ?_))
    simp [BlownUp.gauge_one]

/-- **Near a critical point no conditions are needed**, in every order. -/
theorem IsCoulombFlow.singlesOut_const (n : ℕ) {ι' : Type*} (l : Filter ι') :
    SinglesOut b lam J (N n ε) (.const ℝ (hT.embed (n + 2) x)) l (fun _ _ => (0 : Fin 0 → ℝ))
      0 := by
  by_contra hG
  obtain ⟨-, c₀, c₁, x₀, x₁, -, -, -, -, hl, h₀, -⟩ := h.exists_isFlowLine_of_isCoulombGauge hu hu0
    hq (fun c hc' => hc c (hc'.elim id id)) ha.isTrajectory_const
      (hs.imp_right fun hs => ⟨hs.1, fun _ => hs.2⟩) hθ (isCoulombPath_const hx)
  rw [tendsto_nhds_unique hl.tendsto_atBot tendsto_const_nhds] at h₀
  obtain ⟨hJ, hNJ, hJR, -, -⟩ := h.isCircleAction hu hu0 hq
  have h1 := (h.isScaleField ε).singlesOut_const hJR hJ h.exists_finset (fun _ hx => hx)
    (fun n θ x hx => ⟨h.apply_rotate_ne_zero hu0 θ hx, hNJ n ε θ x hx⟩) h₀ h₀.2.1 n l
  refine hG ?_
  rwa [add_comm 2 n] at h1

omit [ConnectedSpace Y] hc in
/-- The constant line of triples in every order. -/
private theorem IsCoulombFlow.isFlowLine_const (n : ℕ) :
    IsFlowLine b lam (N n ε) (hT.embed (n + 2) x) (hT.embed (n + 2) x)
      (BoundedContinuousFunction.const ℝ (hT.embed (n + 2) x)) := by
  obtain ⟨-, -, x₀, x₁, y, -, -, -, -, hy⟩ := h.exists_isFlowLine_embed hu hu0 (hq ε)
    ha.isTrajectory_const (hs.imp_right fun hs _ => hs.2) hθ (isCoulombPath_const hx)
  obtain ⟨h1, h2⟩ := hy n
  rw [show y n = .const ℝ (hT.embed (n + 2) x) from BoundedContinuousFunction.ext h1] at h2
  exact ⟨h2.continuous, h2.isSolution, tendsto_const_nhds, tendsto_const_nhds⟩

include hq'

/-- **Trajectories near a critical point exist** if other terms replace those of the equation. -/
theorem exists_tendsToPath_of_const
    (hW : ∀ i, IsCoulombFlow hT b lam J 1 (fun _ : ℝ => q' i) fun n _ => W n i)
    (hc' : ∀ i c, IsCriticalPoint e.isFrame u (q' i) c → IsNondegenerate e.isFrame u (q' i) c)
    (hR : ∀ i ρ, R i ρ → ∀ t, 0 ≤ ρ t)
    (hM : ∀ n, ∃ r M, ReplacesTerm b lam J (N n ε) (.const ℝ (hT.embed (n + 2) x)) atTop (W n)
      (fun i z => R i fun t => orderRadius hT J (n + 2) (z t)) r M) :
    ∃ γ' : ℕ → ℝ → BlownUp Y, TendsToPath e.isFrame u γ' (fun _ => c) ∧ ∀ᶠ i in atTop,
      (R i fun t => (γ' i t).radius) ∧
        ∃ a b : CriticalClass e.isFrame u (q' i), IsTrajectory e.isFrame u (q' i) a b (γ' i) := by
  have hv := isCoulombPath_const (u := u) hx
  have h0 := hv.spinor_ne_zero hn hu0 (fun _ => ha.1.1) 0
  obtain ⟨γ', θ', w, h1, h2⟩ := exists_tendsToPath_of_replacesTerm h hu hu0 hq hq'
    ha.isTrajectory_const hθ hv h0 h0 hW (y := fun n => .const ℝ (hT.embed (n + 2) x))
    (fun n => ⟨fun t => rfl, h.isFlowLine_const hu hu0 hq ha hs hθ hx n⟩) hc' hR hM
    (V := Fin 0 → ℝ) (K := fun _ _ => True) (n₀ := 0) fun n _ => ⟨_, _,
      h.singlesOut_const hu hu0 hq ha hc hs hθ hx n atTop, 1, one_pos,
        .of_forall fun _ _ _ _ _ _ => trivial⟩
  exact ⟨γ', h1, h2.mono fun i hi => ⟨hi.1, hi.2.2.2⟩⟩

/-- **Trajectories near a critical point are unique** up to translations. -/
theorem eventually_mem_unparametrisedOrbit_of_const {s' : ℝ}
    (hW : ∀ i, IsCoulombFlow hT b lam J s' (fun _ : ℝ => q' i) fun n _ => W n i) {r : ℝ} {M : _}
    (hM : ReplacesTerm b lam J (N 0 ε) (.const ℝ (hT.embed 2 x)) atTop (W 0)
      (fun i z => R i fun t => orderRadius hT J 2 (z t)) r M) {γ' : Fin 2 → ℕ → ℝ → BlownUp Y}
    (hlim : ∀ j, TendsToPath e.isFrame u (γ' j) fun _ => c)
    (hγ' : ∀ j, ∀ᶠ i in atTop, (∃ a b : CriticalClass e.isFrame u (q' i),
      IsTrajectory e.isFrame u (q' i) a b (γ' j i)) ∧ (s' = 1 ∨ ∀ t, (γ' j i t).radius = 0))
    (hR : ∀ j, ∀ᶠ i in atTop, ∃ τ, R i fun t => (γ' j i (t + τ)).radius) :
    ∀ᶠ i in atTop, γ' 1 i ∈ unparametrisedOrbit (e := e.toFun) e.isFrame u (γ' 0 i) := by
  have hv := isCoulombPath_const (u := u) hx
  have h0 := hv.spinor_ne_zero hn hu0 (fun _ => ha.1.1) 0
  have h1 := eventually_exists_mem_gaugeOrbit h hu hu0 hq hq' hW ha.isTrajectory_const hθ hv h0 h0
    (n := 0) (y := .const ℝ (hT.embed 2 x)) (fun _ => rfl)
    (h.isFlowLine_const hu hu0 hq ha hs hθ hx 0) hM
    (h.singlesOut_const hu hu0 hq ha hc hs hθ hx 0 atTop) hlim hγ' (S := univ)
    fun j w _ _ δ hδ => (hR j).mono fun i ⟨τ, hτ⟩ =>
      ⟨τ, mem_univ τ, fun t => by simpa using hδ.le, hτ, fun _ _ => rfl⟩
  filter_upwards [h1] with i ⟨τ, _, τ', _, h2⟩
  exact ⟨τ - τ', h2⟩

end MonopoleFloer
