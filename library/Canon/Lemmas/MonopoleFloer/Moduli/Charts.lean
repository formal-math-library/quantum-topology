/-
Charts of the moduli spaces of trajectories.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.KernelCharts
import Canon.Lemmas.MonopoleFloer.Moduli.AllOrders
import Canon.Lemmas.MonopoleFloer.Moduli.Ends
import Canon.Lemmas.MonopoleFloer.Moduli.NearbyGauges
import Canon.Lemmas.MonopoleFloer.Moduli.Space

/-!
# Charts of the moduli spaces of trajectories

The trajectories near a regular one are solutions of a semilinear equation in Coulomb gauge.  So
their moduli space is a manifold there, and the bounded solutions of the linearised equation are its
tangent space.  At the boundary of the blow-up the solutions with a negative radius are left out.

## Main results

* `MonopoleFloer.IsCoulombFlow.exists_isTrajectory`: bounded solutions are trajectories.
* `MonopoleFloer.IsCoulombFlow.exists_isRotationChart`: the solutions near a regular trajectory.
* `MonopoleFloer.IsCoulombFlow.exists_isOpenEmbedding_moduliSpace`: **charts of the moduli space**.
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction
open Filter Metric Set Manifold
open UniformSpace (Completion)
open FarTopology.InstantonClosed (FrameFields)
open FarTopology.InstantonClosed.Cylinder (IsSolution)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open SemilinearFlow (IsFlowLine IsLinearSolution IsRotationChart rotate)
open FurtherProofs.MonopoleKnot hiding IsFlowLine

noncomputable section

namespace MonopoleFloer

/-- The fields which agree on the boundary of the blow-up. -/
private theorem coulombField_eq {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
    [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (x : Y) → TangentSpace (𝓡 3) x} {s : ℝ} {q : Field Y → Field Y} {w : Extended Y}
    (h : s = 1 ∨ (pairPoint e w.2).radius = 0) :
    coulombField he u s q w = coulombField he u 1 q w := by
  obtain rfl | h := h
  · rfl
  · simp [coulombField, blownGradient, h]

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
    Completion (FrameFields e.isFrame SpinorPair)}
  (h : IsCoulombFlow hT b lam J s q N)
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hq : ∀ ε, IsTame e.isFrame u (q ε)) {ε : P}
  (hN : ∀ c, IsCriticalPoint e.isFrame u (q ε) c → IsNondegenerate e.isFrame u (q ε) c)

omit [ConnectedSpace Y] [T2Space Y] in
include h hu0 in
/-- The radius of a path in Coulomb gauge. -/
theorem IsCoulombFlow.orderRadius_path {γ : ℝ → BlownUp Y} (hγ : ∀ t, IsConfiguration e.toFun (γ t))
    {θ : ℝ → Y → ℝ} {v : ℝ → FrameFields e.isFrame SpinorPair} (hv : IsCoulombPath u γ θ v) (n : ℕ)
    (t : ℝ) : orderRadius hT J n (hT.embed n (v t)) = (γ t).radius := by
  rw [orderRadius_embed hu0 h.exists_phase, hv.pairPoint_eq hn hu0 hγ]
  rfl

include h hu hu0 hq hN

/-- **Bounded solutions are trajectories**, if their radii are not negative. -/
theorem IsCoulombFlow.exists_isTrajectory
    {y : ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair)}
    (hy : IsSolution b lam (fun t => -N 1 ε (y t)) y) (h0 : ∀ t, J (y t) ≠ 0)
    (hr : ∀ t, 0 ≤ orderRadius hT J 3 (y t) ∧ (s = 1 ∨ orderRadius hT J 3 (y t) = 0)) :
    ∃ (γ : ℝ → BlownUp Y) (θ : ℝ → Y → ℝ) (v : ℝ → FrameFields e.isFrame SpinorPair),
      (∃ a b : CriticalClass e.isFrame u (q ε), IsTrajectory e.isFrame u (q ε) a b γ) ∧
      (s = 1 ∨ ∀ t, (γ t).radius = 0) ∧ IsCoulombGauge e.isFrame u γ θ ∧
        IsCoulombPath u γ θ v ∧ ∀ t, hT.embed 3 (v t) = y t := by
  obtain ⟨v, hv, hvy⟩ := h.exists_isSmoothLine hu hu0 (n := 1) y.continuous hy h0
  have hr' (t : ℝ) : orderRadius hT J 3 (y t) =
      (pairPoint e.toFun (extendedSection.symm ⇑(v t)).2).radius := by
    rw [← orderRadius_embed hu0 h.exists_phase (hT := hT) 3 (v t), ← hvy]
  simp only [hr'] at hr
  have hv' : IsSmoothLine (fun _ => coulombField e.isFrame u 1 (q ε)) univ v :=
    ⟨hv.isSmoothFamily, fun t y ht => by
      simpa only [coulombField_eq (hr t).2] using hv.hasDerivAt t y ht⟩
  obtain ⟨a, b, γ, θ, hγ, hθ, hγv⟩ := hv'.exists_isTrajectory hu hu0 (hT := hT) (hq ε) hN
    (fun t => (hr t).1) (C := ‖y‖) fun t => (congrArg norm (hvy t)).trans_le (y.norm_coe_le_norm t)
  refine ⟨γ, θ, v, ⟨a, b, hγ⟩, ?_, hθ, hγv, hvy⟩
  refine or_iff_not_imp_left.2 fun hs t => ?_
  have h1 := ((hr t).2.resolve_left hs)
  rwa [hγv.pairPoint_eq hn hu0 hγ.2.1 t] at h1

/-- **Solutions near a trajectory** are trajectories with the same ends. -/
theorem IsCoulombFlow.eventually_exists_isTrajectory {a a' : CriticalClass e.isFrame u (q ε)}
    {γ : ℝ → BlownUp Y} (hγ : IsTrajectory e.isFrame u (q ε) a a' γ)
    (hs : s = 1 ∨ ∀ t, (γ t).radius = 0) {θ : ℝ → Y → ℝ} (hθ : IsCoulombGauge e.isFrame u γ θ)
    {v : ℝ → FrameFields e.isFrame SpinorPair} (hv : IsCoulombPath u γ θ v) {X : Type*}
    {l : Filter X} [l.IsCountablyGenerated]
    {z : X → ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair)} (hz : ∀ᶠ x in l,
      IsSolution b lam (fun t => -N 1 ε (z x t)) (z x) ∧ ∀ t, J (z x t) ≠ 0 ∧
        0 ≤ orderRadius hT J 3 (z x t) ∧ (s = 1 ∨ orderRadius hT J 3 (z x t) = 0)) {α : X → ℝ → ℝ}
    (hα : ∀ r > 0, ∀ᶠ x in l, (∀ s t, |α x s - α x t| ≤ r * |s - t|) ∧
      ∀ t, ‖rotate J (α x t) (z x t) - hT.embed 3 (v t)‖ ≤ r) :
    ∀ᶠ x in l, ∃ (γ' : ℝ → BlownUp Y) (θ' : ℝ → Y → ℝ) (w : ℝ → FrameFields e.isFrame SpinorPair),
      (IsTrajectory e.isFrame u (q ε) a a' γ' ∧ (s = 1 ∨ ∀ t, (γ' t).radius = 0)) ∧
        IsCoulombGauge e.isFrame u γ' θ' ∧ IsCoulombPath u γ' θ' w ∧
          ∀ t, hT.embed 3 (w t) = z x t := by
  by_contra h0
  obtain ⟨φ, hφ, h1⟩ := exists_seq_forall_of_frequently ((not_eventually.1 h0).and_eventually hz)
  choose γ' θ' w h2 h3 h4 h5 h6 using fun i => h.exists_isTrajectory hu hu0 hq hN (h1 i).2.1
    (fun t => ((h1 i).2.2 t).1) fun t => ((h1 i).2.2 t).2
  have h7 := h.tendsToPath hu hu0 hq hγ hs hθ hv (w := w) (α := fun i => α (φ i)) (n := 1)
    (γ' := γ') (θ' := θ') (fun r hr => (hφ.eventually (hα r hr)).mono fun i hi => hi.1)
    (fun r hr => (hφ.eventually (hα r hr)).mono fun i hi t => by rw [h6]; exact hi.2 t)
    (.of_forall fun i => ⟨h2 i, h3 i, h4 i, h5 i⟩)
  obtain ⟨i, hi⟩ := (h7.eventually_isTrajectory hu hu0 (hq ε) hN hγ (.of_forall h2)).exists
  exact (h1 i).1 ⟨γ' i, θ' i, w i, ⟨hi, h3 i⟩, h4 i, h5 i, h6 i⟩

omit hN in
/-- **Gauge equivalent trajectories near a given one** have the same triples in Coulomb gauge, up to
rotations. -/
theorem IsCoulombFlow.eventually_exists_rotate_of_mem_gaugeOrbit
    {a a' : CriticalClass e.isFrame u (q ε)} {γ : ℝ → BlownUp Y}
    (hγ : IsTrajectory e.isFrame u (q ε) a a' γ) (hs : s = 1 ∨ ∀ t, (γ t).radius = 0)
    {θ : ℝ → Y → ℝ} (hθ : IsCoulombGauge e.isFrame u γ θ)
    {v : ℝ → FrameFields e.isFrame SpinorPair} (hv : IsCoulombPath u γ θ v) {X : Type*}
    {l : Filter X} [l.IsCountablyGenerated] {G : X → ℝ → BlownUp Y} {Θ : X → ℝ → Y → ℝ}
    {W : X → ℝ → FrameFields e.isFrame SpinorPair} (hG : ∀ᶠ x in l,
      (IsTrajectory e.isFrame u (q ε) a a' (G x) ∧ (s = 1 ∨ ∀ t, (G x t).radius = 0)) ∧
        IsCoulombGauge e.isFrame u (G x) (Θ x) ∧ IsCoulombPath u (G x) (Θ x) (W x))
    {α : X → ℝ → ℝ} (hα : ∀ r > 0, ∀ᶠ x in l, (∀ s t, |α x s - α x t| ≤ r * |s - t|) ∧
      ∀ t, ‖rotate J (α x t) (hT.embed 3 (W x t)) - hT.embed 3 (v t)‖ ≤ r) :
    ∀ᶠ p in l ×ˢ l, G p.1 ∈ gaugeOrbit (e := e.toFun) e.isFrame u (G p.2) →
      ∃ α, ∀ t, hT.embed 3 (W p.1 t) = rotate J α (hT.embed 3 (W p.2 t)) := by
  by_contra h0
  obtain ⟨p, hp, h1⟩ := exists_seq_forall_of_frequently
    ((not_eventually.1 h0).and_eventually (hG.prod_mk hG))
  simp only [Classical.not_imp] at h1
  choose g hg hgG using fun i => (h1 i).1.1
  have h2 {x : ℕ → X} (hx : Tendsto x atTop l) (m : ℕ) (r : ℝ) (hr : 0 < r) : ∀ᶠ i in atTop, ∃ α,
      ‖hT.embed m (W (x i) 0) - rotate J α (hT.embed m (v 0))‖ < r :=
    (h.eventually_norm_sub_rotate_lt hu hu0 hq hγ hs hθ hv (n := 1) (α := fun i => α (x i))
      (fun r hr => (hx.eventually (hα r hr)).mono fun i hi => hi.1)
      (fun r hr => (hx.eventually (hα r hr)).mono fun i hi => hi.2) ((hx.eventually hG).mono
        fun i hi => ⟨hi.2.1.isSmoothLine hu hu0 (hq ε) hi.1.1 hi.1.2 hi.2.2,
          hi.2.2.spinor_ne_zero hn hu0 hi.1.1.2.1⟩) m hr).mono fun i hi => ⟨_, hi 0⟩
  obtain ⟨i, β, hβ⟩ := (h.eventually_exists_rotate hu hu0 (fun i => (h1 i).2.2.1.1.2.1) hg hgG
    (fun i => (h1 i).2.2.2.1) (fun i => (h1 i).2.1.2.1) (fun i => (h1 i).2.2.2.2)
    (fun i => (h1 i).2.1.2.2) ((hγ.2.1 0).gauge hn (hv.mem_gaugeGroup 0) hu0) (hv.coe_eq 0)
    (h2 (tendsto_snd.comp hp)) (h2 (tendsto_fst.comp hp))).exists
  exact (h1 i).1.2 ⟨β, hβ 3⟩

omit hN in
/-- **Trajectories which converge** are solutions near the limit, up to gauge. -/
theorem IsCoulombFlow.eventually_exists_isSolution {a a' : CriticalClass e.isFrame u (q ε)}
    {γ : ℝ → BlownUp Y} (hγ : IsTrajectory e.isFrame u (q ε) a a' γ) {θ : ℝ → Y → ℝ}
    (hθ : IsCoulombGauge e.isFrame u γ θ) {v : ℝ → FrameFields e.isFrame SpinorPair}
    (hv : IsCoulombPath u γ θ v) {n : ℕ} {z₀ : ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair)}
    (hz₀ : ∀ t, hT.embed (n + 2) (v t) = z₀ t) {γ' : ℕ → ℝ → BlownUp Y}
    (hγ' : ∀ i, IsTrajectory e.isFrame u (q ε) a a' (γ' i) ∧ (s = 1 ∨ ∀ t, (γ' i t).radius = 0))
    (hlim : TendsToPath e.isFrame u γ' γ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ i in atTop, ∃ z : ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair),
      IsSolution b lam (fun t => -N n ε (z t)) z ∧ (∀ t, ∃ α, ‖rotate J α (z t) - z₀ t‖ ≤ r) ∧
        (∀ t, 0 ≤ orderRadius hT J (n + 2) (z t) ∧ (s = 1 ∨ orderRadius hT J (n + 2) (z t) = 0)) ∧
        ∀ (γ₁ : ℝ → BlownUp Y) θ₁ w α, IsTrajectory e.isFrame u (q ε) a a' γ₁ →
          IsCoulombPath u γ₁ θ₁ w → (∀ t, z t = rotate J α (hT.embed (n + 2) (w t))) →
            γ' i ∈ gaugeOrbit (e := e.toFun) e.isFrame u γ₁ := by
  have hJ := h.isCircleAction_phase hu0
  obtain ⟨g, θ', w, h1, h2⟩ := hlim.exists_isSmoothLine hu hu0 (hq ε) hγ h (fun _ => hq ε)
    (.of_forall fun i => ⟨⟨_, _, (hγ' i).1⟩, (hγ' i).2⟩) hθ hv
  filter_upwards [h1, h2 (n + 2) r hr] with i ⟨hg, hw, hws⟩ hi
  have h3 (t : ℝ) : ∃ α, ‖rotate J α (hT.embed (n + 2) (w i t)) - z₀ t‖ ≤ r := by
    obtain ⟨α, hα⟩ := hi t
    refine ⟨-α, ?_⟩
    rw [← hz₀, ← hJ.norm_rotate α, map_sub, hJ.rotate_rotate_neg]
    exact hα.le
  refine ⟨.ofNormedAddCommGroup (fun t => hT.embed (n + 2) (w i t))
    ((isJetScale_freeOperator hu hu0 hn hT).continuous_embed hws.isSmoothFamily (n + 2)) (‖z₀‖ + r)
    fun t => ?_, h.isSolution_of_isSmoothLine hu hu0 hws (hw.spinor_ne_zero hn hu0 fun t =>
      ((hγ' i).1.2.1 t).gauge hn hg hu0) n, h3, fun t => ?_, fun γ₁ θ₁ w₁ α h₁ hw₁ hα => ?_⟩
  · obtain ⟨α, hα⟩ := h3 t
    rw [← hJ.norm_rotate α]
    linarith [norm_le_norm_add_norm_sub (z₀ t) (rotate J α (hT.embed (n + 2) (w i t))),
      z₀.norm_coe_le_norm t, norm_sub_rev (z₀ t) (rotate J α (hT.embed (n + 2) (w i t)))]
  · have h4 := h.orderRadius_path hu0 (fun t => ((hγ' i).1.2.1 t).gauge hn hg hu0) hw (n + 2) t
    exact ⟨((hγ' i).1.2.1 t).2.1.trans_eq h4.symm, (hγ' i).2.imp_right fun h => h4.trans (h t)⟩
  · have h4 := mem_gaugeOrbit_of_embed hu hu0 h (hq ε) h₁ (hγ' i).1 (g₁ := fun _ => 1)
      (const_mem_gaugeGroup norm_one) hg (by simpa only [BlownUp.gauge_one] using hw₁) hw
      (n := n + 2) (τ := 0) (α := α) fun t => by rw [add_zero]; exact hα t
    simpa only [add_zero] using h4

/-- **Charts of the moduli space** near a trajectory: the parameters `C` of a chart of solutions
whose members are trajectories. -/
theorem IsCoulombFlow.exists_isOpenEmbedding_moduliSpace {a a' : CriticalClass e.isFrame u (q ε)}
    {S : Set (ℝ → BlownUp Y)} (hS : ∀ γ', γ' ∈ S ↔ IsTrajectory e.isFrame u (q ε) a a' γ' ∧
      (s = 1 ∨ ∀ t, (γ' t).radius = 0)) (γ : S) {θ : ℝ → Y → ℝ}
    (hθ : IsCoulombGauge e.isFrame u γ θ) {v : ℝ → FrameFields e.isFrame SpinorPair}
    (hv : IsCoulombPath u γ θ v) {K : Type*}
    [NormedAddCommGroup K] {ρ : ℝ} (hρ : 0 < ρ)
    {Z : K → ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair)}
    (hZ : IsRotationChart b lam J {x | J x ≠ 0} (N 1 ε) ρ Z)
    (hZ0 : ∀ t, Z 0 t = hT.embed 3 (v t)) {C : Set K} (hC : ∀ x ∈ ball 0 ρ, x ∈ C ↔
      ∀ t, 0 ≤ orderRadius hT J 3 (Z x t) ∧ (s = 1 ∨ orderRadius hT J 3 (Z x t) = 0)) :
    ∃ ρ' > 0, ∃ Φ : ↥(ball 0 ρ' ∩ C) → ModuliSpace e.isFrame u S,
      Topology.IsOpenEmbedding Φ ∧ ∀ x, x.1 = 0 → Φ x = .mk e.isFrame u γ := by
  obtain ⟨hγ, hγs⟩ := (hS γ).1 γ.2
  -- the members near the given one are trajectories
  obtain ⟨α₀, hα₀⟩ := hZ.exists_angles (mem_ball_self hρ)
  simp only [hZ0] at hα₀
  have h0 : ∀ᶠ x in 𝓝[C] 0, x ∈ ball 0 ρ ∧ x ∈ C :=
    (eventually_nhdsWithin_of_eventually_nhds (ball_mem_nhds 0 hρ)).and self_mem_nhdsWithin
  obtain ⟨ρ₁, hρ₁, h1⟩ := nhdsWithin_basis_ball.eventually_iff.1
    ((h.eventually_exists_isTrajectory hu hu0 hq hN hγ hγs hθ hv (l := 𝓝[C] 0) (z := Z)
      (h0.mono fun x hx => ⟨hZ.isSolution hx.1, fun t => ⟨hZ.mem hx.1 t, (hC x hx.1).1 hx.2 t⟩⟩)
        fun r hr => eventually_nhdsWithin_of_eventually_nhds (hα₀ r hr)).and h0)
  have : Nonempty (BlownUp Y) := ⟨γ.1 0⟩
  choose! G Θ W hG hΘ hW hWZ using fun x hx => (@h1 x hx).1
  -- no two of them are gauge equivalent
  obtain ⟨T, hT₁, h2⟩ := mem_prod_self_iff.1
    (h.eventually_exists_rotate_of_mem_gaugeOrbit hu hu0 hq hγ hγs hθ hv (l := 𝓝[C] 0)
      (eventually_of_mem (nhdsWithin_basis_ball.mem_of_mem hρ₁) fun x hx =>
        ⟨hG x hx, hΘ x hx, hW x hx⟩) (α := α₀) fun r hr =>
          ((eventually_nhdsWithin_of_eventually_nhds (hα₀ r hr)).and
            (nhdsWithin_basis_ball.mem_of_mem hρ₁)).mono fun x hx => by
              simpa only [hWZ x hx.2] using hx.1)
  obtain ⟨ρ₂, hρ₂, h3⟩ := nhdsWithin_basis_ball.mem_iff.1
    (inter_mem (nhdsWithin_basis_ball.mem_of_mem hρ₁) hT₁)
  refine ⟨ρ₂, hρ₂, fun x => .mk e.isFrame u ⟨G x, (hS _).2 (hG _ (h3 x.2).1)⟩,
    ModuliSpace.isOpenEmbedding_mk hu0 (fun x a ha => ?_) (fun x x' hx => ?_)
      fun x γ' hγ' W' hW' => ?_, fun x hx => (ModuliSpace.mk_eq_mk_iff hu0).2 ?_⟩
  · obtain ⟨α, hα⟩ := hZ.exists_angles (@h1 x (h3 x.2).1).2.1
    have h4 := (continuous_subtype_val.tendsto x).comp ha
    have hG' := hG _ (h3 x.2).1
    exact h.tendsToPath hu hu0 hq hG'.1 hG'.2 (hΘ _ (h3 x.2).1) (hW _ (h3 x.2).1)
      (w := fun i => W (a i)) (α := fun i => α (a i)) (n := 1) (θ' := fun i => Θ (a i))
      (fun r hr => (h4.eventually (hα r hr)).mono fun i hi => hi.1)
      (fun r hr => (h4.eventually (hα r hr)).mono fun i hi t => by
        rw [hWZ _ (h3 x.2).1, hWZ _ (h3 (a i).2).1]
        exact hi.2 t) (.of_forall fun i => ⟨⟨_, _, (hG _ (h3 (a i).2).1).1⟩,
          (hG _ (h3 (a i).2).1).2, hΘ _ (h3 (a i).2).1, hW _ (h3 (a i).2).1⟩)
  · obtain ⟨β, hβ⟩ := @h2 (x, x') ⟨(h3 x.2).2, (h3 x'.2).2⟩ hx
    simp only [hWZ _ (h3 (Subtype.prop _)).1] at hβ
    exact Subtype.ext (hZ.eq_of_rotate (@h1 x (h3 x.2).1).2.1 (@h1 x' (h3 x'.2).1).2.1 β hβ)
  · obtain ⟨V, hV, hVW⟩ := mem_nhds_subtype _ _ _ |>.1 hW'
    have h4 := (@h1 x (h3 x.2).1).2.1
    obtain ⟨r, hr, h5⟩ := hZ.exists_eq h4 _ (inter_mem hV (inter_mem (isOpen_ball.mem_nhds x.2.1)
      (isOpen_ball.mem_nhds h4)))
    obtain ⟨i, z, hz, hz', hzr, h6⟩ := (h.eventually_exists_isSolution hu hu0 hq
      (hG _ (h3 x.2).1).1 (hΘ _ (h3 x.2).1) (hW _ (h3 x.2).1) (hWZ _ (h3 x.2).1)
      (fun i => (hS _).1 (γ' i).2) hγ' hr).exists
    obtain ⟨x', ⟨hx', hx₁, hx₂⟩, β, hβ⟩ := h5 z hz hz'
    have hxC : x' ∈ C := (hC x' hx₂).2 fun t => by
      have h7 := hzr t
      rwa [hβ, h.orderRadius_rotate hu0] at h7
    have h7 := h3 ⟨hx₁, hxC⟩
    exact ⟨i, ⟨x', hx₁, hxC⟩, hVW hx', h6 _ _ _ β (hG _ h7.1).1 (hW _ h7.1) fun t => by
      rw [hWZ _ h7.1]
      exact hβ t⟩
  · have h4 := mem_gaugeOrbit_of_embed hu hu0 h (hq ε) hγ (hG _ (h3 x.2).1).1 (g₁ := fun _ => 1)
      (g₂ := fun _ => 1) (const_mem_gaugeGroup norm_one) (const_mem_gaugeGroup norm_one)
      (by simpa only [BlownUp.gauge_one] using hv)
      (by simpa only [BlownUp.gauge_one] using hW _ (h3 x.2).1) (n := 3) (τ := 0) (α := 0)
      fun t => by
        rw [hWZ _ (h3 x.2).1, hx, hZ0, add_zero, SemilinearFlow.rotate_zero,
          ContinuousLinearMap.id_apply]
    simpa only [add_zero] using h4

omit [ConnectedSpace Y] hN in
/-- **The solutions near a regular trajectory** are given by the bounded solutions of the linearised
equation. -/
theorem IsCoulombFlow.exists_isRotationChart {a a' : CriticalClass e.isFrame u (q ε)}
    {γ : ℝ → BlownUp Y} (hγ : IsTrajectory e.isFrame u (q ε) a a' γ)
    (hs : s = 1 ∨ ∀ t, (γ t).radius = 0) {θ : ℝ → Y → ℝ} (hθ : IsCoulombGauge e.isFrame u γ θ)
    {v : ℝ → FrameFields e.isFrame SpinorPair} (hv : IsCoulombPath u γ θ v)
    {y : ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair)} (hy : ∀ t, y t = hT.embed 3 (v t))
    {K : Submodule ℝ (ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair))} [FiniteDimensional ℝ K]
    (hK : ∀ w, w ∈ K ↔ IsLinearSolution b lam J (N 1 ε) y 0 w)
    (hKJ : ∀ w ∈ K, (∀ t, ∃ r : ℝ, w t = r • J (y t)) → w = 0)
    (hon : ∀ g : ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair),
      ∃ w : ℝ →ᵇ _, IsLinearSolution b lam J (N 1 ε) y g w)
    {f : (ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair)) → ℝ} {f' : _ →L[ℝ] ℝ}
    (hf : HasStrictFDerivAt f f' y)
    (hfJ : ∀ z : ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair), ∀ r > 0, ∃ s > 0,
      ∀ w : ℝ →ᵇ _, (∀ t, ∃ α, ‖rotate J α (w t) - z t‖ ≤ s) → ‖f w - f z‖ ≤ r) :
    ∃ ρ > 0, ∃ Z : K → ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair),
      IsRotationChart b lam J {x | J x ≠ 0} (N 1 ε) ρ Z ∧ Z 0 = y ∧
        ((∃ w : K, f' w ≠ 0) → ∀ a ∈ ball 0 ρ, f (Z a) = f y + f' a) := by
  have hsc := h.isScaleField ε
  obtain ⟨x, x', yy, hx, hyy⟩ := h.exists_isFlowLine_embed_ne_zero hu hu0 hq hγ hs hθ hv
  obtain rfl : yy 1 = y := by
    ext1 t
    rw [(hyy 1).1, hy]
  exact (hyy 1).2.exists_isRotationChart h.exists_finset (h.isCircleAction_phase hu0) hsc.isOpen
    (hsc.contDiffOn 1) (fun x hx => hx) (fun α x hx => ⟨h.apply_rotate_ne_zero hu0 α hx,
      (h.isCircleAction hu hu0 hq).2.1 1 ε α x hx⟩) (fun t => hy t ▸
        h.apply_embed_path_ne_zero hu0 hγ.2.1 hv 3 t) (hx 3).1 (hx 3).2 hK hKJ hon hf hfJ

end MonopoleFloer
