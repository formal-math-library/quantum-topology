/-
Trajectories of perturbations with hills near a given one.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.RadialFlow
import Canon.Lemmas.MonopoleFloer.Limits.Windows
import Canon.Lemmas.MonopoleFloer.Push.CrossingTrajectories
import Canon.Lemmas.MonopoleFloer.Push.HillLines
import Canon.Lemmas.MonopoleFloer.Push.Paths
import Canon.Lemmas.MonopoleFloer.Push.ReplacedEquations
import Canon.Lemmas.MonopoleFloer.Push.TrajectoryGauges

/-!
# Trajectories near hills

The equation of a trajectory in Coulomb gauge is replaced by those of perturbations with small hills
at the boundary.  This holds for trajectories off the boundary and, on the inner slope, for those in
the boundary.

## Main results

* `MonopoleFloer.TendsToPerturbation.exists_isRadialFlow`: the equations near hills.
* `MonopoleFloer.isReplacedAlong_self`: the constant sequence.
* `MonopoleFloer.TendsToPerturbation.isReplacedAlong`: trajectories off the boundary.
* `MonopoleFloer.TendsToPerturbation.isReplacedAlong_of_radius_eq_zero`: trajectories in the
  boundary.
* `MonopoleFloer.TendsToPerturbation.exists_tendsToPath_const`: trajectories across the top.
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction
open Filter Metric Set Manifold UniformSpace
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction contMDiff_direction)
open SemilinearFlow (IsFlowLine IsRadialFlow hillTerm innerTerm)
open FurtherProofs
open FurtherProofs.MonopoleKnot hiding IsFlowLine

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) {q : Field Y → Field Y}

include hu hu0

section Flow

variable {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o} (hq : IsTame e.isFrame u q)
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)}

include hq

/-- **The equations near hills.**  The flow of the family `Q` on the blow-up has a radius, and the
perturbations `q' i` add the term of a hill. -/
theorem TendsToPerturbation.exists_isRadialFlow {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {Q : TameFamily e.isFrame u E} {k : ℝ → ℝ} {ε : ℕ → E} {δ : ℕ → ℝ}
    {q' : ℕ → Field Y → Field Y} (h : TendsToPerturbation Q k q ε δ q') :
    ∃ (ι : Type) (b : HilbertBasis ι ℝ (Completion (FrameFields e.isFrame SpinorPair)))
      (lam : ι → ℝ) (J : _) (N : ℕ → E → _) (Λ : ℕ → E → _),
      (∀ n, IsRadialFlow b lam J {x | J x ≠ 0} (N n) (Λ n) (orderRadius hT J (n + 2))
        (orderSpinor hT J (n + 2))) ∧
      IsCoulombFlow hT b lam J 1 (fun _ : ℝ => q) (fun n _ => N n 0) ∧
      IsCoulombFlow hT b lam J 0 (fun _ : ℝ => q) (fun n _ =>
        innerTerm (N n) (Λ n) (orderRadius hT J (n + 2)) (orderSpinor hT J (n + 2)) 0) ∧
      (∀ i, IsCoulombFlow hT b lam J 1 (fun _ : ℝ => q' i) fun n _ =>
        hillTerm (N n) (orderRadius hT J (n + 2)) (orderSpinor hT J (n + 2)) k (ε i, δ i)) ∧
      ∀ n (v : FrameFields e.isFrame SpinorPair), (extendedSection.symm ⇑v).2.2 ≠ 0 →
        Λ n 0 (hT.embed (n + 2) v) =
          rate e.isFrame u q (pairPoint e.toFun (extendedSection.symm ⇑v).2) := by
  obtain ⟨ι, b, lam, J, N, hF⟩ := exists_isCoulombFlow hu hu0 (hT := hT) hq Q 1
  obtain ⟨Λ, hΛ, hG, hr⟩ := hF.exists_isRadialFlow hu hu0 hq Q
  have h0 : q + Q.map 0 = q := by rw [map_zero, add_zero]
  have h1 := hF.const ℝ 0
  have h2 := hG.const ℝ 0
  simp only [h0] at h1 h2
  refine ⟨ι, b, lam, J, N, Λ, hΛ, h1, h2, fun i => ?_, fun n v hv => by rw [hr n 0 v hv, h0]⟩
  have h3 := (hF.add_radialTerm hu hu0 (fun ε => isTame_add hu hu0 hq (Q.isTame ε))
    (κ := fun x => k (x / δ i ^ 2)) (h.contDiff.comp (contDiff_id.div_const _))).const ℝ (ε i)
  rw [← h.eq_add i] at h3
  exact h3

/-- The lines of triples of a trajectory in all orders, with their limits. -/
private theorem exists_lines {ι : Type} {b : HilbertBasis ι ℝ (Completion _)} {lam : ι → ℝ} {J : _}
    {s : ℝ} {N : ℕ → _} (h : IsCoulombFlow hT b lam J s (fun _ : ℝ => q) fun n _ => N n)
    {a a' : CriticalClass e.isFrame u q} {γ : ℝ → BlownUp Y}
    (hγ : IsTrajectory e.isFrame u q a a' γ) (hs : s = 1 ∨ ∀ t, (γ t).radius = 0) :
    ∃ (θ : ℝ → Y → ℝ) (v : ℝ → FrameFields e.isFrame SpinorPair)
      (x x' : FrameFields e.isFrame SpinorPair) (y : ℕ → ℝ →ᵇ Completion _),
      IsCoulombGauge e.isFrame u γ θ ∧ IsCoulombPath u γ θ v ∧
      (extendedSection.symm ⇑x).2.2 ≠ 0 ∧ (extendedSection.symm ⇑x').2.2 ≠ 0 ∧
      a.IsRepresentedBy e.isFrame u q (pairPoint e.toFun (extendedSection.symm ⇑x).2) ∧
      a'.IsRepresentedBy e.isFrame u q (pairPoint e.toFun (extendedSection.symm ⇑x').2) ∧
      ∀ n, (∀ t, y n t = hT.embed (n + 2) (v t)) ∧
        IsFlowLine b lam (N n) (hT.embed (n + 2) x) (hT.embed (n + 2) x') (y n) := by
  obtain ⟨θ, hθ⟩ := hγ.exists_isCoulombGauge hu hu0
  obtain ⟨v, -, -, -, -, hv, -⟩ := hθ.exists_isCoulombPath hu hu0 hq hγ (hT := hT)
  obtain ⟨c, c', x, x', y, hc, hc', hx, hx', hy⟩ :=
    h.exists_isFlowLine_embed (ε := 0) hu hu0 hq hγ hs hθ hv
  have h0 {c : BlownUp Y} (hc : IsConfiguration e.toFun c) {x : FrameFields e.isFrame SpinorPair}
      (hx : ⇑x = extendedSection (0, c.toPair)) : (extendedSection.symm ⇑x).2.2 ≠ 0 ∧
        pairPoint e.toFun (extendedSection.symm ⇑x).2 = c := by
    rw [hx, LinearEquiv.symm_apply_apply]
    exact ⟨smul_ne_zero (by linarith [hc.2.1]) (spinor_ne_zero hc), pairPoint_toPair hc⟩
  obtain ⟨h1, h2⟩ := h0 hc.1.1 hx
  obtain ⟨h3, h4⟩ := h0 hc'.1.1 hx'
  exact ⟨θ, v, x, x', y, hθ, hv, h1, h3, h2.symm ▸ hc, h4.symm ▸ hc', hy⟩

end Flow

variable {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} (hq : IsTame he u q)

include hq

/-- **The constant sequence.** -/
theorem isReplacedAlong_self {a a' : CriticalClass he u q} {γ : ℝ → BlownUp Y}
    (hγ : IsTrajectory he u q a a' γ) {s : ℝ} {T : Set (ℝ → Tangent Y)}
    (hs : s = 1 ∧ T = univ ∨ s = 0 ∧ (∀ t, (γ t).radius = 0) ∧ T = boundaryVariations) :
    IsReplacedAlong e u s q T γ (fun _ => q) fun _ _ => True := by
  obtain ⟨o, e, rfl⟩ := PropertyP.exists_orientedFrame he
  have hn := contMDiff_direction e.isFrame u hu hu0
  have hT := solvableOperator_freeOperator (e := e) hu hu0 hn
  obtain ⟨Q, -⟩ := exists_tendsToPerturbation (e := e) hu hu0 ℝ q
  obtain ⟨ι, b, lam, J, N, hF⟩ := exists_isCoulombFlow hu hu0 (hT := hT) hq Q s
  have h := hF.const ℝ 0
  rw [map_zero, add_zero] at h
  obtain ⟨θ, v, x, x', y, hθ, hv, hx, hx', -, -, hy⟩ :=
    exists_lines hu hu0 hq h hγ (hs.imp And.left fun h => h.2.1)
  refine ⟨o, e, rfl, hn, hT, ι, b, lam, J, s, _, fun n _ => N n 0, θ, v, x, x', y, h, hs,
    fun _ => h, hθ, hv, hx, hx', hy, fun n => ?_⟩
  have hsc := h.isScaleField 0
  exact IsFlowLine.exists_replacesTerm hsc.isOpen (N := fun _ : ℝ => N n 0)
    ((hsc.contDiffOn n).comp contDiffOn_snd fun _ hp => hp.2) (hy n).2 (fun t => by
      rw [(hy n).1]
      exact h.apply_embed_path_ne_zero hu0 hγ.2.1 hv (n + 2) t)
    ((h.apply_embed_eq_zero_iff hu0 (n + 2) x).not.2 hx)
    ((h.apply_embed_eq_zero_iff hu0 (n + 2) x').not.2 hx') (ε := fun _ => 0) tendsto_const_nhds

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {Q : TameFamily he u E} {k : ℝ → ℝ} {ε : ℕ → E} {δ : ℕ → ℝ} {q' : ℕ → Field Y → Field Y}
  (h : TendsToPerturbation Q k q ε δ q') {C K : ℝ} (hk : IsHillProfile k C K)
  {a b' : CriticalClass he u q} {γ : ℝ → BlownUp Y} (hγ : IsTrajectory he u q a b' γ)

include h hk hγ

/-- **Trajectories off the boundary** near small hills.  The limits on the boundary are replaced by
others on the two slopes. -/
theorem TendsToPerturbation.isReplacedAlong (h0 : ∀ t, 0 < (γ t).radius)
    (ha : ∀ c, a.IsRepresentedBy he u q c → c.radius = 0 → -rate he u q c ∈ Ioo 0 K)
    (hb : ∀ c, b'.IsRepresentedBy he u q c → c.radius = 0 →
      -rate he u q c ∈ Ioo (-C) 0) :
    IsReplacedAlong e u 1 q univ γ q' (fun _ _ => True) ∧
    IsReplacedAlong e u 1 q univ γ q' fun i ρ => (∀ t, 0 < ρ t) ∧
      ((∃ c, a.IsRepresentedBy he u q c ∧ c.radius = 0) →
        ∀ᶠ t in atBot, ρ t ^ 2 / δ i ^ 2 ∈ Ioo (1 / 2) 1) ∧
      ((∃ c, b'.IsRepresentedBy he u q c ∧ c.radius = 0) →
        ∀ᶠ t in atTop, ρ t ^ 2 / δ i ^ 2 ∈ Ioo (1 / 4) (1 / 2)) := by
  obtain ⟨o, e, rfl⟩ := PropertyP.exists_orientedFrame he
  have hn := contMDiff_direction e.isFrame u hu hu0
  have hT := solvableOperator_freeOperator (e := e) hu hu0 hn
  obtain ⟨ι, b, lam, J, N, Λ, hΛ, hF, -, hW, hr⟩ := h.exists_isRadialFlow hu hu0 hq (hT := hT)
  obtain ⟨θ, v, x, x', y, hθ, hv, hx, hx', hxa, hxb, hy⟩ := exists_lines hu hu0 hq hF hγ (.inl rfl)
  have hrad (n : ℕ) (v : FrameFields he SpinorPair) :=
    orderRadius_embed hu0 hF.exists_phase (hT := hT) (n + 2) v
  have key (n : ℕ) := (hΛ n).exists_replacesTerm hk (hy n).2 (fun t => by
      rw [(hy n).1]
      exact hF.apply_embed_path_ne_zero hu0 hγ.2.1 hv (n + 2) t)
    ((hF.apply_embed_eq_zero_iff hu0 (n + 2) x).not.2 hx)
    ((hF.apply_embed_eq_zero_iff hu0 (n + 2) x').not.2 hx') (fun t => by
      rw [(hy n).1, hrad, hv.pairPoint_eq hn hu0 hγ.2.1]
      exact h0 t)
    (by
      rw [hrad, hr n x hx]
      exact hxa.1.1.2.1.lt_or_eq.imp_right fun h => ⟨h.symm, ha _ hxa h.symm⟩)
    (by
      rw [hrad, hr n x' hx']
      exact hxb.1.1.2.1.lt_or_eq.imp_right fun h => ⟨h.symm, hb _ hxb h.symm⟩)
  have hl : Tendsto (fun i => (ε i, δ i)) atTop (𝓝 0 ×ˢ 𝓝[>] 0) :=
    h.tendsto_parameter.prodMk (tendsto_nhdsWithin_iff.2 ⟨h.tendsto_radius, .of_forall h.pos⟩)
  refine ⟨⟨o, e, rfl, hn, hT, ι, b, lam, J, 1, _, _, θ, v, x, x', y, hF, .inl ⟨rfl, rfl⟩, hW, hθ,
    hv, hx, hx', hy, fun n => ?_⟩, o, e, rfl, hn, hT, ι, b, lam, J, 1, _, _, θ, v, x, x', y, hF,
      .inl ⟨rfl, rfl⟩, hW, hθ, hv, hx, hx', hy, fun n => ?_⟩
  · obtain ⟨r, M, h1, -⟩ := key n
    exact ⟨r, _, h1.comp hl⟩
  · obtain ⟨r, M, h1, h2⟩ := key n
    refine ⟨r, fun i => M (ε i, δ i), ?_⟩
    have h3 := (h1.comp hl).and (Q' := fun i z => (∀ t, 0 < orderRadius hT J (n + 2) (z t)) ∧
      ((∃ c, a.IsRepresentedBy he u q c ∧ c.radius = 0) → ∀ᶠ t in atBot,
        orderRadius hT J (n + 2) (z t) ^ 2 / δ i ^ 2 ∈ Ioo (1 / 2) 1) ∧
      ((∃ c, b'.IsRepresentedBy he u q c ∧ c.radius = 0) → ∀ᶠ t in atTop,
        orderRadius hT J (n + 2) (z t) ^ 2 / δ i ^ 2 ∈ Ioo (1 / 4) (1 / 2)))
      ((hl.eventually h2).mono fun i hi z hz g hg hs _ => ?_)
    · simpa only [true_and] using h3
    · obtain ⟨h4, h5, h6⟩ := hi z hz g hg hs
      refine ⟨h4, fun ⟨c, hc, h7⟩ => h5 ?_, fun ⟨c, hc, h7⟩ => h6 ?_⟩
      · rw [hrad, (hc.rate_eq hu hu0 hq hxa).1, h7]
      · rw [hrad, (hc.rate_eq hu hu0 hq hxb).1, h7]

/-- **Trajectories in the boundary** near small hills are replaced by others on the inner slope. -/
theorem TendsToPerturbation.isReplacedAlong_of_radius_eq_zero (h0 : ∀ t, (γ t).radius = 0)
    (hr : ∀ t, -rate he u q (γ t) ∈ Ioo (-C) K) (hab : ∀ c, a.IsRepresentedBy he u q c ∨
      b'.IsRepresentedBy he u q c → -rate he u q c ∈ Ioo (-C) K) :
    IsReplacedAlong e u 1 q boundaryVariations γ q' fun i ρ =>
      ∀ t, 0 < ρ t ∧ ρ t ^ 2 / δ i ^ 2 ∈ Ioo (1 / 4) (1 / 2) := by
  obtain ⟨o, e, rfl⟩ := PropertyP.exists_orientedFrame he
  have hn := contMDiff_direction e.isFrame u hu hu0
  have hT := solvableOperator_freeOperator (e := e) hu hu0 hn
  obtain ⟨ι, b, lam, J, N, Λ, hΛ, -, hF, hW, hrate⟩ := h.exists_isRadialFlow hu hu0 hq (hT := hT)
  obtain ⟨θ, v, x, x', y, hθ, hv, hx, hx', hxa, hxb, hy⟩ := exists_lines hu hu0 hq hF hγ (.inr h0)
  refine ⟨o, e, rfl, hn, hT, ι, b, lam, J, 0, _, _, θ, v, x, x', y, hF, .inr ⟨rfl, h0, rfl⟩, hW, hθ,
    hv, hx, hx', hy, fun n => ?_⟩
  obtain ⟨r, M, h1⟩ := (hΛ n).exists_replacesTerm_of_eq_zero hk (hy n).2 (fun t => by
      rw [(hy n).1]
      exact hF.apply_embed_path_ne_zero hu0 hγ.2.1 hv (n + 2) t)
    ((hF.apply_embed_eq_zero_iff hu0 (n + 2) x).not.2 hx)
    ((hF.apply_embed_eq_zero_iff hu0 (n + 2) x').not.2 hx')
    (fun t => by
      rw [(hy n).1, hrate n _ (hv.spinor_ne_zero hn hu0 hγ.2.1 t), hv.pairPoint_eq hn hu0 hγ.2.1,
        rate_gauge hu hu0 hq (hv.mem_gaugeGroup t) (hγ.2.1 t).1]
      exact hr t)
    (by
      rw [hrate n x hx]
      exact hab _ (.inl hxa))
    (by
      rw [hrate n x' hx']
      exact hab _ (.inr hxb))
  exact ⟨r, _, h1.comp (h.tendsto_parameter.prodMk
    (tendsto_nhdsWithin_iff.2 ⟨h.tendsto_radius, .of_forall h.pos⟩))⟩

omit hγ in
/-- **Trajectories across the top** of small hills tend to a critical point on the boundary.  They
exist, and they are unique up to translations. -/
theorem TendsToPerturbation.exists_tendsToPath_const (hC : 0 ≤ C)
    (hq' : ∀ i, IsTame he u (q' i))
    (hN : ∀ c, a.IsRepresentedBy he u q c → IsNondegenerate he u q c)
    (hc' : ∀ i c, IsCriticalPoint he u (q' i) c → IsNondegenerate he u (q' i) c)
    {c : BlownUp Y} (hc : a.IsRepresentedBy he u q c) (h0 : c.radius = 0)
    (hr : -rate he u q c ∈ Ioo 0 K) :
    (∃ γ' : ℕ → ℝ → BlownUp Y, TendsToPath he u γ' (fun _ => c) ∧ ∀ᶠ i in atTop,
      (∀ᶠ t in atBot, (γ' i t).radius ^ 2 / δ i ^ 2 ∈ Ioo (1 / 2) 1) ∧
      (∀ᶠ t in atTop, (γ' i t).radius ^ 2 / δ i ^ 2 ∈ Ioo (1 / 4) (1 / 2)) ∧
        ∃ a b : CriticalClass he u (q' i), IsTrajectory he u (q' i) a b (γ' i)) ∧
    ∀ {γ' : Fin 2 → ℕ → ℝ → BlownUp Y}, (∀ j, TendsToPath he u (γ' j) fun _ => c) →
      (∀ j, ∀ᶠ i in atTop, (∃ a b : CriticalClass he u (q' i),
        IsTrajectory he u (q' i) a b (γ' j i)) ∧ (∀ t, 0 < (γ' j i t).radius) ∧
          ∃ t, (γ' j i t).radius ^ 2 / δ i ^ 2 = 1 / 2) →
      ∀ᶠ i in atTop, γ' 1 i ∈ unparametrisedOrbit (e := e) he u (γ' 0 i) := by
  obtain ⟨o, e, rfl⟩ := PropertyP.exists_orientedFrame he
  have hn := contMDiff_direction e.isFrame u hu hu0
  have hT := solvableOperator_freeOperator (e := e) hu hu0 hn
  obtain ⟨ι, b, lam, J, N, Λ, hΛ, -, hF, hW, hrate⟩ := h.exists_isRadialFlow hu hu0 hq (hT := hT)
  obtain ⟨g, hg, hd, hθ⟩ := hc.exists_isCoulombGauge hu hu0 hq
  obtain ⟨x, hx⟩ : ∃ x : FrameFields he SpinorPair,
      ⇑x = extendedSection (0, (c.gauge he u g).toPair) :=
    ⟨pairSection e hd.1.1.isSmoothField_toPair, rfl⟩
  have hx0 : (extendedSection.symm ⇑x).2.2 ≠ 0 ∧
      pairPoint e.toFun (extendedSection.symm ⇑x).2 = c.gauge he u g := by
    rw [hx, LinearEquiv.symm_apply_apply]
    exact ⟨smul_ne_zero (by linarith [hd.1.1.2.1]) (spinor_ne_zero hd.1.1), pairPoint_toPair hd.1.1⟩
  have key (n : ℕ) := (hΛ n).exists_replacesTerm_const hk hC (x := hT.embed (n + 2) x)
    ((hF.apply_embed_eq_zero_iff hu0 (n + 2) x).not.2 hx0.1) (by
      rw [hrate n x hx0.1, hx0.2, rate_gauge hu hu0 hq hg hc.1.1.1]
      exact hr)
  have hl : Tendsto (fun i => (ε i, δ i)) atTop (𝓝 0 ×ˢ 𝓝[>] 0) :=
    h.tendsto_parameter.prodMk (tendsto_nhdsWithin_iff.2 ⟨h.tendsto_radius, .of_forall h.pos⟩)
  have hlim {γ' : ℕ → ℝ → BlownUp Y} : TendsToPath he u γ' (fun _ => c) ↔
      TendsToPath he u γ' fun _ => c.gauge he u g :=
    ⟨fun h => h.of_mem_gaugeOrbit hu0 ⟨_, inv_mem_gaugeGroup hg,
      funext fun _ => (gauge_inv_gauge hu0 hg c).symm⟩,
      fun h => h.of_mem_gaugeOrbit hu0 ⟨g, hg, rfl⟩⟩
  constructor
  · obtain ⟨γ', h1, h2⟩ := exists_tendsToPath_of_const (ε := (0 : ℝ)) hF hu hu0 (fun _ => hq) hq' hd
      hN (.inr ⟨rfl, h0⟩) hθ hx hW hc' (R := fun i ρ => ((∀ t, 0 < ρ t) ∧
        ρ 0 ^ 2 / δ i ^ 2 = 1 / 2) ∧ (∀ᶠ t in atBot, ρ t ^ 2 / δ i ^ 2 ∈ Ioo (1 / 2) 1) ∧
          ∀ᶠ t in atTop, ρ t ^ 2 / δ i ^ 2 ∈ Ioo (1 / 4) (1 / 2)) (fun i ρ h t => (h.1.1 t).le)
      fun n => by
        obtain ⟨r, M, h1, h2⟩ := key n
        exact ⟨r, _, (h1.comp hl).and ((hl.eventually h2).mono fun i hi z hz g hg hs h3 =>
          hi z hz g hg hs (h3.1 0) h3.2)⟩
    exact ⟨γ', hlim.2 h1, h2.mono fun i hi => ⟨hi.1.2.1, hi.1.2.2, hi.2⟩⟩
  · intro γ' h1 h2
    obtain ⟨r, M, h3, -⟩ := key 0
    exact eventually_mem_unparametrisedOrbit_of_const (ε := (0 : ℝ)) hF hu hu0 (fun _ => hq) hq' hd
      hN (.inr ⟨rfl, h0⟩) hθ hx hW (R := fun i ρ => (∀ t, 0 < ρ t) ∧ ρ 0 ^ 2 / δ i ^ 2 = 1 / 2)
      (h3.comp hl) (fun j => hlim.1 (h1 j))
      (fun j => (h2 j).mono fun i hi => ⟨hi.1, .inl rfl⟩)
      fun j => (h2 j).mono fun i ⟨_, h4, τ, h5⟩ =>
        ⟨τ, fun t => h4 _, by simpa only [zero_add] using h5⟩

end MonopoleFloer
