/-
The ends of trajectories that converge.
-/
import Canon.Lemmas.MonopoleFloer.Push.NearbyLines
import Canon.Lemmas.MonopoleFloer.Push.Paths

/-!
# The ends of trajectories that converge

If trajectories of perturbations converge on the blow-up, uniformly in the time, then the critical
points at their ends converge, too, for suitable representatives of their classes.

## Main result

* `MonopoleFloer.TendsToPath.exists_tendsToPair`
-/

open scoped Manifold ContDiff Topology
open Filter Manifold Set UniformSpace
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SeibergWitten (direction)
open SemilinearFlow (rotate)
open SpectralFlow (SolvableOperator)
open FurtherProofs FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

include hu hu0

/-- The limits of lines which are near one line, up to rotations, are near its limit. -/
private theorem exists_tendsToPair_of_tendsto {o : Manifold.Orientation (𝓡 3) Y}
    {e : OrientedFrame o} {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
    {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)}
    {J : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
      Completion (FrameFields e.isFrame SpinorPair)}
    {ι P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {b : HilbertBasis ι ℝ (Completion (FrameFields e.isFrame SpinorPair))} {lam : ι → ℝ} {s : ℝ}
    {Q : P → Field Y → Field Y}
    {N : ℕ → P → Completion (FrameFields e.isFrame SpinorPair) →
      Completion (FrameFields e.isFrame SpinorPair)} {q' : ℕ → Field Y → Field Y}
    (hq' : ∀ n, IsTame e.isFrame u (q' n)) {a' : ∀ n, CriticalClass e.isFrame u (q' n)}
    (h : IsCoulombFlow hT b lam J s Q N) {l : Filter ℝ} [l.NeBot] {c : BlownUp Y}
    (hc : IsConfiguration e.toFun c)
    {x : FrameFields e.isFrame SpinorPair} (hx : ⇑x = extendedSection (0, c.toPair))
    {v : ℝ → FrameFields e.isFrame SpinorPair}
    (hv : ∀ m, Tendsto (fun t => hT.embed m (v t)) l (𝓝 (hT.embed m x)))
    {v' : ℕ → ℝ → FrameFields e.isFrame SpinorPair}
    (hv' : ∀ᶠ n in atTop, ∃ (c' : BlownUp Y) (x' : FrameFields e.isFrame SpinorPair),
      (a' n).IsRepresentedBy e.isFrame u (q' n) c' ∧ ⇑x' = extendedSection (0, c'.toPair) ∧
        ∀ m, Tendsto (fun t => hT.embed m (v' n t)) l (𝓝 (hT.embed m x')))
    (hlim : ∀ m r, 0 < r → ∀ᶠ n in atTop, ∀ t, ∃ α,
      ‖hT.embed m (v' n t) - rotate J α (hT.embed m (v t))‖ < r) :
    ∃ c' : ℕ → BlownUp Y, TendsToPair e.toFun c' c ∧
      ∀ᶠ n in atTop, (a' n).IsRepresentedBy e.isFrame u (q' n) (c' n) := by
  have hj := isJetScale_freeOperator hu hu0 hn hT
  have hJ := h.isCircleAction_phase hu0
  have hp {c : BlownUp Y} (hc : IsConfiguration e.toFun c) {x : FrameFields e.isFrame SpinorPair}
      (hx : ⇑x = extendedSection (0, c.toPair)) :
      pairPoint e.toFun (extendedSection.symm ⇑x).2 = c := by
    rw [hx, LinearEquiv.symm_apply_apply, pairPoint_toPair hc]
  let X := {y : FrameFields e.isFrame SpinorPair //
    0 ≤ (pairPoint e.toFun (extendedSection.symm ⇑y).2).radius}
  have : Nonempty X := ⟨x, by rw [hp hc hx]; exact hc.2.1⟩
  obtain ⟨y, hy⟩ := exists_forall_eventually (A := fun m n (y : X) =>
    (a' n).IsRepresentedBy e.isFrame u (q' n) (pairPoint e.toFun (extendedSection.symm ⇑y.1).2) ∧
      ∀ j ≤ m, ‖hT.embed j y.1 - hT.embed j x‖ ≤ 1 / ((m : ℝ) + 1))
    (fun {m m' i x} hm hx => ⟨hx.1, fun j hj => (hx.2 j (hj.trans hm)).trans
      (one_div_le_one_div_of_le (by positivity) (by gcongr))⟩) fun m => by
    obtain ⟨C, hC, hC'⟩ := h.exists_norm_sub_rotate_le m
    have hr : 0 < 1 / ((m : ℝ) + 1) / C / 3 := by positivity
    filter_upwards [hv', hlim m _ hr] with n ⟨c', x', hc', hx', hl⟩ hn'
    obtain ⟨t, h1, h2⟩ := ((Metric.tendsto_nhds.1 (hl m) _ hr).and
      (Metric.tendsto_nhds.1 (hv m) _ hr)).exists
    obtain ⟨α, hα⟩ := hn' t
    have h3 : ‖hT.embed m x' - rotate J α (hT.embed m x)‖ ≤ 1 / ((m : ℝ) + 1) / C := by
      have h3 := norm_sub_le_norm_sub_add_norm_sub (hT.embed m x') (hT.embed m (v' n t))
        (rotate J α (hT.embed m x))
      have h4 := norm_sub_le_norm_sub_add_norm_sub (hT.embed m (v' n t))
        (rotate J α (hT.embed m (v t))) (rotate J α (hT.embed m x))
      rw [← map_sub, hJ.norm_rotate] at h4
      rw [dist_comm, dist_eq_norm] at h1
      rw [dist_eq_norm] at h2
      linarith
    have hg := const_mem_gaugeGroup (Y := Y) (Complex.norm_exp_ofReal_mul_I (-α))
    have h4 (j : ℕ) := rotate_embed hu0 h.exists_phase j (-α) x'
    have h5 : ⇑(turnFields hn hu0 hg x') = extendedSection
        (0, (c'.gauge e.isFrame u fun _ => Complex.exp ((-α : ℝ) * Complex.I)).toPair) := by
      rw [coe_turnFields, hx', LinearEquiv.symm_apply_apply, toPair_gauge, gaugeField_const]
    have h6 := hc'.gauge hu hu0 (hq' n) hg
    refine ⟨⟨turnFields hn hu0 hg x', ?_⟩, ?_, fun j hj => ?_⟩
    · rw [hp h6.1.1 h5]
      exact h6.1.1.2.1
    · rwa [hp h6.1.1 h5]
    · have h7 : ‖hT.embed j (turnFields hn hu0 hg x') - hT.embed j x‖ =
          ‖hT.embed j x' - rotate J α (hT.embed j x)‖ := by
        rw [← h4, ← hJ.norm_rotate α, map_sub, hJ.rotate_rotate_neg]
      rw [h7]
      exact (hC' _ _ α j hj).trans ((mul_le_mul_of_nonneg_left h3 hC.le).trans_eq
        (mul_div_cancel₀ _ hC.ne'))
  refine ⟨fun n => pairPoint e.toFun (extendedSection.symm ⇑(y n).1).2, ?_, (hy 0).mono
    fun n hn => hn.1⟩
  have h1 := tendsToPair_pairPoint hj (x := fun n => (y n).1) (z := x) (fun m => ?_)
    (fun n => (y n).2) (by rw [hp hc hx]; exact hc.2.1)
  · rwa [hp hc hx] at h1
  · refine Metric.tendsto_nhds.2 fun r hr => ?_
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hr
    filter_upwards [hy (max m k)] with n hn
    refine (dist_eq_norm _ _).trans_lt ((hn.2 m (le_max_left m k)).trans_lt (lt_of_le_of_lt ?_ hk))
    gcongr
    exact le_max_right m k

/-- **The ends of trajectories that converge** have representatives that converge. -/
theorem TendsToPath.exists_tendsToPair [ConnectedSpace Y]
    {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {q : Field Y → Field Y}
    (hq : IsTame he u q) {q' : ℕ → Field Y → Field Y} (hq' : ∀ n, IsTame he u (q' n))
    {a b : CriticalClass he u q} {γ : ℝ → BlownUp Y} (hγ : IsTrajectory he u q a b γ)
    {γ' : ℕ → ℝ → BlownUp Y} {a' b' : ∀ n, CriticalClass he u (q' n)}
    (hγ' : ∀ᶠ n in atTop, IsTrajectory he u (q' n) (a' n) (b' n) (γ' n))
    (h : TendsToPath he u γ' γ) :
    (∃ (c : ℕ → BlownUp Y) (c₀ : BlownUp Y), a.IsRepresentedBy he u q c₀ ∧
      TendsToPair e c c₀ ∧ ∀ᶠ n in atTop, (a' n).IsRepresentedBy he u (q' n) (c n) ∧
        Tendsto (fun t => (γ' n t).radius) atBot (𝓝 (c n).radius)) ∧
    ∃ (c : ℕ → BlownUp Y) (c₀ : BlownUp Y), b.IsRepresentedBy he u q c₀ ∧
      TendsToPair e c c₀ ∧ ∀ᶠ n in atTop, (b' n).IsRepresentedBy he u (q' n) (c n) ∧
        Tendsto (fun t => (γ' n t).radius) atTop (𝓝 (c n).radius) := by
  obtain ⟨o, e, rfl⟩ := PropertyP.exists_orientedFrame he
  have hn := SeibergWitten.contMDiff_direction e.isFrame u hu hu0
  have hT := solvableOperator_freeOperator (e := e) hu hu0 hn
  obtain ⟨Q, -⟩ := exists_tendsToPerturbation (e := e) hu hu0 ℝ q
  obtain ⟨ι, b, lam, J, N, hF⟩ := exists_isCoulombFlow hu hu0 (hT := hT) hq Q 1
  obtain ⟨g, -, θ, -, hg, hθ, -⟩ := id h
  have hδ := hγ.gauge hu hu0 hq hg
  have hlim : TendsToPath e.isFrame u γ' fun t => (γ t).gauge e.isFrame u g :=
    h.of_mem_gaugeOrbit hu0 ⟨_, inv_mem_gaugeGroup hg, funext fun t =>
      (gauge_inv_gauge hu0 hg (γ t)).symm⟩
  obtain ⟨v, c, c', x, x', hv, hc, hc', hx, hx', hl⟩ :=
    hθ.exists_isCoulombPath hu hu0 hq hδ (hT := hT)
  obtain ⟨g', θ', v', hv', hvlim⟩ := hlim.exists_isCoulombPath hu hu0 hF hq hδ
    (hγ'.mono fun n hn => ⟨hn.1, hn.2.1⟩) hθ hv
  have h1 : ∀ᶠ n in atTop, ∃ (c c' : BlownUp Y) (x x' : FrameFields e.isFrame SpinorPair),
      (a' n).IsRepresentedBy e.isFrame u (q' n) c ∧ (b' n).IsRepresentedBy e.isFrame u (q' n) c' ∧
      ⇑x = extendedSection (0, c.toPair) ∧ ⇑x' = extendedSection (0, c'.toPair) ∧
      ∀ m, Tendsto (fun t => hT.embed m (v' n t)) atBot (𝓝 (hT.embed m x)) ∧
        Tendsto (fun t => hT.embed m (v' n t)) atTop (𝓝 (hT.embed m x')) := by
    filter_upwards [hv', hγ'] with n h1 h2
    obtain ⟨w, c, c', x, x', hw, h3⟩ := h1.2.1.exists_isCoulombPath hu hu0 (hq' n)
      (h2.gauge hu hu0 (hq' n) h1.1) (hT := hT)
    obtain rfl : w = v' n := funext fun t =>
      FrameFields.ext' ((hw.coe_eq t).trans (h1.2.2.coe_eq t).symm)
    exact ⟨c, c', x, x', h3⟩
  constructor
  · obtain ⟨d, hd, hd'⟩ := exists_tendsToPair_of_tendsto hu hu0 hq' hF hc.1.1 hx
      (fun m => (hl m).1) (h1.mono fun n ⟨c, _, x, _, h1, _, h2, _, h3⟩ =>
        ⟨c, x, h1, h2, fun m => (h3 m).1⟩) hvlim
    refine ⟨d, c, hc, hd, ?_⟩
    filter_upwards [hd', hγ'] with n h1 h2
    obtain ⟨c, hc, h3⟩ := h2.2.2.2.1
    obtain ⟨g, -, rfl⟩ := h1.areGaugeEquivalent hu0 hc
    exact ⟨h1, h3.2.1⟩
  · obtain ⟨d, hd, hd'⟩ := exists_tendsToPair_of_tendsto hu hu0 hq' hF hc'.1.1 hx'
      (fun m => (hl m).2) (h1.mono fun n ⟨_, c, _, x, _, h1, _, h2, h3⟩ =>
        ⟨c, x, h1, h2, fun m => (h3 m).2⟩) hvlim
    refine ⟨d, c', hc', hd, ?_⟩
    filter_upwards [hd', hγ'] with n h1 h2
    obtain ⟨c, hc, h3⟩ := h2.2.2.2.2
    obtain ⟨g, -, rfl⟩ := h1.areGaugeEquivalent hu0 hc
    exact ⟨h1, h3.2.1⟩

end MonopoleFloer
