/-
Countably many families of points through all trajectories of regular data.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.FlowLineCharts
import Canon.Lemmas.Analysis.SemilinearFlow.RestPoint
import Canon.Lemmas.MonopoleFloer.BlownUp.ChartPoints
import Canon.Lemmas.MonopoleFloer.BlownUp.CoulombPath
import Canon.Lemmas.MonopoleFloer.BlownUp.DetectedFlow
import Canon.Lemmas.MonopoleFloer.BlownUp.FlowExists
import Canon.Lemmas.MonopoleFloer.BlownUp.Hyperbolic
import Canon.Lemmas.MonopoleFloer.BlownUp.RegularTrajectory
import Canon.Lemmas.MonopoleFloer.BlownUp.Unobstructed
import Canon.Lemmas.MonopoleFloer.Reducible.Nondegenerate
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.ZeroTame

/-!
# Families of points through the trajectories

For regular data countably many smooth families of points of the blow-up meet every trajectory, up
to a gauge transformation, and the derivatives of a family at a trajectory are decaying solutions of
the linearised flow.  The families are charts of the spaces of flow lines of two semilinear flows:
one on the blow-up, and one on its boundary.

## Main results

* `MonopoleFloer.IsCoulombFlow.exists_isLinearSolution_of_isRegularWithin`: along a regular
  trajectory the linearised equation is onto.
* `MonopoleFloer.exists_pointFamilies`: the families of points.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology BoundedContinuousFunction
open Set Manifold MeasureTheory UniformSpace Filter
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction contMDiff_direction)
open SemilinearFlow (IsHyperbolicAt IsFlowLine IsLinearSolution rotate)
open FurtherProofs.InstantonKnot (IsDiagonal)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

section Flow

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {q : Field Y → Field Y} (hq : IsTame e.isFrame u q)

include hu hu0

/-- There is a family of perturbations which vanish. -/
theorem exists_tameFamily_zero (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∃ Q : TameFamily e.isFrame u E, Q.map = 0 := by
  have h0 : IsTame e.isFrame u 0 := by
    obtain rfl := BorelSpace.measurable_eq (α := Y)
    exact FramedSlice.isTame_zero (Y := ⟨Y, e.toFun, e.isFrame⟩) hu hu0
  refine ⟨⟨0, fun _ => h0, fun k z hz => ⟨0, fun ε => ?_⟩⟩, rfl⟩
  have h := pathNormNat_smul e.isFrame k hz 0
  rw [abs_zero, zero_mul, zero_smul] at h
  rw [zero_mul]
  exact h.le

include hq

variable {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)} {ι : Type*}
  {b : HilbertBasis ι ℝ (Completion (FrameFields e.isFrame SpinorPair))} {lam : ι → ℝ}
  {J : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
    Completion (FrameFields e.isFrame SpinorPair)} {s : ℝ}
  {N : ℕ → (Fin 0 → ℝ) → Completion (FrameFields e.isFrame SpinorPair) →
    Completion (FrameFields e.isFrame SpinorPair)}
  (h : IsCoulombFlow hT b lam J s (fun _ => q) N)

include h in
/-- **The linearised equation along a regular trajectory** is onto. -/
theorem IsCoulombFlow.exists_isLinearSolution_of_isRegularWithin
    {a a' : CriticalClass e.isFrame u q} {γ : ℝ → BlownUp Y}
    (hγ : IsTrajectory e.isFrame u q a a' γ) {T : Set (ℝ → Tangent Y)}
    (hs : s = 1 ∧ T = univ ∨ s = 0 ∧ (∀ t, (γ t).radius = 0) ∧ T = boundaryVariations)
    (hr : IsRegularWithin e.isFrame u q T γ)
    {θ : ℝ → Y → ℝ} {v : ℝ → FrameFields e.isFrame SpinorPair} (hv : IsCoulombPath u γ θ v)
    {x x' : Completion (FrameFields e.isFrame SpinorPair)}
    (hy : IsFlowLine b lam (N 0 0) x x' fun t => hT.embed 2 (v t))
    (hx : IsHyperbolicAt b lam J (N 0 0) x) (hx' : IsHyperbolicAt b lam J (N 0 0) x')
    (f : ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair)) :
    ∃ w : ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair),
      IsLinearSolution b lam J (N 0 0) (fun t => hT.embed 2 (v t)) f w := by
  obtain ⟨Q, hQ⟩ := exists_tameFamily_zero (e := e) hu hu0 (Fin 0 → ℝ)
  have hqQ (ε : Fin 0 → ℝ) : q + Q.map ε = q := by rw [hQ, LinearMap.zero_apply, add_zero]
  have hd {T : Set (ℝ → Tangent Y)} (hT : T = univ ∨ T = boundaryVariations)
      (hr : IsRegularWithin e.isFrame u q T γ) : Q.DetectsWithin T q γ := fun κ hκ _ =>
    hκ.eq_zero_of_isRegularWithin hu hu0 hγ hT hr
  obtain ⟨p, w, hw⟩ := IsCoulombFlow.exists_isLinearSolution hu hu0 hq (Q := Q) (ε := 0)
    (by simpa only [hqQ] using h) (by rw [hqQ]; exact ⟨a, a', hγ⟩) hv hy hx hx' (by
      rw [hqQ]
      rcases hs with ⟨h1, rfl⟩ | ⟨h1, h2, rfl⟩
      exacts [.inl ⟨h1, hd (.inl rfl) hr⟩, .inr ⟨h1, h2, hd (.inr rfl) hr⟩]) f
  refine ⟨w, ?_⟩
  simpa only [Subsingleton.elim p 0, map_zero, sub_zero] using hw

include h in
/-- **The charts of the flow lines** as families of points of the blow-up, for the trajectories off
the boundary (`s = 1`) and for those in the boundary (`s = 0`). -/
theorem IsCoulombFlow.exists_pointFamilies (ha : IsAdmissiblePerturbation e.isFrame u q)
    {T : Set (ℝ → Tangent Y)} (hT' : s = 1 ∧ T = univ ∨ s = 0 ∧ T = boundaryVariations) :
    ∃ S : Set (Σ k, (Fin k → ℝ) → BlownUp Y), S.Countable ∧
      (∀ F ∈ S, IsSmoothPointFamily F.2 ∧ ∀ w, IsConfiguration e.toFun (F.2 w)) ∧
      ∀ (a a' : CriticalClass e.isFrame u q) γ, IsTrajectory e.isFrame u q a a' γ →
        (s = 1 ∧ (∀ t, 0 < (γ t).radius) ∨ s = 0 ∧ ∀ t, (γ t).radius = 0) →
        ∃ F ∈ S, ∃ g ∈ gaugeGroup Y, ∃ w, IsPointFamilyAt e.isFrame u q T F.2 w
          fun t => (γ t).gauge e.isFrame u g := by
  have hJ := h.isCircleAction_phase hu0
  obtain ⟨ρ, c, hc, hρ, hρc⟩ := h.exists_inner_inclusion
  have hcore := hasSmoothCore_freeOperator hu hu0 hn hT
  have hU : IsOpen {x | J x ≠ 0} := isOpen_ne_fun J.continuous continuous_const
  have hV : IsOpen {x | s < ‖J (hT.inclusion (hT.inclusion x))‖} :=
    isOpen_lt continuous_const (by fun_prop)
  have hJR (n : ℕ) (x : Completion (FrameFields e.isFrame SpinorPair))
      (hx : J ((hT.inclusion ^ n) x) ≠ 0) : J x ≠ 0 := fun h0 => hx (by
    rw [phase_inclusion_pow h.exists_phase, h0, map_zero])
  have hN (n : ℕ) : ContDiffOn ℝ ∞ (N n 0) {x | (hT.inclusion ^ n) x ∈ {x | J x ≠ 0}} :=
    fun x hx => (h.contDiffAt n 0 (hJR n x hx)).contDiffWithinAt
  have hNR (n : ℕ) (x : Completion (FrameFields e.isFrame SpinorPair))
      (hx : (hT.inclusion ^ n) (hT.inclusion x) ∈ {x | J x ≠ 0}) :
      hT.inclusion (N (n + 1) 0 x) = N n 0 (hT.inclusion x) :=
    h.inclusion_apply n 0 (hJR (n + 1) x (by rw [pow_succ]; exact hx))
  have hNJ (θ : ℝ) (x : Completion (FrameFields e.isFrame SpinorPair)) (hx : x ∈ {x | J x ≠ 0}) :
      rotate J θ x ∈ {x | J x ≠ 0} ∧ N 0 0 (rotate J θ x) = rotate J θ (N 0 0 x) := by
    refine ⟨fun h0 => hx (norm_eq_zero.1 ?_), h.apply_rotate hu0 hu (fun _ => hq) 0 0 θ hx⟩
    rw [← hJ.norm_rotate θ, hJ.rotate_comm, h0, norm_zero]
  obtain ⟨S, hS, hSZ, hSy⟩ := SemilinearFlow.exists_countable_charts h.exists_finset hJ hρ hc hρc hU
    hV hN hNR hNJ
  choose z hz hzs using fun Z : S => exists_embed_eq_of_lifts hcore (hSZ Z Z.2).1 2
  have hz0 (Z : S) (w : Fin Z.1.1 → ℝ) : (extendedSection.symm ⇑(z Z w)).2.2 ≠ 0 := fun h0 => by
    obtain ⟨x, -, x', -, y, -, hyU, hy⟩ := ((hSZ Z Z.2).2 w).2
    refine hyU 0 ?_
    rw [hy, ← hz, h.apply_embed_eq_zero_iff hu0, h0]
  have hemb (v : FrameFields e.isFrame SpinorPair) :
      ‖J (hT.inclusion (hT.inclusion (hT.embed 2 v)))‖ =
        √(∫ y, ‖(extendedSection.symm ⇑v).2.2 y‖ ^ 2 ∂frameVolume e.toFun) := by
    rw [hT.inclusion_embed 1, hT.inclusion_embed 0, norm_phase hu0 h.exists_phase]
  refine ⟨range fun Z : S =>
    ⟨Z.1.1, fun w => scaledPoint e.toFun s (extendedSection.symm ⇑(z Z w)).2⟩, ?_, ?_,
      fun a a' γ hγ hr => ?_⟩
  · have := hS.to_subtype
    exact countable_range _
  · rintro _ ⟨Z, rfl⟩
    have h1 := extendedValue.symm.contDiff.contMDiff.comp
      (contMDiff_of_contDiff_embed (isJetScale_freeOperator hu hu0 hn hT) hcore (hzs Z))
    refine ⟨isSmoothPointFamily_scaledPoint e.isFrame
      ⟨(contDiff_fst.comp contDiff_snd).contMDiff.comp h1,
        (contDiff_snd.comp contDiff_snd).contMDiff.comp h1⟩ (hz0 Z) s,
      fun w => isConfiguration_scaledPoint e.isFrame (isSmoothExtended_symm (z Z w).contMDiff).2
        (hz0 Z w) ?_⟩
    have h2 : s < ‖J (hT.inclusion (hT.inclusion (Z.1.2 w)))‖ := ((hSZ Z Z.2).2 w).1
    rw [← hz, hemb] at h2
    rcases hT' with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · rw [one_mul]
      exact (sub_pos.2 h2).le
    · rw [zero_mul]
  · obtain ⟨θ, v, c, c', x, x', hv, hac, hac', hx, hx', hy⟩ := h.exists_isFlowLine hu hu0
      (fun _ => hq) (ε := 0) hγ (hr.imp And.left And.right)
    have hs : s = 1 ∧ T = univ ∨ s = 0 ∧ (∀ t, (γ t).radius = 0) ∧ T = boundaryVariations := by
      rcases hr with ⟨h1, -⟩ | ⟨h1, h2⟩
      · exact hT'.imp_right fun h3 => absurd (h1.symm.trans h3.1) one_ne_zero
      · exact hT'.imp (fun h3 => absurd (h3.1.symm.trans h1) one_ne_zero) fun h3 => ⟨h1, h2, h3.2⟩
    have hreg : IsRegularWithin e.isFrame u q T γ := by
      refine ha.isRegularWithin hu hu0 hq hγ ?_
      rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact .inl ⟨h2, hT'.resolve_right (fun h3 => absurd (h1.symm.trans h3.1) one_ne_zero) |>.2⟩
      · exact .inr ⟨h2, hT'.resolve_left (fun h3 => absurd (h3.1.symm.trans h1) one_ne_zero) |>.2⟩
    have hxU {c : BlownUp Y} (hc : IsConfiguration e.toFun c) {x : FrameFields e.isFrame SpinorPair}
        (hx : ⇑x = extendedSection (0, c.toPair)) : J (hT.embed 2 x) ≠ 0 := fun h0 => by
      rw [h.apply_embed_eq_zero_iff hu0, hx, LinearEquiv.symm_apply_apply] at h0
      exact smul_ne_zero (by linarith [hc.2.1]) (spinor_ne_zero hc) h0
    have hyp {l : Filter ℝ} [l.NeBot] {a : CriticalClass e.isFrame u q} {c c₀ : BlownUp Y}
        {x : FrameFields e.isFrame SpinorPair} (hc : a.IsRepresentedBy e.isFrame u q c)
        (hc₀ : a.IsRepresentedBy e.isFrame u q c₀) (hl : TendsToPoint e.toFun l γ c₀)
        (hx : ⇑x = extendedSection (0, c.toPair))
        (hd : IsDiagonal b lam (hT.embed 2 x) (-N 0 0 (hT.embed 2 x))) :
        IsHyperbolicAt b lam J (N 0 0) (hT.embed 2 x) :=
      h.isHyperbolicAt hu hu0 (fun _ => hq) (ha.1 c hc.1) (hs.imp And.left fun h1 => ⟨h1.1,
        (hc₀.rate_eq hu hu0 hq hc).1.trans (tendsto_nhds_unique hl.2.1 (by simp [h1.2.1]))⟩) hx hd
    obtain ⟨c₀, hc₀, hl⟩ := hγ.2.2.2.1
    obtain ⟨c₁, hc₁, hl'⟩ := hγ.2.2.2.2
    have h1 := hxU hac.1.1 hx
    have h2 := hxU hac'.1.1 hx'
    have h3 := hyp hac hc₀ hl hx (hy.isDiagonal_left (h.contDiffAt 0 0 h1).continuousAt)
    have h4 := hyp hac' hc₁ hl' hx' (hy.isDiagonal_right (h.contDiffAt 0 0 h2).continuousAt)
    have h5 : s < ‖J (hT.inclusion (hT.inclusion (hT.embed 2 (v 0))))‖ := by
      have h5 := congrArg BlownUp.radius (hv.pairPoint_eq hn hu0 hγ.2.1 0)
      rw [hemb, ← sub_lt_sub_iff_right 1]
      refine lt_of_lt_of_eq ?_ h5.symm
      rcases hr with ⟨rfl, hr⟩ | ⟨rfl, hr⟩
      · exact (sub_self (1 : ℝ)).trans_lt (hr 0)
      · simp [BlownUp.gauge, hr]
    obtain ⟨Z, hZS, w, θ₁, hZ, hd⟩ := hSy _ h1 _ h2 _ hy (fun t h0 =>
      hv.spinor_ne_zero hn hu0 hγ.2.1 t ((h.apply_embed_eq_zero_iff hu0 2 (v t)).1 h0)) h5 h3 h4
        fun f => h.exists_isLinearSolution_of_isRegularWithin hu hu0 hq hγ hs hreg hv hy h3 h4 f
    refine ⟨_, ⟨⟨Z, hZS⟩, rfl⟩, _, ?_, w, h.isPointFamilyAt hu0 hu (fun _ => hq) hγ hs hv hy h3 h4
      (hzs ⟨Z, hZS⟩) (hz0 ⟨Z, hZS⟩) ((hz _ _).trans hZ) fun w => ?_⟩
    · exact mul_mem_gaugeGroup (hv.mem_gaugeGroup 0)
        (const_mem_gaugeGroup (Complex.norm_exp_ofReal_mul_I θ₁))
    · obtain ⟨p, l, l', h6, h7, h8, h9, h10⟩ := hd w
      exact ⟨p, _, _, h6, h7, h8, h9, by rw [h10, ← funext (hz ⟨Z, hZS⟩)]⟩

end Flow

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}

/-- **Countably many families of points** meet all trajectories of regular data, up to gauge
transformations. -/
theorem exists_pointFamilies
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
    (ha : IsAdmissiblePerturbation he u q) :
    ∃ T : Set (Σ k, (Fin k → ℝ) → BlownUp Y), T.Countable ∧
      (∀ F ∈ T, IsSmoothPointFamily F.2 ∧ ∀ s, IsConfiguration e (F.2 s)) ∧
      ∀ (a b : CriticalClass he u q) γ, IsTrajectory he u q a b γ →
        ∃ F ∈ T, ∃ g ∈ gaugeGroup Y, ∃ s,
          ((∀ t, 0 < (γ t).radius) → IsPointFamilyAt he u q univ F.2 s
            fun t => (γ t).gauge (e := e) he u g) ∧
          ((∀ t, (γ t).radius = 0) → IsPointFamilyAt he u q boundaryVariations F.2 s
            fun t => (γ t).gauge (e := e) he u g) := by
  obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
  have hn := contMDiff_direction e.isFrame u hu hu0
  obtain ⟨Q, hQ⟩ := exists_tameFamily_zero (e := e) hu hu0 (Fin 0 → ℝ)
  have hqQ : (fun ε => q + Q.map ε) = fun _ => q := by
    funext ε
    rw [hQ, LinearMap.zero_apply, add_zero]
  have hflow (s : ℝ) := exists_isCoulombFlow (hn := hn)
    (hT := solvableOperator_freeOperator (e := e) hu hu0 hn) hu hu0 hq Q s
  rw [hqQ] at hflow
  obtain ⟨ι, b, lam, J, N, h⟩ := hflow 1
  obtain ⟨ι', b', lam', J', N', h'⟩ := hflow 0
  obtain ⟨S, hS, hSF, hSγ⟩ := h.exists_pointFamilies hu hu0 hq ha (.inl ⟨rfl, rfl⟩)
  obtain ⟨S', hS', hSF', hSγ'⟩ := h'.exists_pointFamilies hu hu0 hq ha (.inr ⟨rfl, rfl⟩)
  refine ⟨S ∪ S', hS.union hS', fun F hF => hF.elim (hSF F) (hSF' F), fun a a' γ hγ => ?_⟩
  rcases (hγ.2.1 0).2.1.eq_or_lt with h0 | h0
  · have hr (t : ℝ) : (γ t).radius = 0 := ((hγ.2.1 t).2.1.eq_or_lt.resolve_right fun h1 =>
      (hγ.radius_pos hu hu0 hq h1 0).ne h0).symm
    obtain ⟨F, hF, g, hg, w, hw⟩ := hSγ' a a' γ hγ (.inr ⟨rfl, hr⟩)
    exact ⟨F, .inr hF, g, hg, w, fun h1 => absurd h0 (h1 0).ne, fun _ => hw⟩
  · have hr := hγ.radius_pos hu hu0 hq h0
    obtain ⟨F, hF, g, hg, w, hw⟩ := hSγ a a' γ hγ (.inl ⟨rfl, hr⟩)
    exact ⟨F, .inl hF, g, hg, w, fun _ => hw, fun h1 => absurd (h1 0) h0.ne'⟩

end MonopoleFloer
