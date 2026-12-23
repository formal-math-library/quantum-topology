/-
Charts of the moduli spaces by families of trajectories.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.FamilyVelocity
import Canon.Lemmas.Analysis.SemilinearFlow.LineCharts
import Canon.Lemmas.MonopoleFloer.Limits.ConvergingPaths
import Canon.Lemmas.MonopoleFloer.PathSections.LineFamilies
import Canon.Lemmas.MonopoleFloer.PathSections.LineVariations
import Canon.Lemmas.MonopoleFloer.PathSections.NearbySolutions

/-!
# Charts by families of trajectories

Near a trajectory of regular data the moduli space is a manifold.  Its charts are families of
trajectories in temporal gauge which are smooth in the parameters, the time and the point together,
and whose derivatives are the decaying solutions of the linearised equation.

## Main definitions and results

* `MonopoleFloer.IsTrajectoryChart he u q a b T F`: the family `F` is a chart.
* `MonopoleFloer.IsTrajectory.exists_isTrajectoryChart`: **charts** near all trajectories.
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction
open Filter Set Manifold
open UniformSpace (Completion)
open FarTopology.InstantonClosed (FrameFields contMDiff_slice)
open FarTopology.InstantonClosed.Cylinder (IsBddSmooth IsSolution inclusion_pow_embed_self)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction contMDiff_direction)
open SemilinearFlow (rotate)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]

/-- The family `F` of trajectories from `a` to `b` is a *chart* of the space of all trajectories off
the boundary (`T` consists of all variations), or of the reducible ones (`T` consists of those
tangent to the boundary).  Its derivatives are exactly the decaying solutions in `T` of the
linearised equation, up to gauge, and all trajectories near `F 0` belong to it, up to gauge. -/
structure IsTrajectoryChart {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (x : Y) → TangentSpace (𝓡 3) x) (q : Field Y → Field Y) (a b : CriticalClass he u q)
    (T : Set (ℝ → Tangent Y)) {k : ℕ} (F : (Fin k → ℝ) → ℝ → BlownUp Y) : Prop where
  isSmoothPathFamily : IsSmoothPathFamily F
  isTrajectory (s : Fin k → ℝ) : IsTrajectory he u q a b (F s)
  radius (s : Fin k → ℝ) : T = univ ∧ (∀ t, 0 < (F s t).radius) ∨
    T = boundaryVariations ∧ ∀ t, (F s t).radius = 0
  familyVelocity_mem (s v : Fin k → ℝ) : familyVelocity F s v ∈ decayingSolutions he u q T (F s)
  existsUnique (s : Fin k → ℝ) {w : ℝ → Tangent Y} : w ∈ decayingSolutions he u q T (F s) →
    ∃! v, w - familyVelocity F s v ∈ gaugePaths he u (F s)
  eventually_mem_gaugeOrbit {W : Set (Fin k → ℝ)} (hW : W ∈ 𝓝 0) {γ : ℕ → ℝ → BlownUp Y} :
    (∀ i, IsTrajectory he u q a b (γ i) ∧ (T = univ ∨ ∀ t, (γ i t).radius = 0)) →
      TendsToPath he u γ (F 0) → ∀ᶠ i in atTop, ∃ s ∈ W, γ i ∈ gaugeOrbit he u (F s)

variable [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]

section Flow

variable {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

include hu hu0

/-- **A path with the triples of a trajectory in Coulomb gauge** is in Coulomb gauge. -/
theorem IsCoulombGauge.of_isCoulombPath {q : Field Y → Field Y} {a b : CriticalClass e.isFrame u q}
    {γ γ' : ℝ → BlownUp Y} (hγ : IsTrajectory e.isFrame u q a b γ) {θ θ' : ℝ → Y → ℝ}
    {v : ℝ → FrameFields e.isFrame SpinorPair} (hv : IsCoulombPath u γ θ v)
    (hθ' : IsCoulombGauge e.isFrame u γ' θ') (hv' : IsCoulombPath u γ' θ' v)
    (hb : ∃ C, ∀ t, ‖v t‖ ≤ C) : IsCoulombGauge e.isFrame u γ θ := by
  have h1 (t : ℝ) := extendedSection.injective ((hv.coe_eq t).symm.trans (hv'.coe_eq t))
  have hd (y : Y) : deriv (fun s => θ s y) = deriv fun s => θ' s y := funext fun t =>
    neg_injective (congrFun (congrArg Prod.fst (h1 t)) y)
  have hf {γ : ℝ → BlownUp Y} {θ : ℝ → Y → ℝ} (hv : IsCoulombPath u γ θ v) (t : ℝ) :
      ((γ t).gauge e.isFrame u fun y => Complex.exp (θ t y * Complex.I)).toPair.1 =
        fun y k => (γ t).form y k - 2 * frameDeriv e.toFun k (θ t) y :=
    gaugeField_exp_fst (he := e.isFrame) (u := u) (contMDiff_slice hv.contMDiff t)
      ((γ t).form, (γ t).spinor)
  refine hv.isCoulombGauge hu hu0 hγ hb (fun t => ?_) fun t y => ?_
  · simp only [hd]
    exact hθ'.integral_deriv t
  · rw [iteratedDeriv_succ', hd, ← iteratedDeriv_succ', hθ'.iteratedDeriv_two, ← hf hv, ← hf hv']
    exact congrArg (fun f => orbitAdjoint e.isFrame u 0 (f, 0) y)
      (congrArg (fun v : Extended Y => v.2.1) (h1 t)).symm

variable {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)}
  {J : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
    Completion (FrameFields e.isFrame SpinorPair)}
  {ι : Type*} {b : HilbertBasis ι ℝ (Completion (FrameFields e.isFrame SpinorPair))} {lam : ι → ℝ}
  {s : ℝ} {q : Field Y → Field Y}
  {N : ℕ → ℝ → Completion (FrameFields e.isFrame SpinorPair) →
    Completion (FrameFields e.isFrame SpinorPair)}

/-- **Charts by families of trajectories**, near a trajectory off the boundary (`s = 1`) or in the
boundary (`s = 0`) of the blow-up. -/
theorem IsCoulombFlow.exists_isTrajectoryChart (h : IsCoulombFlow hT b lam J s (fun _ => q) N)
    (hq : IsTame e.isFrame u q) (ha : IsAdmissiblePerturbation e.isFrame u q)
    (hrad : ∀ z : ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair),
      IsSolution b lam (fun t => -N 1 0 (z t)) z → (∀ t, J (z t) ≠ 0) → ∀ t,
        (∃ c > 0, orderRadius hT J 3 (z t) = c * orderRadius hT J 3 (z 0)) ∧
          (s = 1 ∨ orderRadius hT J 3 (z t) = 0))
    {a a' : CriticalClass e.isFrame u q} {γ : ℝ → BlownUp Y}
    (hγ : IsTrajectory e.isFrame u q a a' γ) {T : Set (ℝ → Tangent Y)}
    (hs : s = 1 ∧ T = univ ∧ (∀ t, 0 < (γ t).radius) ∨
      s = 0 ∧ T = boundaryVariations ∧ ∀ t, (γ t).radius = 0) :
    ∃ (k : ℕ) (F : (Fin k → ℝ) → ℝ → BlownUp Y),
      IsTrajectoryChart e.isFrame u q a a' T F ∧ F 0 = γ := by
  have hJ := h.isCircleAction_phase hu0
  obtain ⟨ρ, c, hc, hρ, hρc⟩ := h.exists_inner_inclusion
  have hcore := hasSmoothCore_freeOperator hu hu0 hn hT
  have hsc := h.isScaleField 0
  have hN (c) (hc : IsCriticalPoint e.isFrame u q c) : IsNondegenerate e.isFrame u q c := ha.1 c hc
  have hac (c) (hc : a.IsRepresentedBy e.isFrame u q c ∨ a'.IsRepresentedBy e.isFrame u q c) :
      IsNondegenerate e.isFrame u q c := hN c (hc.elim (fun h => h.1) fun h => h.1)
  have hsr : s = 1 ∧ (∀ t, 0 < (γ t).radius) ∨ s = 0 ∧ ∀ t, (γ t).radius = 0 :=
    hs.imp (fun h => ⟨h.1, h.2.2⟩) fun h => ⟨h.1, h.2.2⟩
  have hreg : IsRegularWithin e.isFrame u q T γ := ha.isRegularWithin hu hu0 hq hγ
    (hs.imp (fun h => ⟨h.2.2, h.2.1⟩) fun h => ⟨h.2.2, h.2.1⟩)
  obtain ⟨θ, hθ⟩ := hγ.exists_isCoulombGauge hu hu0
  obtain ⟨v, -, -, -, -, hv, -⟩ := hθ.exists_isCoulombPath hu hu0 hq hγ (hT := hT)
  obtain ⟨-, -, -, x, x', -, -, -, -, hl, hx, hx'⟩ := h.exists_isFlowLine_of_isCoulombGauge hu hu0
    (fun _ => hq) (ε := 0) hac hγ (hsr.imp And.left id) hθ hv
  have hyU := h.apply_embed_path_ne_zero hu0 hγ.2.1 hv 2
  have hJR (n : ℕ) (x : Completion (FrameFields e.isFrame SpinorPair))
      (hx : J ((hT.inclusion ^ n) x) ≠ 0) : J x ≠ 0 := fun h0 => hx (by
    rw [phase_inclusion_pow h.exists_phase, h0, map_zero])
  have hNc (n : ℕ) : ContDiffOn ℝ ∞ (N n 0) {x | (hT.inclusion ^ n) x ∈ {x | J x ≠ 0}} :=
    fun x hx => (h.contDiffAt n 0 (hJR n x hx)).contDiffWithinAt
  have hNR (n : ℕ) (x : Completion (FrameFields e.isFrame SpinorPair))
      (hx : (hT.inclusion ^ n) (hT.inclusion x) ∈ {x | J x ≠ 0}) :
      hT.inclusion (N (n + 1) 0 x) = N n 0 (hT.inclusion x) :=
    h.inclusion_apply n 0 (hJR (n + 1) x (by rw [pow_succ]; exact hx))
  have hNJ (α : ℝ) (x : Completion (FrameFields e.isFrame SpinorPair)) (hx : x ∈ {x | J x ≠ 0}) :
      rotate J α x ∈ {x | J x ≠ 0} ∧ N 0 0 (rotate J α x) = rotate J α (N 0 0 x) :=
    ⟨h.apply_rotate_ne_zero hu0 α hx, h.apply_rotate hu0 hu (fun _ => hq) 0 0 α hx⟩
  have hyj (j : ℕ) : IsBddSmooth j fun t => hT.embed 2 (v t) := by
    obtain ⟨-, -, -, -, -, -, -, -, h1⟩ := hsc.isFlowLine hl hyU hx.2.1 hx'.2.1 0
    exact h1 j
  have hon := h.exists_isLinearSolution_embed hu hu0 (fun _ => hq) hγ
    (hs.imp (fun h => ⟨h.1, h.2.1⟩) fun h => ⟨h.1, h.2.2, h.2.1⟩) hv hl hx hx' hreg 0
  obtain ⟨_, _, z, -, hz⟩ := h.exists_isFlowLine_embed_ne_zero hu hu0 (fun _ => hq) (ε := 0) hγ
    (hsr.imp And.left And.right) hθ hv
  obtain ⟨y, hy⟩ : ∃ y : ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair),
      ∀ t, y t = hT.embed 2 (v t) := ⟨z 0, (hz 0).1⟩
  have hy' : ⇑y = fun t => hT.embed 2 (v t) := funext hy
  obtain ⟨r, hr, hnear⟩ := h.exists_forall_isTrajectory hu hu0 (fun _ => hq) hN hrad hγ hsr hθ hv
  obtain ⟨k, Z, hZ0, hZ, hZs, hZW⟩ := SemilinearFlow.IsFlowLine.exists_lineChart h.exists_finset hJ
    hρ hc hρc (U := {x | J x ≠ 0}) hsc.isOpen (N := fun n => N n 0) hNc hNR hNJ (fun x hx => hx)
    (y := y) (by rw [hy']; exact hl) (by rw [hy']; exact hyj) (fun t => by rw [hy]; exact hyU t)
    hx.2.1 hx'.2.1 hx hx' (by rw [hy']; exact hon) hr
  choose γ' θ' w hγ' hγr hθ' hw hwZ using fun x => hnear (Z x) (hZs x).1 (hZs x).2.1
    (by simpa only [hy] using (hZs x).2.2.1)
  have hws : ContMDiff (𝓘(ℝ, (Fin k → ℝ) × ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞
      fun p : ((Fin k → ℝ) × ℝ) × Y => w p.1.1 p.1.2 p.2 := by
    let E := Fin.consEquivL ℝ fun _ : Fin (k + 1) => ℝ
    obtain ⟨z, hz, hzs⟩ := exists_embed_eq_of_lifts hcore
      (Z := fun p : Fin (k + 1) → ℝ => Z (E.symm p).2 (E.symm p).1) (fun n => by
        obtain ⟨Z', h1, h2⟩ := hZ n
        exact ⟨fun p => Z' ((E.symm p).2, (E.symm p).1), h1.comp
          (E.symm.contDiff.snd.prodMk E.symm.contDiff.fst), fun p => h2 _ _⟩) 2
    refine ((contMDiff_of_contDiff_embed (isJetScale_freeOperator hu hu0 hn hT) hcore hzs).comp
      (f := fun p : ((Fin k → ℝ) × ℝ) × Y => (E (p.1.2, p.1.1), p.2)) ?_).congr fun p => ?_
    · exact (E.contDiff.comp (contDiff_snd.prodMk contDiff_fst)).contMDiff.comp
        contMDiff_fst |>.prodMk contMDiff_snd
    · refine congrArg (fun v : FrameFields e.isFrame SpinorPair => v p.2)
        (hT.embed_injective 2 ((hwZ _ _).trans (Eq.trans ?_ (hz _).symm)))
      simp only [ContinuousLinearEquiv.symm_apply_apply]
  have hZc : ContDiff ℝ ∞ fun p : (Fin k → ℝ) × ℝ => Z p.1 p.2 := by
    obtain ⟨Z', h1, h2⟩ := hZ 0
    rwa [← show Z' = fun p => Z p.1 p.2 from funext fun p => h2 _ _]
  have hline (x : Fin k → ℝ) : IsSmoothLine (fun _ => coulombField e.isFrame u 1 q) univ (w x) :=
    (hθ' x).isSmoothLine hu hu0 hq (hγ' x) (.inl rfl) (hw x)
  have h0 (x : Fin k → ℝ) (t : ℝ) :
      0 ≤ (pairPoint e.toFun (extendedSection.symm ⇑(w x t)).2).radius := by
    rw [(hw x).pairPoint_eq hn hu0 (hγ' x).2.1]
    exact ((hγ' x).2.1 t).2.1
  obtain ⟨F, Θ, hF, hFΘ, hFv⟩ := exists_isSmoothPathFamily_of_isSmoothLine hu hu0 h.exists_phase hq
    hws hline h0 (contMDiff_slice hθ.contMDiff 0)
  choose g hg hFg using fun x => (hFΘ x).2.1.exists_eq_gauge hn hu0 (hw x)
    (hFΘ x).2.2.isConfiguration (hγ' x).2.1
  have hFt (x : Fin k → ℝ) : IsTrajectory e.isFrame u q a a' (F x) := by
    rw [hFg]
    exact (hγ' x).gauge hu hu0 hq (hg x)
  have hFr (x : Fin k → ℝ) : s = 1 ∧ T = univ ∧ (∀ t, 0 < (F x t).radius) ∨
      s = 0 ∧ T = boundaryVariations ∧ ∀ t, (F x t).radius = 0 := by
    have h1 (t : ℝ) : (F x t).radius = (γ' x t).radius := by
      rw [hFg]
      rfl
    simp only [h1]
    rcases hs with h | h
    · exact .inl ⟨h.1, h.2.1, ((hγr x).resolve_right fun h2 =>
        one_ne_zero (h.1.symm.trans h2.1)).2⟩
    · exact .inr ⟨h.1, h.2.1, ((hγr x).resolve_left fun h2 =>
        one_ne_zero (h2.1.symm.trans h.1)).2⟩
  have hFθ (x : Fin k → ℝ) : IsCoulombGauge e.isFrame u (F x) (Θ x) :=
    .of_isCoulombPath hu hu0 (hFt x) (hFΘ x).2.1 (hθ' x) (hw x)
      ⟨‖hT.inclusion ^ 2‖ * ‖Z x‖, fun t => by
        rw [← Completion.norm_coe, ← inclusion_pow_embed_self hT 2, hwZ]
        exact (hT.inclusion ^ 2).le_opNorm_of_le ((Z x).norm_coe_le_norm t)⟩
  have hF0 : F 0 = γ := by
    obtain rfl : v = w 0 := funext fun t => hT.embed_injective 2 (by rw [hwZ, hZ0, hy])
    exact funext fun t => ((hFΘ 0).2.1.eq_gauge hn hu0 hv (hFt 0).2.1 hγ.2.1 t).trans (by
      simp [(hFΘ 0).1, BlownUp.gauge_one])
  have key (x : Fin k → ℝ) := h.existsUnique_mem_gaugePaths hu hu0 (fun _ => hq) (ε := 0) hac
    (hFt x) ((hFr x).imp (fun h => ⟨h.1, h.2.1⟩) fun h => ⟨h.1, h.2.2, h.2.1⟩) (hFθ x)
    (hFΘ x).2.1 (D := familyVelocity F x)
    (R := fun a w => ∃ τ : ℝ → ℝ, ∀ t, fderiv ℝ (fun s => Z s t) x a = w t + τ t • J (Z x t))
    (fun a => by
      obtain ⟨w₁, τ, h1, h2⟩ := (hZs x).2.2.2.1 a
      exact ⟨w₁, by simpa only [hwZ] using h1, τ, h2⟩)
    (fun w₁ h1 => (hZs x).2.2.2.2 w₁ (by simpa only [hwZ] using h1))
    fun {a w₁ V} h1 h2 hV hVw => by
      obtain ⟨τ, h2⟩ := h2
      have h3 := hFv x a hV hVw (σ := τ) (fun t => ?_) fun t => ?_
      · obtain ⟨f, hf⟩ : ∃ f ∈ gaugePaths e.isFrame u (F x), familyVelocity F x a = V + f :=
          ⟨_, ⟨fun _ => τ 0, contMDiff_const, fun _ => rfl⟩, funext h3⟩
        rw [hf.2, sub_add_cancel_left]
        exact neg_mem hf.1
      · simp only [hwZ, ← h2 t]
        have h4 : HasDerivAt (fun r : ℝ => x + r • a) a 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add x
        exact ((hZc.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)
          x).hasFDerivAt.comp_hasDerivAt_of_eq 0 h4 (by simp)
      · simp only [hwZ] at h1 ⊢
        exact hJ.hasDerivAt_of_velocity hsc.isOpen ((hsc.contDiffOn 0).differentiableOn (by simp))
          hZc (fun s => (hZs s).1) (fun s => (hZs s).2.1) h.exists_finset hNJ h1 h2 ((hZs x).2.1 t)
  refine ⟨k, F, ⟨hF, hFt, fun x => (hFr x).imp And.right And.right, fun x => (key x).1,
    fun x V => (key x).2 V, fun {W} hW G hG hlim => ?_⟩, hF0⟩
  obtain ⟨r, hr, h1⟩ := hZW W hW
  refine (h.eventually_exists_isSolution hu hu0 (fun _ => hq) (ε := 0) hγ hθ hv (n := 0)
    (z₀ := y) (fun t => (hy t).symm) (fun i => ⟨(hG i).1, ?_⟩) (hF0 ▸ hlim) hr).mono
      fun i ⟨z, hz, hzr, _, hzG⟩ => ?_
  · exact hs.imp And.left fun h => (hG i).2.resolve_left fun h1 => by
      have h2 : (fun _ => (0, 1, 0) : ℝ → Tangent Y) ∈ boundaryVariations := by
        rw [← h.2.1, h1]
        exact mem_univ _
      exact one_ne_zero (h2 0)
  · obtain ⟨x, hx, α, hα⟩ := h1 z hz hzr
    exact ⟨x, hx, hzG (F x) (Θ x) (w x) (-α) (hFt x) (hFΘ x).2.1 fun t => by
      rw [hwZ, hα, hJ.rotate_neg_rotate]⟩

end Flow

variable {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}

/-- **Charts near all trajectories** of regular data. -/
theorem IsTrajectory.exists_isTrajectoryChart
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
    (ha : IsAdmissiblePerturbation he u q) {a b : CriticalClass he u q} {γ : ℝ → BlownUp Y}
    (hγ : IsTrajectory he u q a b γ) {T : Set (ℝ → Tangent Y)}
    (hT : T = univ ∧ (∀ t, 0 < (γ t).radius) ∨
      T = boundaryVariations ∧ ∀ t, (γ t).radius = 0) :
    ∃ (k : ℕ) (F : (Fin k → ℝ) → ℝ → BlownUp Y), IsTrajectoryChart he u q a b T F ∧ F 0 = γ := by
  obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
  have hn := contMDiff_direction e.isFrame u hu hu0
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = 1 ∧ T = univ ∧ (∀ t, 0 < (γ t).radius) ∨
      s = 0 ∧ T = boundaryVariations ∧ ∀ t, (γ t).radius = 0 :=
    hT.elim (fun h => ⟨1, .inl ⟨rfl, h⟩⟩) fun h => ⟨0, .inr ⟨rfl, h⟩⟩
  obtain ⟨ι, b, lam, J, N, h, hrad⟩ := exists_isCoulombFlow_radius hu hu0
    (hT := solvableOperator_freeOperator (e := e) hu hu0 hn) hq (hs.imp And.left And.left)
  exact h.exists_isTrajectoryChart hu hu0 hq ha hrad hγ hs

end MonopoleFloer
