/-
Regular trajectories persist if the perturbation moves in a family.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.PersistentFlowLines
import Canon.Lemmas.MonopoleFloer.Push.RigidLines
import Canon.Lemmas.MonopoleFloer.Push.TrajectoryGauges

/-!
# Regular trajectories in a family

Let the members of a family of perturbations tend to one of them.  Then a regular trajectory of
dimension one persists: the members have regular trajectories which tend to it.  Two sequences of
such trajectories agree in the end, up to gauge transformations and translations.

## Main results

* `MonopoleFloer.IsCoulombFlow.exists_tendsToPath`: **existence**.
* `MonopoleFloer.IsCoulombFlow.eventually_mem_unparametrisedOrbit`: **uniqueness**.
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction
open Filter Metric Set Manifold UniformSpace
open FarTopology.InstantonClosed (FrameFields)
open FarTopology.InstantonClosed.Cylinder (IsSolution)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open SemilinearFlow (IsFlowLine IsLinearSolution rotate)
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
  {b : HilbertBasis ι ℝ (Completion (FrameFields e.isFrame SpinorPair))} {lam : ι → ℝ}
  {q : P → Field Y → Field Y}
  {N : ℕ → P → Completion (FrameFields e.isFrame SpinorPair) →
    Completion (FrameFields e.isFrame SpinorPair)}

omit [T2Space Y] [ConnectedSpace Y] in
/-- The radius is a Lipschitz function. -/
private theorem orderRadius_le (n : ℕ) (x y : Completion (FrameFields e.isFrame SpinorPair)) :
    orderRadius hT J n x ≤ orderRadius hT J n y + ‖J ∘L hT.inclusion ^ n‖ * ‖x - y‖ := by
  have h1 := norm_le_norm_add_norm_sub' ((J ∘L hT.inclusion ^ n) x) ((J ∘L hT.inclusion ^ n) y)
  rw [← map_sub] at h1
  have h2 := (J ∘L hT.inclusion ^ n).le_opNorm (x - y)
  rw [orderRadius, orderRadius]
  change ‖(J ∘L hT.inclusion ^ n) x‖ - 1 ≤ ‖(J ∘L hT.inclusion ^ n) y‖ - 1 + _
  linarith

variable (h : IsCoulombFlow hT b lam J 1 q N) (hq : ∀ ε, IsTame e.isFrame u (q ε))
  {a a' : CriticalClass e.isFrame u (q 0)} {γ : ℝ → BlownUp Y}
  (hγ : IsTrajectory e.isFrame u (q 0) a a' γ)

include hu hu0 h hq hγ

/-- Trajectories are flow lines in every order. -/
private theorem exists_isFlowLine_order : ∃ (θ : ℝ → Y → ℝ)
    (v : ℝ → FrameFields e.isFrame SpinorPair) (x x' : FrameFields e.isFrame SpinorPair)
    (y : ℕ → ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair)),
    IsCoulombGauge e.isFrame u γ θ ∧ IsCoulombPath u γ θ v ∧ (extendedSection.symm ⇑x).2.2 ≠ 0 ∧
    (extendedSection.symm ⇑x').2.2 ≠ 0 ∧ ∀ n, (∀ t, y n t = hT.embed (n + 2) (v t)) ∧
      IsFlowLine b lam (N n 0) (hT.embed (n + 2) x) (hT.embed (n + 2) x') (y n) := by
  obtain ⟨θ, hθ⟩ := hγ.exists_isCoulombGauge hu hu0
  obtain ⟨v, -, -, -, -, hv, -⟩ := hθ.exists_isCoulombPath hu hu0 (hq 0) hγ (hT := hT)
  obtain ⟨c, c', x, x', y, hc, hc', hx, hx', hy⟩ :=
    h.exists_isFlowLine_embed hu hu0 (hq 0) hγ (.inl rfl) hθ hv
  have h1 {c : BlownUp Y} (hc : IsConfiguration e.toFun c) {x : FrameFields e.isFrame SpinorPair}
      (hx : ⇑x = extendedSection (0, c.toPair)) : (extendedSection.symm ⇑x).2.2 ≠ 0 := by
    rw [hx, LinearEquiv.symm_apply_apply]
    exact smul_ne_zero (by linarith [hc.2.1]) (spinor_ne_zero hc)
  exact ⟨θ, v, x, x', y, hθ, hv, h1 hc.1.1 hx, h1 hc'.1.1 hx', hy⟩

variable (hc : ∀ c, a.IsRepresentedBy e.isFrame u (q 0) c ∨
    a'.IsRepresentedBy e.isFrame u (q 0) c → IsNondegenerate e.isFrame u (q 0) c)
  (hr : IsRegularWithin e.isFrame u (q 0) univ γ)
  (hd : HasDimension e.isFrame u (q 0) γ 1) (hne : ¬ IsConstantModuloGauge e.isFrame u γ)
  {ε : ℕ → P} (hε : Tendsto ε atTop (𝓝 0))

include hc hr hd hne hε

/-- **Trajectories near a regular one are unique**, up to gauge transformations and translations. -/
theorem IsCoulombFlow.eventually_mem_unparametrisedOrbit {γ' : Fin 2 → ℕ → ℝ → BlownUp Y}
    (hlim : ∀ j, TendsToPath e.isFrame u (γ' j) γ)
    (hγ' : ∀ j, ∀ᶠ i in atTop, ∃ a b : CriticalClass e.isFrame u (q (ε i)),
      IsTrajectory e.isFrame u (q (ε i)) a b (γ' j i)) :
    ∀ᶠ i in atTop, γ' 1 i ∈ unparametrisedOrbit (e := e.toFun) e.isFrame u (γ' 0 i) := by
  obtain ⟨θ, v, x, x', y, hθ, hv, hx, hx', hy⟩ := exists_isFlowLine_order hu hu0 h hq hγ
  have hsc := h.isScaleField 0
  have h1 {x : FrameFields e.isFrame SpinorPair} (hx : (extendedSection.symm ⇑x).2.2 ≠ 0) :=
    (h.apply_embed_eq_zero_iff hu0 2 x).not.2 hx
  obtain ⟨r, M, hM⟩ := (hy 0).2.exists_replacesTerm (J := J) hsc.isOpen (h.contDiffOn 0)
    (fun t => by rw [(hy 0).1]; exact h.apply_embed_path_ne_zero hu0 hγ.2.1 hv 2 t) (h1 hx) (h1 hx')
      hε
  exact eventually_mem_unparametrisedOrbit_of_rigid h hu hu0 hq (fun i => hq (ε i)) hc hγ
    (.inl ⟨rfl, rfl⟩) hr hv hθ hx hx' hy hd hne (W := fun n i => N n (ε i))
    (fun i => h.const ℝ (ε i)) (R := fun _ _ => True) hM hlim
    (fun j => (hγ' j).mono fun i hi => ⟨hi, .inl rfl⟩) fun _ => .of_forall fun _ _ => trivial

/-- Solutions near a trajectory in an order. -/
private theorem eventually_exists_isSolution {θ : ℝ → Y → ℝ}
    {v : ℝ → FrameFields e.isFrame SpinorPair} (hθ : IsCoulombGauge e.isFrame u γ θ)
    (hv : IsCoulombPath u γ θ v) {n : ℕ} {x x' : FrameFields e.isFrame SpinorPair}
    (hx : (extendedSection.symm ⇑x).2.2 ≠ 0) (hx' : (extendedSection.symm ⇑x').2.2 ≠ 0)
    {y : ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair)}
    (hy : ∀ t, y t = hT.embed (n + 2) (v t))
    (hl : IsFlowLine b lam (N n 0) (hT.embed (n + 2) x) (hT.embed (n + 2) x') y) {s : ℝ}
    (hs : 0 < s) : ∀ᶠ i in atTop,
      ∃ (z : ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair)) (α : ℝ → ℝ),
        IsSolution b lam (fun t => -N n (ε i) (z t)) z ∧
        (∀ g : ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair),
          ∃ w : ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair),
            IsLinearSolution b lam J (N n (ε i)) z g w) ∧
        ∀ t, J (z t) ≠ 0 ∧ ‖rotate J (α t) (z t) - y t‖ ≤ s := by
  obtain ⟨hJ, hNJ, -, -, -⟩ := h.isCircleAction hu hu0 hq
  have h1 {x : FrameFields e.isFrame SpinorPair} (hx : (extendedSection.symm ⇑x).2.2 ≠ 0) :=
    (h.apply_embed_eq_zero_iff hu0 (n + 2) x).not.2 hx
  obtain ⟨K, hKU, hK, hyK⟩ := hl.exists_isCompact (U := {x | J x ≠ 0}) (fun t => by
    rw [hy]
    exact h.apply_embed_path_ne_zero hu0 hγ.2.1 hv (n + 2) t) (h1 hx) (h1 hx')
  obtain ⟨f, hf, hfJ, -, hfs⟩ := h.exists_invariant hu hu0 hq hc hγ (.inl ⟨rfl, rfl⟩) hr hv hθ n
    (fun t => (hy t).symm) hd hne
  have hfκ := ((hf.contDiffAt (x := y 0)).hasStrictFDerivAt (by simp)).comp y
    (BoundedContinuousFunction.evalCLM ℝ (0 : ℝ)).hasStrictFDerivAt |>.sub_const (f (y 0))
  obtain ⟨δ, hδ, -, h3⟩ := SemilinearFlow.exists_persistent h.exists_finset hJ
    (h.isScaleField 0).isOpen (h.contDiffOn n) (fun ε θ x hx =>
      ⟨h.apply_rotate_ne_zero hu0 θ hx, hNJ n ε θ x hx⟩) hK hKU (fun x hx => hKU hx) (ε₀ := 0)
    (f := 0) (y := y) (fun t => map_zero J) hyK (by
      simpa only [BoundedContinuousFunction.coe_zero, Pi.zero_apply, zero_sub] using hl.isSolution)
    hfκ (sub_self _) (fun z w θ hzw => by
      show f (w 0) - _ = f (z 0) - _
      rw [hzw, hfJ]) hfs
  filter_upwards [hε.eventually (h3 s hs)] with i hi
  obtain ⟨z, α, -, h4, h5, -, h6⟩ := hi
  simp only [BoundedContinuousFunction.coe_zero, Pi.zero_apply, zero_sub] at h5
  exact ⟨z, α, h5, h6, h4⟩

/-- **Regular trajectories persist**: if the members of a family tend to one with a regular
trajectory of dimension one, then they have regular trajectories which tend to it. -/
theorem IsCoulombFlow.exists_tendsToPath {r : ℝ} (hr0 : 0 < r) (hγr : ∀ t, r ≤ (γ t).radius)
    (hc' : ∀ n c, IsCriticalPoint e.isFrame u (q (ε n)) c →
      IsNondegenerate e.isFrame u (q (ε n)) c) :
    ∃ γ' : ℕ → ℝ → BlownUp Y, TendsToPath e.isFrame u γ' γ ∧ ∀ᶠ n in atTop,
      (∀ t, r / 2 ≤ (γ' n t).radius) ∧ IsRegularWithin e.isFrame u (q (ε n)) univ (γ' n) ∧
        ∃ a b : CriticalClass e.isFrame u (q (ε n)),
          IsTrajectory e.isFrame u (q (ε n)) a b (γ' n) := by
  have hJ := h.isCircleAction_phase hu0
  obtain ⟨θ, v, x, x', y, hθ, hv, hx, hx', hy⟩ := exists_isFlowLine_order hu hu0 h hq hγ
  obtain ⟨γ', θ', w, h1, h2⟩ := exists_tendsToPath_of_forall hu hu0 (hq 0) hγ h hθ hv
    (q' := fun n => q (ε n)) (fun n => hq _) hc' (R := fun i w =>
      (∀ t, r / 2 ≤ (pairPoint e.toFun (extendedSection.symm ⇑(w t)).2).radius) ∧
        ∃ n, ∀ g : ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair),
          ∃ z : ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair),
            IsLinearSolution b lam J (N n (ε i)) (fun t => hT.embed (2 + n) (w t)) g z)
    fun n s hs => by
    obtain ⟨C, hC, hC'⟩ := h.exists_norm_sub_rotate_le (n + 2)
    set L := ‖J ∘L hT.inclusion ^ (n + 2)‖
    filter_upwards [eventually_exists_isSolution hu hu0 h hq hγ hc hr hd hne hε hθ hv hx hx'
      (hy n).1 (hy n).2 (s := min (s / C) (r / 2 / (L + 1))) (by positivity)] with i hi
    obtain ⟨z, α, h3, h4, h5⟩ := hi
    obtain ⟨w, hw, hwz⟩ := h.exists_isSmoothLine hu hu0 z.continuous h3 fun t => (h5 t).1
    simp only [(hy n).1] at h5
    have h6 (t : ℝ) : r / 2 ≤ (pairPoint e.toFun (extendedSection.symm ⇑(w t)).2).radius := by
      have h7 := orderRadius_le (hT := hT) (J := J) (n + 2) (hT.embed (n + 2) (v t))
        (rotate J (α t) (z t))
      rw [h.orderRadius_rotate hu0, orderRadius_embed hu0 h.exists_phase,
        hv.pairPoint_eq hn hu0 hγ.2.1, ← hwz, orderRadius_embed hu0 h.exists_phase, hwz] at h7
      have h8 := (le_div_iff₀ (by positivity)).1 ((norm_sub_rev _ _).trans_le
        ((h5 t).2.trans (min_le_right _ _)))
      change (γ t).radius ≤ _ + L * _ at h7
      linarith [hγr t, norm_nonneg (hT.embed (n + 2) (v t) - rotate J (α t) (z t))]
    refine ⟨w, hw, fun t => (half_pos hr0).le.trans (h6 t), ⟨h6, n, ?_⟩, fun t => ⟨-α t, ?_⟩⟩
    · have h7 : (fun t => hT.embed (2 + n) (w t)) = z := funext fun t => by rw [add_comm, hwz]
      rwa [h7]
    · refine (hC' (v t) (w t) (-α t) n (by omega)).trans ?_
      rw [hwz, ← hJ.norm_rotate (α t), map_sub, hJ.rotate_rotate_neg]
      exact (mul_le_mul_of_nonneg_left ((h5 t).2.trans (min_le_left _ _)) hC.le).trans_eq
        (mul_div_cancel₀ _ hC.ne')
  refine ⟨γ', h1, h2.mono fun i hi => ?_⟩
  obtain ⟨⟨h3, n, h4⟩, ⟨a, b, h5⟩, h6, h7⟩ := hi
  refine ⟨fun t => ?_, ?_, a, b, h5⟩
  · have h8 := h3 t
    rwa [h7.pairPoint_eq hn hu0 h5.2.1] at h8
  · obtain ⟨-, -, -, x, x', -, -, -, -, hl, hx, hx'⟩ :=
      h.exists_isFlowLine_of_isCoulombGauge hu hu0 hq (fun c hc => hc' i c (hc.elim (·.1)
        (·.1))) h5 (.inl rfl) h6 h7
    exact (h.isRegularWithin hu hu0 hq ⟨a, b, h5⟩ h7 hl hx hx' h4).1 rfl

end MonopoleFloer
