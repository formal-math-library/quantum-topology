import Canon.Lemmas.MonopoleFloer.BlownUp.CoulombConverse
import Canon.Lemmas.MonopoleFloer.BlownUp.TrajectoryCharts
import Canon.Lemmas.MonopoleFloer.Push.CoulombGauges
import Canon.Lemmas.MonopoleFloer.Push.GaugedLines
import Canon.Lemmas.Analysis.SemilinearFlow.InvariantFunctions
import Canon.Lemmas.Analysis.SemilinearFlow.LinearOrders
import Canon.Lemmas.Analysis.SemilinearFlow.LinearSolutions
import Canon.Lemmas.MonopoleFloer.SectionDeriv

/-!
# Rigid lines with a clock

Along a trajectory in a given Coulomb gauge the linearised equation is solved in every order of the
scale of Hilbert spaces.  Its kernel consists of the decaying variations modulo gauge.  So for a
rigid trajectory that moves, one function which does not see the circles makes the solution unique.

## Main results

* `MonopoleFloer.IsCoulombFlow.exists_isLinearSolution_embed`: the equation is onto in every order.
* `MonopoleFloer.IsCoulombFlow.exists_isCoulombVariation_order`,
  `MonopoleFloer.IsCoulombFlow.eq_zero_of_gaugeDirection_order`: the kernel.
* `MonopoleFloer.IsCoulombFlow.exists_invariant`: a clock for a rigid trajectory.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology BoundedContinuousFunction
open Set Manifold MeasureTheory UniformSpace Filter
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open SemilinearFlow (IsHyperbolicAt IsFlowLine IsLinearSolution IsCircleAction rotate)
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

omit [T2Space Y] [ConnectedSpace Y] in
include h in
/-- The flow of one perturbation of a family. -/
theorem IsCoulombFlow.const (P' : Type*) [NormedAddCommGroup P'] [NormedSpace ℝ P'] (ε : P) :
    IsCoulombFlow hT b lam J s (fun _ : P' => q ε) fun n _ => N n ε where
  exists_eigenvector := h.exists_eigenvector
  exists_finset := h.exists_finset
  exists_phase := h.exists_phase
  contDiffOn n := (h.contDiffOn n).comp (contDiffOn_const.prodMk contDiffOn_snd) fun _ hp =>
    ⟨mem_univ _, hp.2⟩
  exists_value _ := h.exists_value ε

section Kernel

variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hq : ∀ ε, IsTame e.isFrame u (q ε)) {ε : P} {a a' : CriticalClass e.isFrame u (q ε)}
  {γ : ℝ → BlownUp Y} (hγ : IsTrajectory e.isFrame u (q ε) a a' γ) {T : Set (ℝ → Tangent Y)}
  (hs : s = 1 ∧ T = univ ∨ s = 0 ∧ (∀ t, (γ t).radius = 0) ∧ T = boundaryVariations)
  {θ : ℝ → Y → ℝ} {v : ℝ → FrameFields e.isFrame SpinorPair} (hv : IsCoulombPath u γ θ v)
  {x x' : Completion (FrameFields e.isFrame SpinorPair)}
  (hy : IsFlowLine b lam (N 0 ε) x x' fun t => hT.embed 2 (v t))
  (hx : IsHyperbolicAt b lam J (N 0 ε) x) (hx' : IsHyperbolicAt b lam J (N 0 ε) x')

include hu hu0 h hq hγ hs hv hy hx hx'

/-- **The linearised equation along a regular trajectory** is onto in every order. -/
theorem IsCoulombFlow.exists_isLinearSolution_embed (hr : IsRegularWithin e.isFrame u (q ε) T γ)
    (n : ℕ) (g : ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair)) :
    ∃ w : ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair),
      IsLinearSolution b lam J (N n ε) (fun t => hT.embed (2 + n) (v t)) g w := by
  obtain ⟨hJ, hNJ, hJR, -, -⟩ := h.isCircleAction hu hu0 hq
  have hUJ (θ : ℝ) (x : Completion (FrameFields e.isFrame SpinorPair)) (hx : J x ≠ 0) :
      J (rotate J θ x) ≠ 0 := fun h0 => hx (norm_eq_zero.1 (by
    rw [← hJ.norm_rotate θ, hJ.rotate_comm, h0, norm_zero]))
  exact (h.isScaleField ε).exists_isLinearSolution_order hy
    (h.apply_embed_path_ne_zero hu0 hγ.2.1 hv 2) hx.2.1 hx'.2.1 hJR hJ h.exists_finset
    (fun x hx => hx) (fun n θ x hx => ⟨hUJ θ x hx, hNJ n ε θ x hx⟩)
    ((h.const (Fin 0 → ℝ) ε).exists_isLinearSolution_of_isRegularWithin hu hu0 (hq ε) hγ hs hr hv hy
      hx hx') n g

/-- **Solutions in an order and their variations.** -/
theorem IsCoulombFlow.exists_isCoulombVariation_order {n : ℕ}
    {w : ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair)}
    (hw : IsLinearSolution b lam J (N n ε) (fun t => hT.embed (2 + n) (v t)) (fun _ => 0) w) :
    ∃ V ∈ T, IsDecaying e.isFrame u γ V ∧ linearisedFlow e.isFrame u (q ε) γ V = 0 ∧
      ∃ (z : ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair)) (τ : ℝ → ℝ),
        IsLinearSolution b lam J (N 0 ε) (fun t => hT.embed 2 (v t)) (fun _ => 0) z ∧
        (∀ t, z t = (hT.inclusion ^ n) (w t) + τ t • J (hT.embed 2 (v t))) ∧
        IsCoulombVariation hT J γ θ v z V := by
  obtain ⟨hJ, hNJ, hJR, -, -⟩ := h.isCircleAction hu hu0 hq
  have hUJ (θ : ℝ) (x : Completion (FrameFields e.isFrame SpinorPair)) (hx : J x ≠ 0) :
      J (rotate J θ x) ≠ 0 := fun h0 => hx (norm_eq_zero.1 (by
    rw [← hJ.norm_rotate θ, hJ.rotate_comm, h0, norm_zero]))
  obtain ⟨z, τ, hz, hzw⟩ := (h.isScaleField ε).exists_isLinearSolution_zero hy
    (h.apply_embed_path_ne_zero hu0 hγ.2.1 hv 2) hx.2.1 hx'.2.1 hJR hJ h.exists_finset
    (fun x hx => hx) (fun n θ x hx => ⟨hUJ θ x hx, hNJ n ε θ x hx⟩) hw
  simp only [map_zero] at hz
  have h0T : (0 : ℝ → Tangent Y) ∈ T := by
    rcases hs with ⟨-, rfl⟩ | ⟨-, -, rfl⟩
    exacts [mem_univ _, fun _ => rfl]
  have h0γ : IsTangentAlong e.toFun γ 0 := ⟨⟨⟨contMDiff_const, contMDiff_const⟩, contDiff_const⟩,
    fun t => ⟨⟨contMDiff_const, contMDiff_const⟩, by simp⟩⟩
  obtain ⟨V, hVT, hV, hV0, hzV⟩ := h.exists_isCoulombVariation hu hu0 hq ⟨a, a', hγ⟩ hv hy hx hx' hs
    h0T h0γ ⟨0, fun _ _ => rfl⟩ (f := fun _ => 0) (fun t => by
      rw [FrameFields.coe_zero]
      exact (extendedSection_turnedVariation_zero _ _).symm) (w := z) (by simpa using hz)
  exact ⟨V, hVT, hV, hV0, z, τ, hz, hzw, hzV⟩

omit hs in
/-- **Solutions in an order along the gauge orbits** vanish. -/
theorem IsCoulombFlow.eq_zero_of_gaugeDirection_order {n : ℕ}
    {w : ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair)}
    (hw : IsLinearSolution b lam J (N n ε) (fun t => hT.embed (2 + n) (v t)) (fun _ => 0) w)
    {z : ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair)} {τ : ℝ → ℝ}
    (hz : IsLinearSolution b lam J (N 0 ε) (fun t => hT.embed 2 (v t)) (fun _ => 0) z)
    (hzw : ∀ t, z t = (hT.inclusion ^ n) (w t) + τ t • J (hT.embed 2 (v t))) {f : Y → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hzf : IsCoulombVariation hT J γ θ v z fun t => gaugeDirection e.isFrame u (γ t) f) :
    w = 0 := by
  obtain ⟨hJ, hNJ, hJR, -, -⟩ := h.isCircleAction hu hu0 hq
  have hUJ (θ : ℝ) (x : Completion (FrameFields e.isFrame SpinorPair)) (hx : J x ≠ 0) :
      J (rotate J θ x) ≠ 0 := fun h0 => hx (norm_eq_zero.1 (by
    rw [← hJ.norm_rotate θ, hJ.rotate_comm, h0, norm_zero]))
  have hyU := h.apply_embed_path_ne_zero hu0 hγ.2.1 hv 2
  have hsc := h.isScaleField ε
  obtain ⟨z₀, -, z₁, -, -, -, hU, hl, -⟩ := hsc.isFlowLine hy hyU hx.2.1 hx'.2.1 n
  obtain ⟨K, hKU, hK, hyK⟩ := hsc.exists_isCompact hy hyU hx.2.1 hx'.2.1 n
  obtain ⟨δ, hδ, hδK⟩ := SemilinearFlow.exists_le_norm_apply hK fun x hx => hKU hx
  have hz0 := h.eq_zero_of_gaugeDirection hu hu0 hq hγ hv hy hx hx' hz hf hzf
  refine hJ.eq_zero_of_smul h.exists_finset hsc.isOpen (hsc.contDiffOn n)
    (fun θ x hx => ⟨hUJ θ x hx, hNJ n ε θ x hx⟩) hl.isSolution hU hδ (fun t => hδK _ (hyK t)) hw
    (r := fun t => -τ t) fun t => hT.injective_inclusion_pow n ?_
  have h1 := hzw t
  have h2 (n : ℕ) (x : Completion (FrameFields e.isFrame SpinorPair)) :
      J ((hT.inclusion ^ n) x) = (hT.inclusion ^ n) (J x) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, hJR, ih]
  rw [hz0, ← hT.inclusion_pow_embed 2 n, h2, BoundedContinuousFunction.coe_zero,
    Pi.zero_apply] at h1
  rw [map_smul, neg_smul]
  exact (neg_eq_of_add_eq_zero_left h1.symm).symm

omit [T2Space Y] [ConnectedSpace Y] hs hx hx' hy hγ hq hu in
/-- Paths whose triples move along a circle are constant up to gauge. -/
theorem IsCoulombFlow.isConstantModuloGauge (hγ : ∀ t, IsConfiguration e.toFun (γ t)) {n : ℕ}
    (hr : ∀ t, ∃ α, hT.embed n (v t) = rotate J α (hT.embed n (v 0))) :
    IsConstantModuloGauge e.isFrame u γ := fun t => by
  obtain ⟨α, hα⟩ := hr t
  obtain ⟨w, hw, hwv⟩ := IsCoulombPath.exists_rotate hu0 h hv α
  have h1 := hv.pairPoint_eq hn hu0 hγ t
  have h2 := hw.pairPoint_eq hn hu0 hγ 0
  rw [← hT.embed_injective n (hα.trans (hwv n 0).symm), h1] at h2
  have h3 := congrArg (fun c : BlownUp Y => c.gauge (e := e.toFun) e.isFrame u fun y =>
    (Complex.exp (θ t y * Complex.I))⁻¹) h2
  beta_reduce at h3
  rw [gauge_inv_gauge hu0 (hv.mem_gaugeGroup t),
    gauge_gauge_point hu0 (inv_mem_gaugeGroup (hv.mem_gaugeGroup t)) (hw.mem_gaugeGroup 0)] at h3
  exact ⟨_, mul_mem_gaugeGroup (hw.mem_gaugeGroup 0) (inv_mem_gaugeGroup (hv.mem_gaugeGroup t)), h3⟩

/-- Two solutions in an order are dependent if the trajectory is rigid. -/
theorem IsCoulombFlow.exists_smul_add_smul_eq_zero
    (hd : HasDimensionWithin e.isFrame u (q ε) T γ 1) {n : ℕ}
    {w w' : ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair)}
    (hw : IsLinearSolution b lam J (N n ε) (fun t => hT.embed (2 + n) (v t)) (fun _ => 0) w)
    (hw' : IsLinearSolution b lam J (N n ε) (fun t => hT.embed (2 + n) (v t)) (fun _ => 0) w') :
    ∃ r r' : ℝ, (r ≠ 0 ∨ r' ≠ 0) ∧ r • w + r' • w' = 0 := by
  obtain ⟨V, hVT, hV, hV0, z, τ, hz, hzw, hzV⟩ :=
    h.exists_isCoulombVariation_order hu hu0 hq hγ hs hv hy hx hx' hw
  obtain ⟨V', hVT', hV', hV0', z', τ', hz', hzw', hzV'⟩ :=
    h.exists_isCoulombVariation_order hu hu0 hq hγ hs hv hy hx hx' hw'
  obtain ⟨v₁, -, hv₁⟩ := hd
  obtain ⟨c, ⟨f, hf, hVf⟩, -⟩ := hv₁ V hVT hV hV0
  obtain ⟨c', ⟨f', hf', hVf'⟩, -⟩ := hv₁ V' hVT' hV' hV0'
  simp only [Finset.univ_unique, Finset.sum_singleton] at hVf hVf'
  obtain ⟨r, r', hr, hrc⟩ : ∃ r r' : ℝ, (r ≠ 0 ∨ r' ≠ 0) ∧ r * c default + r' * c' default = 0 := by
    by_cases h0 : c default = 0
    · exact ⟨1, 0, .inl one_ne_zero, by rw [h0, mul_zero, zero_mul, add_zero]⟩
    · exact ⟨-c' default, c default, .inr h0, by ring⟩
  refine ⟨r, r', hr, ?_⟩
  refine h.eq_zero_of_gaugeDirection_order hu hu0 hq hγ hv hy hx hx' (n := n)
    (SemilinearFlow.isLinearSolution_smul_add_smul hw hw' fun _ => by simp) (z := r • z + r' • z')
    (τ := fun t => r * τ t + r' * τ' t)
    (SemilinearFlow.isLinearSolution_smul_add_smul hz hz' fun _ => by simp)
    (fun t => ?_) ((contMDiff_const.mul hf).add (contMDiff_const.mul hf'))
    (f := r • f + r' • f') ?_
  · show r • z t + r' • z' t = (hT.inclusion ^ n) (r • w t + r' • w' t) + _
    rw [hzw, hzw', map_add, map_smul, map_smul]
    module
  · have h1 : (fun t => r • V t + r' • V' t) = fun t =>
        gaugeDirection (e := e.toFun) e.isFrame u (γ t) (r • f + r' • f') := by
      funext t
      rw [hVf, hVf', gaugeDirection_add (f := r • f) (f' := r' • f') _ (contMDiff_const.mul hf)
        (contMDiff_const.mul hf'), gaugeDirection_smul _ _ hf, gaugeDirection_smul _ _ hf']
      linear_combination (norm := module) hrc • v₁ default t
    exact h1 ▸ hzV.smul_add_smul hzV' r r'

end Kernel

variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hq : ∀ ε, IsTame e.isFrame u (q ε)) {ε : P}
  {a a' : CriticalClass e.isFrame u (q ε)} (hc : ∀ c, a.IsRepresentedBy e.isFrame u (q ε) c ∨
    a'.IsRepresentedBy e.isFrame u (q ε) c → IsNondegenerate e.isFrame u (q ε) c)
  {γ : ℝ → BlownUp Y} (hγ : IsTrajectory e.isFrame u (q ε) a a' γ) {T : Set (ℝ → Tangent Y)}
  (hs : s = 1 ∧ T = univ ∨ s = 0 ∧ (∀ t, (γ t).radius = 0) ∧ T = boundaryVariations)
  (hr : IsRegularWithin e.isFrame u (q ε) T γ) {θ : ℝ → Y → ℝ}
  {v : ℝ → FrameFields e.isFrame SpinorPair} (hv : IsCoulombPath u γ θ v)
  (hθ : IsCoulombGauge e.isFrame u γ θ) (n : ℕ)
  {y : ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair)} (hy : ∀ t, hT.embed (n + 2) (v t) = y t)

include hu hu0 hq h hc hγ hs hr hv hθ hy

/-- **Rigid trajectories have a clock**: some function `f` on the Hilbert space, which does not see
the circles, changes along the trajectory, and the linearised equation has exactly one solution with
each derivative of `f`. -/
theorem IsCoulombFlow.exists_invariant (hd : HasDimensionWithin e.isFrame u (q ε) T γ 1)
    (hne : ¬ IsConstantModuloGauge e.isFrame u γ) :
    ∃ f : Completion (FrameFields e.isFrame SpinorPair) → ℝ, ContDiff ℝ ∞ f ∧
      (∀ θ x, f (rotate J θ x) = f x) ∧ (∃ d ≠ 0, HasDerivAt (fun t => f (y t)) d 0) ∧
      ∀ (g : ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair)) (c : ℝ),
        ∃! w : ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair),
          IsLinearSolution b lam J (N n ε) y g w ∧ fderiv ℝ f (y 0) (w 0) = c := by
  obtain ⟨-, c, c', x, x', -, -, -, -, hl, hx, hx'⟩ := h.exists_isFlowLine_of_isCoulombGauge hu hu0
    hq hc hγ (hs.imp And.left fun h => ⟨h.1, h.2.1⟩) hθ hv
  have hyv (t : ℝ) : hT.embed (2 + n) (v t) = y t := by rw [← hy, add_comm]
  obtain ⟨hJ, hNJ, hJR, -, -⟩ := h.isCircleAction hu hu0 hq
  have hUJ (θ : ℝ) (x : Completion (FrameFields e.isFrame SpinorPair)) (hx : J x ≠ 0) :
      J (rotate J θ x) ≠ 0 := fun h0 => hx (norm_eq_zero.1 (by
    rw [← hJ.norm_rotate θ, hJ.rotate_comm, h0, norm_zero]))
  have hyU := h.apply_embed_path_ne_zero hu0 hγ.2.1 hv 2
  have hsc := h.isScaleField ε
  obtain ⟨z₀, -, z₁, -, -, -, hU, hl', hb⟩ := hsc.isFlowLine hl hyU hx.2.1 hx'.2.1 n
  obtain ⟨K, hKU, hK, hyK⟩ := hsc.exists_isCompact hl hyU hx.2.1 hx'.2.1 n
  obtain ⟨δ, hδ, hδK⟩ := SemilinearFlow.exists_le_norm_apply hK fun x hx => hKU hx
  have hon := h.exists_isLinearSolution_embed hu hu0 hq hγ hs hv hl hx hx' hr n
  have hker {w w' : ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair)} :=
    h.exists_smul_add_smul_eq_zero hu hu0 hq hγ hs hv hl hx hx' hd (n := n) (w := w) (w' := w')
  simp only [hyv] at hU hl' hb hyK hon hker
  -- the velocity
  obtain ⟨w₀, hw₀, hw₀J, r, hr₀⟩ := hJ.exists_isLinearSolution_velocity h.exists_finset hsc.isOpen
    (hsc.contDiffOn n) (fun θ x hx => ⟨hUJ θ x hx, hNJ n ε θ x hx⟩) hl'.isSolution hU (hb 2) hδ
    (fun t => hδK _ (hyK t)) (t₀ := 0) fun h0 => hne
      (h.isConstantModuloGauge hu0 hv hγ.2.1 (n := 2 + n) (by simpa only [hyv] using h0))
  obtain ⟨f, hf, hfJ, hf0⟩ := hJ.exists_invariant (hU 0) hw₀J
  have hfd := (hf.differentiable (by simp)).differentiableAt (x := y 0) |>.hasFDerivAt
  have hfy : fderiv ℝ f (y 0) (J (y 0)) = 0 := by
    have h1 := hJ.hasDerivAt_rotate (y 0) 0
    rw [SemilinearFlow.rotate_zero, ContinuousLinearMap.id_apply] at h1
    refine HasDerivAt.unique (HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := f) (by
      rwa [SemilinearFlow.rotate_zero, ContinuousLinearMap.id_apply]) h1) ?_
    exact (hasDerivAt_const (0 : ℝ) (f (y 0))).congr_of_eventuallyEq (.of_forall fun θ => hfJ θ _)
  refine ⟨f, hf, hfJ, ⟨_, hf0, (hfd.comp_hasDerivAt (0 : ℝ) hr₀).congr_deriv (by
    rw [map_sub, map_smul, hfy, smul_zero, sub_zero])⟩, fun g c => ?_⟩
  exact SemilinearFlow.existsUnique_isLinearSolution_of_dependent hw₀ hf0 hon hker g c

end MonopoleFloer
