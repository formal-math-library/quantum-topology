import Canon.Lemmas.MonopoleFloer.BlownUp.CoulombKernel
import Canon.Lemmas.MonopoleFloer.BlownUp.CoulombPath

/-!
# Decaying solutions in Coulomb gauge

A solution of the linearised equation on the blow-up, which decays modulo gauge along a trajectory,
can be put in Coulomb gauge, and is then a bounded solution of the linearised equation in the
Hilbert space.  This is the converse of `CoulombSolutions.lean`.

## Main results

* `MonopoleFloer.exists_tendsto_embed_turnedVariation`: sections of variations converge.
* `MonopoleFloer.exists_bounded_turnedVariation`: decaying variations can be put in Coulomb gauge.
* `MonopoleFloer.IsCoulombFlow.exists_isLinearSolution_of_isDecaying`: decaying solutions are
  bounded solutions in Coulomb gauge.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology BoundedContinuousFunction
open Set Manifold MeasureTheory UniformSpace Filter
open FarTopology.InstantonClosed (FrameFields hasDerivAt_timePartial contMDiff_slice
  contMDiff_timeDeriv)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open SemilinearFlow (IsHyperbolicAt IsFlowLine IsLinearSolution linearTerm exists_hasDerivAt_linear)
open FurtherProofs.MonopoleKnot hiding IsFlowLine

noncomputable section

namespace MonopoleFloer

/-- Solutions of linear equations with smooth coefficients are smooth. -/
private theorem contDiff_of_hasDerivAt_linear {μ A r : ℝ → ℝ} (hA : ContDiff ℝ ∞ A)
    (hr : ContDiff ℝ ∞ r) (h : ∀ t, HasDerivAt μ (r t - A t * μ t) t) : ContDiff ℝ ∞ μ := by
  refine contDiff_infty.2 fun n => ?_
  induction n with
  | zero => exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun t => (h t).continuousAt)
  | succ n ih =>
    refine (contDiff_succ_iff_deriv (n := n)).2 ⟨fun t => (h t).differentiableAt, by simp, ?_⟩
    rw [funext fun t => (h t).deriv]
    exact (hr.of_le (by exact_mod_cast le_top)).sub ((hA.of_le (by exact_mod_cast le_top)).mul ih)

/-- **The part along the circles** of a bounded path `g` along a path between points that `J` does
not kill. -/
private theorem exists_phase_part {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {b : HilbertBasis ι ℝ H} {lam : ι → ℝ} {J : H →L[ℝ] H} {N : H → H} {x x' : H}
    {y : ℝ → H} (hy : IsFlowLine b lam N x x' y) (hyJ : ∀ t, J (y t) ≠ 0) (hx : J x ≠ 0)
    (hx' : J x' ≠ 0) (hyd : ContDiff ℝ ∞ fun t => J (y t)) {g : ℝ → H} (hg : ContDiff ℝ ∞ g) {B : ℝ}
    (hB : ∀ t, ‖g t‖ ≤ B) : ∃ (μ : ℝ → ℝ) (C : ℝ), ContDiff ℝ ∞ μ ∧ (∀ t, |μ t| ≤ C) ∧
      (∀ t, ‖g t - μ t • J (y t)‖ ≤ C) ∧
      ∀ t, HasDerivAt μ ⟪J (y t), g t - μ t • J (y t)⟫ t := by
  obtain ⟨K', hKU, hK', hyK⟩ := hy.exists_isCompact (U := {x | J x ≠ 0}) hyJ hx hx'
  obtain ⟨δ, hδ, hδK⟩ := SemilinearFlow.exists_le_norm_apply hK' fun x hx => hKU hx
  obtain ⟨A, hA⟩ := hK'.exists_bound_of_continuousOn J.continuous.continuousOn
  have hA' (t : ℝ) : ‖J (y t)‖ ≤ A := hA _ (hyK t)
  have hA0 := (norm_nonneg _).trans (hA' 0)
  obtain ⟨μ, hμ, hμd⟩ := exists_hasDerivAt_linear (A := fun t => ⟪J (y t), J (y t)⟫)
    (r := fun t => ⟪J (y t), g t⟫) (a := δ ^ 2) (c := A ^ 2) (C := A * B)
    (hyd.continuous.inner hyd.continuous) (hyd.continuous.inner hg.continuous) (by positivity)
    (fun t => by
      rw [real_inner_self_eq_norm_sq]
      exact pow_le_pow_left₀ hδ.le (hδK _ (hyK t)) 2) (fun t => by
      rw [real_inner_self_eq_norm_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) (hA' t) 2) fun t =>
        (abs_real_inner_le_norm _ _).trans (mul_le_mul (hA' t) (hB t) (norm_nonneg _) hA0)
  have hC0 : 0 ≤ A * B / δ ^ 2 := (abs_nonneg _).trans (hμ 0)
  refine ⟨μ, A * B / δ ^ 2 + (B + A * B / δ ^ 2 * A),
    contDiff_of_hasDerivAt_linear (hyd.inner ℝ hyd) (hyd.inner ℝ hg) hμd, fun t => (hμ t).trans ?_,
    fun t => ?_, fun t => (hμd t).congr_deriv ?_⟩
  · have hB0 := (norm_nonneg _).trans (hB 0)
    exact le_add_of_nonneg_right (by positivity)
  · refine (norm_sub_le _ _).trans ((add_le_add (hB t) ?_).trans (le_add_of_nonneg_left hC0))
    rw [norm_smul]
    exact mul_le_mul (hμ t) (hA' t) (norm_nonneg _) hC0
  · rw [inner_sub_right, real_inner_smul_right]
    ring

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x}

/-- **Variations of pairs converge** if the variations of the points and the gauge transformations
do. -/
theorem tendsToField_turnedVariation
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)) {γ : ℝ → BlownUp Y}
    (hγ : ∀ t, IsConfiguration e.toFun (γ t)) {c : BlownUp Y} (hc : IsConfiguration e.toFun c)
    {l : Filter ℝ} (h : TendsToPoint e.toFun l γ c) {θ : ℝ → Y → ℝ}
    (hθ : FarTopology.InstantonClosed.IsSmoothFamily θ) {θ₀ : Y → ℝ}
    (hθ₀ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ₀) (hl : TendsSmoothly e.toFun l θ θ₀) {V : ℝ → Tangent Y}
    {W : Tangent Y} (hV : IsTangentAlong e.toFun γ V) (hW : IsSmoothField (W.1, W.2.2))
    (hVW : TendsToTangent e.toFun l V W) :
    TendsToField e.toFun l (fun t => turnedVariation e.isFrame u (γ t) (θ t) (V t))
      (turnedVariation e.isFrame u c θ₀ W) := by
  have hg {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
      (fun y => Complex.exp (f y * Complex.I)) ∈ gaugeGroup Y := by
    simpa only [one_mul] using exp_mem_gaugeGroup hf 1
  have hs (t : ℝ) := contMDiff_slice hθ t
  have h1 := tendsToField_pushTangent (he := e.isFrame)
    (γ := fun t => ⟨(γ t).form, 1 + (γ t).radius, (γ t).spinor⟩)
    (c := ⟨c.form, 1 + c.radius, c.spinor⟩) (fun t => (hγ t).1) hc.1
    ⟨h.1, h.2.1.const_add 1, h.2.2⟩ (fun t => (hV.2 t).1.2) hW.2 hVW
  have h2 := tendsToField_gaugeField e.isFrame hn (fun t => hg (hs t)) (hg hθ₀)
    (isSupClose_exp e.isFrame hs hθ₀ ((tendsSmoothly_iff_isSupClose e.isFrame hs hθ₀).1 hl))
    (fun t => isSmoothField_pushTangent (c := ⟨(γ t).form, 1 + (γ t).radius, (γ t).spinor⟩)
      (hγ t).1 (hV.2 t).1) (isSmoothField_pushTangent
        (c := ⟨c.form, 1 + c.radius, c.spinor⟩) hc.1 hW) h1
  exact ⟨h1.1, h2.2⟩

/-- **Sections of variations converge** in every order. -/
theorem exists_tendsto_embed_turnedVariation
    {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
    {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)} (hj : IsJetScale hT)
    {γ : ℝ → BlownUp Y} (hγ : ∀ t, IsConfiguration e.toFun (γ t)) {c : BlownUp Y}
    (hc : IsConfiguration e.toFun c) {l : Filter ℝ} (h : TendsToPoint e.toFun l γ c)
    {θ : ℝ → Y → ℝ} (hθ : FarTopology.InstantonClosed.IsSmoothFamily θ) {θ₀ : Y → ℝ}
    (hθ₀ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ₀) (hl : TendsSmoothly e.toFun l θ θ₀) {V : ℝ → Tangent Y}
    {W : Tangent Y} (hV : IsTangentAlong e.toFun γ V) (hW : IsSmoothField (W.1, W.2.2))
    (hVW : TendsToTangent e.toFun l V W) {ξ : ℝ → Y → ℝ} (hξ : TendsSmoothly e.toFun l ξ 0)
    {g : ℝ → FrameFields e.isFrame SpinorPair}
    (hg : ∀ t, ⇑(g t) = extendedSection (ξ t, turnedVariation e.isFrame u (γ t) (θ t) (V t)))
    (n : ℕ) : ∃ x, Tendsto (fun t => hT.embed n (g t)) l (𝓝 x) := by
  have hg₀ : (fun y => Complex.exp (θ₀ y * Complex.I)) ∈ gaugeGroup Y := by
    simpa only [one_mul] using exp_mem_gaugeGroup hθ₀ 1
  have h1 : IsSmoothExtended ((0 : Y → ℝ), turnedVariation e.isFrame u c θ₀ W) := ⟨contMDiff_const,
    isSmoothField_turnField hn hg₀ (isSmoothField_pushTangent
      (c := ⟨c.form, 1 + c.radius, c.spinor⟩) hc.1 hW)⟩
  have h2 (t : ℝ) : IsSmoothExtended (ξ t, turnedVariation e.isFrame u (γ t) (θ t) (V t)) := by
    simpa only [hg, LinearEquiv.symm_apply_apply] using isSmoothExtended_symm (g t).contMDiff
  refine ⟨_, hj.tendsto_embed (x := .mk e.isFrame _ (contMDiff_extendedSection h1)) ?_ n⟩
  simp only [hg]
  exact tendsSmoothly_extendedSection e.isFrame h2 h1 hξ
    (tendsToField_turnedVariation hn hγ hc h hθ hθ₀ hl hV hW hVW)

omit [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] in
/-- Sums of infinitesimal gauge transformations of a variation. -/
theorem IsCoulombPath.turnedVariation_add_gaugeDirection {γ : ℝ → BlownUp Y} {θ : ℝ → Y → ℝ}
    {v : ℝ → FrameFields e.isFrame SpinorPair} (hv : IsCoulombPath u γ θ v) (hu0 : ∀ x, u x ≠ 0)
    (V : Tangent Y) {f g : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) (t c : ℝ) :
    turnedVariation e.isFrame u (γ t) (θ t)
        (V + gaugeDirection (e := e.toFun) e.isFrame u (γ t) (f + c • g)) =
      turnedVariation e.isFrame u (γ t) (θ t)
        (V + gaugeDirection (e := e.toFun) e.isFrame u (γ t) f) +
          c • orbitDirection e.isFrame u (extendedSection.symm ⇑(v t)).2 g := by
  have hv' (f : Y → ℝ) : turnedVariation e.isFrame u (γ t) (θ t)
      (gaugeDirection (e := e.toFun) e.isFrame u (γ t) f) =
        orbitDirection e.isFrame u (extendedSection.symm ⇑(v t)).2 f := by
    rw [turnedVariation_gaugeDirection_eq hu0, hv.coe_eq, LinearEquiv.symm_apply_apply]
  rw [turnedVariation_add, turnedVariation_add, hv', hv', add_assoc, orbitDirection_add_smul hf hg]

omit [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] in
/-- The divergence of a variation after an infinitesimal gauge transformation. -/
private theorem orbitAdjoint_turnedVariation_gaugeDirection (c : BlownUp Y) (θ : Y → ℝ)
    (V : Tangent Y) {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (r : ℝ) (y : Y) :
    orbitAdjoint e.isFrame u 0 (turnedVariation e.isFrame u c θ
      (V + gaugeDirection (e := e.toFun) e.isFrame u c (f + r • (1 : Y → ℝ)))) y =
        orbitAdjoint e.isFrame u 0 (fun y k => V.1 y k - 2 * frameDeriv e.toFun k f y, 0) y := by
  have h1 (y : Y) (k : Fin 3) : frameDeriv e.toFun k (f + r • (1 : Y → ℝ)) y =
      frameDeriv e.toFun k f y := by
    have h := congrFun (congrFun (congrArg Prod.fst (orbitDirection_add_smul (e := e) (u := u)
      (x := 0) hf (g := 1) contMDiff_const r)) y) k
    have h2 : frameDeriv e.toFun k (1 : Y → ℝ) y = 0 := FrameHodge.frameDeriv_constant 1 k y
    simp only [orbitDirection, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, h2,
      mul_zero, smul_zero, add_zero] at h
    linarith
  have h2 : (turnedVariation e.isFrame u c θ
      (V + gaugeDirection (e := e.toFun) e.isFrame u c (f + r • (1 : Y → ℝ)))).1 =
        fun y k => V.1 y k - 2 * frameDeriv e.toFun k f y := by
    funext y k
    refine Eq.trans (b := V.1 y k + -2 * frameDeriv e.toFun k (f + r • (1 : Y → ℝ)) y) rfl ?_
    rw [h1]
    ring
  simp [orbitAdjoint, SeibergWitten.spinorSMul, h2]

section Gauge

variable [T2Space Y] [ConnectedSpace Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  (hT : SolvableOperator (freeOperator (he := e.isFrame) hn)) {q : Field Y → Field Y}
  {γ : ℝ → BlownUp Y} {θ : ℝ → Y → ℝ} {v : ℝ → FrameFields e.isFrame SpinorPair}
  {a a' : CriticalClass e.isFrame u q} (hγ : IsTrajectory e.isFrame u q a a' γ)
  (hv : IsCoulombPath u γ θ v)

include hu hu0 hγ hv

/-- **Decaying variations can be put in Coulomb gauge**: there are infinitesimal gauge
transformations `φ t` for which the triples are bounded. -/
theorem exists_bounded_turnedVariation {θ₀ θ₁ : Y → ℝ} (hθ₀ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ₀)
    (hθ₁ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ₁) (hl₀ : TendsSmoothly e.toFun atBot θ θ₀)
    (hl₁ : TendsSmoothly e.toFun atTop θ θ₁) {V : ℝ → Tangent Y}
    (hV : IsDecaying e.isFrame u γ V) :
    ∃ (φ : ℝ → Y → ℝ) (g : ℝ → FrameFields e.isFrame SpinorPair) (B : ℝ),
      FarTopology.InstantonClosed.IsSmoothFamily φ ∧ (∃ C, ∀ t y, ‖φ t y‖ ≤ C) ∧
      (∀ t, ∫ y, φ t y ∂frameVolume e.toFun = 0) ∧
      (∀ t y, iteratedDeriv 2 (fun s => φ s y) t = orbitAdjoint e.isFrame u 0
        (fun y k => (V t).1 y k - 2 * frameDeriv e.toFun k (φ t) y, 0) y) ∧
      (∀ t, ⇑(g t) = extendedSection (fun y => -deriv (fun s => φ s y) t,
        turnedVariation e.isFrame u (γ t) (θ t)
          (V t + gaugeDirection (e := e.toFun) e.isFrame u (γ t) (φ t)))) ∧
      FarTopology.InstantonClosed.IsSmoothFamily (fun t => ⇑(g t)) ∧
      ∀ t, ‖hT.embed 2 (g t)‖ ≤ B := by
  have hj := isJetScale_freeOperator hu hu0 hn hT
  obtain ⟨c, hc, hl⟩ := hγ.2.2.2.1
  obtain ⟨c', hc', hl'⟩ := hγ.2.2.2.2
  obtain ⟨φ, φ₀, φ₁, hφ, hφ₀, hφ₁, hφl₀, hφl₁, hφd₀, hφd₁, hm, h2⟩ :
      ∃ (φ : ℝ → Y → ℝ) (φ₀ φ₁ : Y → ℝ), FarTopology.InstantonClosed.IsSmoothFamily φ ∧
        ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ φ₀ ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ φ₁ ∧
        TendsSmoothly e.toFun atBot φ φ₀ ∧ TendsSmoothly e.toFun atTop φ φ₁ ∧
        TendsSmoothly e.toFun atBot (fun t y => deriv (fun s => φ s y) t) 0 ∧
        TendsSmoothly e.toFun atTop (fun t y => deriv (fun s => φ s y) t) 0 ∧
        (∀ t, ∫ y, φ t y ∂frameVolume e.toFun = 0) ∧
        ∀ t y, iteratedDeriv 2 (fun s => φ s y) t = orbitAdjoint e.isFrame u 0
          (fun y k => (V t).1 y k - 2 * frameDeriv e.toFun k (φ t) y, 0) y := by
    obtain ⟨c₀, -, hc₀, ⟨f₀, hf₀, rfl⟩, hV₀⟩ := hV.2.1
    obtain ⟨c₁, -, hc₁, ⟨f₁, hf₁, rfl⟩, hV₁⟩ := hV.2.2
    obtain rfl := hc₀.unique hl
    obtain rfl := hc₁.unique hl'
    exact exists_coulombGauge hu hu0 (a := fun t => (V t).1) hV.1.1.1.1
      (isSmoothField_gaugeDirection e.isFrame hn hc.1.1.1 hf₀).1
      (isSmoothField_gaugeDirection e.isFrame hn hc'.1.1.1 hf₁).1 hV₀.1 hV₁.1
  have hV₁ := hV.add hn hγ
    (hγ.isDecaying_gaugeDirection_path hn hφ ⟨φ₀, hφ₀, hφl₀⟩ ⟨φ₁, hφ₁, hφl₁⟩)
  have hE : FarTopology.InstantonClosed.IsSmoothFamily fun t => extendedSection (fun y =>
      -deriv (fun s => φ s y) t, turnedVariation e.isFrame u (γ t) (θ t)
        (V t + gaugeDirection (e := e.toFun) e.isFrame u (γ t) (φ t))) :=
    isSmoothFamily_extendedSection_iff.2 ⟨(contMDiff_timeDeriv hφ).neg,
      isSmoothFamily_turnedVariation hu hu0 hγ.1 hV₁.1.1 hv.contMDiff⟩
  have hlim {l : Filter ℝ} {c : BlownUp Y} [l.NeBot] (hc : IsConfiguration e.toFun c)
      (hl : TendsToPoint e.toFun l γ c) {θ₀ : Y → ℝ} (hθ₀ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ₀)
      (hlθ : TendsSmoothly e.toFun l θ θ₀)
      (hd : TendsSmoothly e.toFun l (fun t y => deriv (fun s => φ s y) t) 0)
      (hV : ∃ c W, TendsToPoint e.toFun l γ c ∧ IsOrbitTangent e.isFrame u c W ∧
        TendsToTangent e.toFun l (fun t => V t + gaugeDirection (e := e.toFun) e.isFrame u (γ t)
          (φ t)) W) :
      ∃ x, Tendsto (fun t => hT.embed 2 (.mk e.isFrame _ (contMDiff_slice hE t))) l (𝓝 x) := by
    obtain ⟨c₀, W, hc₀, ⟨f, hf, rfl⟩, hW⟩ := hV
    obtain rfl := hc₀.unique hl
    have h3 := tendsSmoothly_smul e.isFrame (g := 0)
      (fun t => contMDiff_slice (contMDiff_timeDeriv hφ) t) contMDiff_const
      (tendsto_const_nhds (x := (-1 : ℝ))) hd
    simp only [neg_one_smul, neg_zero] at h3
    exact exists_tendsto_embed_turnedVariation hj hγ.2.1 hc hl hv.contMDiff hθ₀ hlθ hV₁.1
      (isSmoothField_gaugeDirection e.isFrame hn hc.1 hf) hW h3 (fun _ => rfl) 2
  obtain ⟨x₀, hx₀⟩ := hlim hc.1.1 hl hθ₀ hl₀ hφd₀ hV₁.2.1
  obtain ⟨x₁, hx₁⟩ := hlim hc'.1.1 hl' hθ₁ hl₁ hφd₁ hV₁.2.2
  obtain ⟨K, hK, hgK⟩ := exists_isCompact_of_tendsto (hj.contDiff_embed hE 2).continuous hx₀ hx₁
  obtain ⟨B, hB⟩ := hK.isBounded.exists_norm_le
  exact ⟨φ, _, B, hφ, exists_norm_le_of_eventually hφ.continuous hφ₀.continuous hφ₁.continuous
    (hφl₀ [] 1 one_pos) (hφl₁ [] 1 one_pos), hm, h2, fun t => rfl, hE, fun t => hB _ (hgK t)⟩

end Gauge

variable [T2Space Y] [ConnectedSpace Y]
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
  {ε : P} {γ : ℝ → BlownUp Y} {θ : ℝ → Y → ℝ} {v : ℝ → FrameFields e.isFrame SpinorPair}
  (hq : ∀ ε, IsTame e.isFrame u (q ε))
  {a a' : CriticalClass e.isFrame u (q ε)}
  (hγ : IsTrajectory e.isFrame u (q ε) a a' γ) (hv : IsCoulombPath u γ θ v)
  {V : ℝ → Tangent Y}

include hu hu0 h hq hγ hv

omit [ConnectedSpace Y] in
/-- **Solutions of the linearised equation in Coulomb gauge** from a solution `V` on the blow-up,
and from functions `ξ` and `Φ` which satisfy the equations of the gauge. -/
theorem IsCoulombFlow.hasDerivAt_embed_of_linearisedFlow
    (hs : s = 1 ∨ s = 0 ∧ (∀ t, (γ t).radius = 0) ∧ V ∈ boundaryVariations)
    (hV : IsTangentAlong e.toFun γ V) (hV0 : linearisedFlow e.isFrame u (q ε) γ V = 0)
    {ξ Φ : ℝ → Y → ℝ} (hξ : FarTopology.InstantonClosed.IsSmoothFamily ξ)
    (hΦ : FarTopology.InstantonClosed.IsSmoothFamily Φ)
    {g : ℝ → FrameFields e.isFrame SpinorPair}
    (hg : ∀ t, ⇑(g t) = extendedSection (ξ t, turnedVariation e.isFrame u (γ t) (θ t)
      (V t + gaugeDirection (e := e.toFun) e.isFrame u (γ t) (Φ t))))
    (h1 : ∀ t y, deriv (fun s => ξ s y) t + (orbitAdjoint e.isFrame u 0
      (turnedVariation e.isFrame u (γ t) (θ t)
        (V t + gaugeDirection (e := e.toFun) e.isFrame u (γ t) (Φ t))) y +
      ∫ z, ξ t z ∂frameVolume e.toFun) = 0)
    (h2 : ∀ t y, deriv (fun s => Φ s y) t = -(ξ t y + ⟪J (hT.embed 2 (v t)), hT.embed 2 (g t)⟫))
    (t : ℝ) : HasDerivAt (fun s => hT.embed 2 (g s)) (hT.embed 2 (freeOperator hn (g t)) -
      linearTerm J (N 0 ε) (hT.embed 2 (v t)) (hT.embed 2 (g t))) t := by
  have hΦt (t : ℝ) := contMDiff_slice hΦ t
  have hG : IsTangentAlong e.toFun γ fun t =>
      gaugeDirection (e := e.toFun) e.isFrame u (γ t) (Φ t) :=
    ⟨⟨isSmoothFamily_orbitDirection hn hγ.1.1 hΦ, contDiff_const⟩, fun t =>
      ⟨isSmoothField_gaugeDirection e.isFrame hn (hγ.2.1 t).1 (hΦt t),
        integral_inner_gaugeDirection _ _⟩⟩
  have hV₂ : IsTangentAlong e.toFun γ fun t =>
      V t + gaugeDirection (e := e.toFun) e.isFrame u (γ t) (Φ t) :=
    ⟨⟨isSmoothFamily_add hV.1.1 hG.1.1, hV.1.2.add hG.1.2⟩, fun t => by
      simpa only [one_smul] using isTangent_add_smul e.isFrame (hγ.2.1 t) (hV.2 t) (hG.2 t) 1⟩
  obtain ⟨f, hf, hfd⟩ := h.exists_hasDerivAt_turnedVariation hu hu0 (hq ε) hγ.1 hγ.2.1 hγ.2.2.1 hv
    hV₂ hξ hg t
  set κ := ⟪J (hT.embed 2 (v t)), hT.embed 2 (g t)⟫
  have h3 : (1 - s) • (((V t + gaugeDirection (e := e.toFun) e.isFrame u (γ t) (Φ t)).2.1 -
      (hessian e.isFrame u (q ε) (γ t)
        (V t + gaugeDirection (e := e.toFun) e.isFrame u (γ t) (Φ t))).2.1) • (γ t).spinor +
      ((γ t).radius - (blownGradient e.isFrame u (q ε) (γ t)).2.1) •
        (V t + gaugeDirection (e := e.toFun) e.isFrame u (γ t) (Φ t)).2.2) = 0 := by
    rcases hs with rfl | ⟨-, hr, hVb⟩
    · rw [sub_self, zero_smul]
    · have h4 : (V t + gaugeDirection (e := e.toFun) e.isFrame u (γ t) (Φ t)).2.1 = 0 :=
        (add_zero _).trans (hVb t)
      generalize V t + gaugeDirection (e := e.toFun) e.isFrame u (γ t) (Φ t) = W at h4 ⊢
      simp [hessian, blownGradient, BlownUp.move, hr, h4]
  have h4 : linearisedFlow e.isFrame u (q ε) γ (fun t => V t +
      gaugeDirection (e := e.toFun) e.isFrame u (γ t) (Φ t)) t =
        gaugeDirection (e := e.toFun) e.isFrame u (γ t) fun y => deriv (fun s => Φ s y) t := by
    rw [linearisedFlow_add hu hu0 (hq ε) (fun t => (hγ.2.1 t).1) hV.1 hG.1, hV0, zero_add,
      linearisedFlow_gaugeDirection_path hu hu0 (hq ε) hγ.1 hγ.2.2.1 hΦ]
  have h5 : f = 0 := by
    have hx : (extendedSection.symm ⇑(v t)).2 = ((γ t).gauge e.isFrame u fun y =>
        Complex.exp (θ t y * Complex.I)).toPair := by
      rw [hv.coe_eq, LinearEquiv.symm_apply_apply]
    have h5 : turnField e.isFrame u (fun y => Complex.exp (θ t y * Complex.I)) (0, 0) = 0 :=
      Prod.ext rfl (funext fun y => zero_mul _)
    have h6 : (fun y => deriv (fun s => Φ s y) t) + (1 : ℝ) • ξ t + κ • (1 : Y → ℝ) = 0 := by
      funext y
      simp [h2, κ]
    have h7 := contMDiff_slice (contMDiff_timeDeriv hΦ) t
    have h8 := contMDiff_slice hξ t
    have h9 := orbitDirection_add_smul (e := e) (u := u) (x := (extendedSection.symm ⇑(v t)).2) h7
      h8 1
    have h10 := orbitDirection_add_smul (e := e) (u := u) (x := (extendedSection.symm ⇑(v t)).2)
      (f := (fun y => deriv (fun s => Φ s y) t) + (1 : ℝ) • ξ t)
      (h7.add (contMDiff_const.mul h8)) (g := 1) contMDiff_const κ
    rw [h3, h4, h5, add_zero, turnedVariation_gaugeDirection_eq hu0, ← hx] at hf
    refine FrameFields.ext' ((LinearEquiv.map_eq_zero_iff extendedSection.symm).1
      (hf.trans (Prod.ext (funext fun y => ?_) ?_)))
    · simpa using h1 t y
    · have h11 : orbitDirection e.isFrame u (extendedSection.symm ⇑(v t)).2
          (fun y => deriv (fun s => Φ s y) t) +
            orbitDirection e.isFrame u (extendedSection.symm ⇑(v t)).2 (ξ t) +
            κ • orbitDirection e.isFrame u (extendedSection.symm ⇑(v t)).2 1 = 0 := by
        rw [h6, h9, one_smul] at h10
        exact h10.symm.trans orbitDirection_zero
      exact h11
  rwa [h5, zero_add] at hfd


/-- **Decaying solutions on the blow-up in Coulomb gauge**: they are solutions of the linearised
equation, up to infinitesimal gauge transformations that do not depend on the time. -/
theorem IsCoulombFlow.exists_isLinearSolution_of_isDecaying
    {x x' : Completion (FrameFields e.isFrame SpinorPair)}
    (hy : IsFlowLine b lam (N 0 ε) x x' fun t => hT.embed 2 (v t)) (hx : J x ≠ 0) (hx' : J x' ≠ 0)
    (hs : s = 1 ∨ s = 0 ∧ (∀ t, (γ t).radius = 0) ∧ V ∈ boundaryVariations)
    {θ₀ θ₁ : Y → ℝ} (hθ₀ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ₀) (hθ₁ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ₁)
    (hl₀ : TendsSmoothly e.toFun atBot θ θ₀) (hl₁ : TendsSmoothly e.toFun atTop θ θ₁)
    (hV : IsDecaying e.isFrame u γ V) (hV0 : linearisedFlow e.isFrame u (q ε) γ V = 0) :
    ∃ (w : ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair)) (f : Y → ℝ),
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧
      IsLinearSolution b lam J (N 0 ε) (fun t => hT.embed 2 (v t)) (fun _ => 0) w ∧
      IsCoulombVariation hT J γ θ v w fun t =>
        V t + gaugeDirection (e := e.toFun) e.isFrame u (γ t) f := by
  obtain ⟨φ, g₀, B, hφ, ⟨C, hC⟩, hm, h2, hg₀, hg₀s, hB⟩ :=
    exists_bounded_turnedVariation hu hu0 hT hγ hv hθ₀ hθ₁ hl₀ hl₁ hV
  have hj := isJetScale_freeOperator hu hu0 hn hT
  have hφt (t : ℝ) := contMDiff_slice hφ t
  have hvd : ContDiff ℝ ∞ fun t => J (hT.embed 2 (v t)) := by
    refine J.contDiff.comp (hj.contDiff_embed ?_ 2)
    rw [funext hv.coe_eq]
    exact isSmoothFamily_coulomb hu hu0 hγ.1 hv.contMDiff
  obtain ⟨μ, M, hμs, hμ, hμg, hμd⟩ := exists_phase_part hy
    (h.apply_embed_path_ne_zero hu0 hγ.2.1 hv 2) hx hx' hvd (hj.contDiff_embed hg₀s 2) hB
  choose j hj' hJ using fun t => h.exists_phase (v t)
  have hg (t : ℝ) : hT.embed 2 (g₀ t + (-μ t) • j t) =
      hT.embed 2 (g₀ t) - μ t • J (hT.embed 2 (v t)) := by
    rw [map_add, map_smul, hJ, neg_smul, sub_eq_add_neg]
  simp only [← hg] at hμg hμd
  have hΦ : FarTopology.InstantonClosed.IsSmoothFamily fun t => φ t + (-μ t) • (1 : Y → ℝ) :=
    hφ.add ((hμs.neg.contMDiff.comp contMDiff_fst).mul contMDiff_const)
  have hgV (t : ℝ) : ⇑(g₀ t + (-μ t) • j t) = extendedSection (fun y => -deriv (fun s => φ s y) t,
      turnedVariation e.isFrame u (γ t) (θ t)
        (V t + gaugeDirection (e := e.toFun) e.isFrame u (γ t) (φ t + (-μ t) • (1 : Y → ℝ)))) := by
    rw [hv.turnedVariation_add_gaugeDirection hu0 _ (hφt t) (g := 1) contMDiff_const,
      FrameFields.coe_add, FrameFields.coe_smul, hg₀, hj', ← map_smul, ← map_add]
    exact congrArg extendedSection (Prod.ext (by simp) rfl)
  have hΦd (t : ℝ) (y : Y) : HasDerivAt (fun s => (φ s + (-μ s) • (1 : Y → ℝ)) y)
      (-(-deriv (fun s => φ s y) t +
        ⟪J (hT.embed 2 (v t)), hT.embed 2 (g₀ t + (-μ t) • j t)⟫)) t := by
    have h3 : (fun s => (φ s + (-μ s) • (1 : Y → ℝ)) y) = (fun s => φ s y) + -μ := by
      funext s
      simp
    rw [h3, neg_add, neg_neg]
    exact (hasDerivAt_timePartial hφ t y).add (hμd t).neg
  have hd := h.hasDerivAt_embed_of_linearisedFlow hu hu0 hq hγ hv hs hV.1 hV0
    (contMDiff_timeDeriv hφ).neg hΦ hgV (fun t y => ?_) fun t y => (hΦd t y).deriv
  · have hcont : Continuous fun t => hT.embed 2 (g₀ t + (-μ t) • j t) :=
      continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
    have hΦt (t : ℝ) := contMDiff_slice hΦ t
    refine ⟨.ofNormedAddCommGroup _ hcont M hμg, φ 0 + (-μ 0) • (1 : Y → ℝ), hΦt 0, fun k t => ?_,
      fun t => g₀ t + (-μ t) • j t, fun t => φ 0 + (-μ 0) • (1 : Y → ℝ) -
        (φ t + (-μ t) • (1 : Y → ℝ)), fun t => rfl, ?_, sub_self _, ?_, fun t y => ?_, fun t => ?_⟩
    · refine ((innerSL ℝ (b k)).hasFDerivAt.comp_hasDerivAt t (hd t)).congr_deriv ?_
      change ⟪b k, _⟫ = ⟪b k, _⟫ - _ * ⟪b k, _⟫
      rw [inner_sub_right, h.inner_embed_freeOperator, inner_sub_right, inner_zero_right]
      have h3 (l a c : ℝ) : -l * a - c = 0 - c - l * a := by ring
      exact h3 _ _ _
    · exact ((hΦt 0).comp contMDiff_snd).sub hΦ
    · refine ⟨C + M + (C + M), fun t y => (abs_sub _ _).trans (add_le_add ?_ ?_)⟩
      all_goals
        refine (abs_add_le _ _).trans (add_le_add (hC _ _) ?_)
        simpa using hμ _
    · rw [hgV, LinearEquiv.symm_apply_apply]
      exact ((hΦd t y).const_sub _).congr_deriv (neg_neg _)
    · have h3 := hv.turnedVariation_add_gaugeDirection hu0 (V t) (hΦt t) (g := φ 0 +
        (-μ 0) • (1 : Y → ℝ) - (φ t + (-μ t) • (1 : Y → ℝ))) ((hΦt 0).sub (hΦt t)) t 1
      rw [one_smul, one_smul, add_sub_cancel] at h3
      rw [hgV, LinearEquiv.symm_apply_apply]
      exact h3.symm
  · have h3 : ∫ z, deriv (fun s => φ s z) t ∂frameVolume e.toFun = 0 :=
      (hasDerivAt_integral e.isFrame hφ t).unique (by
        simp only [hm]
        exact hasDerivAt_const t 0)
    have h4 := h2 t y
    rw [iteratedDeriv_succ, iteratedDeriv_one] at h4
    rw [orbitAdjoint_turnedVariation_gaugeDirection _ _ _ (hφt t), ← h4, integral_neg, h3,
      deriv.fun_neg, neg_zero, add_zero, neg_add_cancel]

end MonopoleFloer
