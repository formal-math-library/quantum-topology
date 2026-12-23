/-
Trajectories on the blow-up are flow lines of a semilinear flow.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.CoulombGauge
import Canon.Lemmas.MonopoleFloer.BlownUp.CoulombVelocity
import Canon.Lemmas.MonopoleFloer.BlownUp.MovingGauge
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.SmoothLimits

/-!
# Trajectories as flow lines

Every trajectory on the blow-up is moved into Coulomb gauge by gauge transformations `exp (i θ)`
which converge at both ends.  There it is a flow line of a semilinear flow in a Hilbert space.

## Main results

* `MonopoleFloer.IsCoulombPath.tendsto_embed`: the limits in every order.
* `MonopoleFloer.IsTrajectory.exists_isCoulombPath`: trajectories in Coulomb gauge.
* `MonopoleFloer.IsCoulombFlow.isSolution_embed`,
  `MonopoleFloer.IsCoulombFlow.exists_isFlowLine`: trajectories are flow lines.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory UniformSpace Filter
open FarTopology.InstantonClosed (FrameFields)
open FarTopology.InstantonClosed.Cylinder (IsSolution)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open SemilinearFlow (IsFlowLine)
open FurtherProofs.MonopoleKnot hiding IsFlowLine

noncomputable section

namespace MonopoleFloer

/-- The pair of a configuration is smooth. -/
theorem IsConfiguration.isSmoothField_toPair {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
    [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x} {c : BlownUp Y}
    (hc : IsConfiguration e c) : IsSmoothField c.toPair :=
  ⟨hc.1.1, ((1 + c.radius) • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hc.1.2⟩

/-- Triples that converge, value by value with all derivatives, have sections that converge. -/
theorem tendsSmoothly_extendedSection {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {l : Filter ℝ}
    {w : ℝ → Extended Y} {x : Extended Y} (hw : ∀ t, IsSmoothExtended (w t))
    (hx : IsSmoothExtended x) (h : TendsSmoothly e l (fun t => (w t).1) x.1)
    (h' : TendsToField e l (fun t => (w t).2) x.2) :
    TendsSmoothly e l (fun t => extendedSection (w t)) (extendedSection x) := by
  have hs {w : Extended Y} (hw : IsSmoothExtended w) :
      ContMDiff (𝓡 3) 𝓘(ℝ, (Fin 3 → ℝ) × ℍ[ℝ]) ∞ fun y => (w.2.1 y, w.2.2 y) :=
    hw.2.1.prodMk_space hw.2.2
  refine (tendsSmoothly_iff_isSupClose he (fun t => contMDiff_extendedSection (hw t))
    (contMDiff_extendedSection hx)).2 fun k => ?_
  have h1 := (tendsSmoothly_iff_isSupClose he (fun t => (hw t).2.1) hx.2.1).1 h'.1 k
  have h2 := (tendsSmoothly_iff_isSupClose he (fun t => (hw t).2.2) hx.2.2).1 h'.2 k
  have h3 := (tendsSmoothly_iff_isSupClose he (fun t => (hw t).1) hx.1).1 h k
  exact (h3.prodMk he (fun t => (hw t).1) (fun _ => hx.1) (fun t => hs (hw t)) (fun _ => hs hx)
    (h1.prodMk he (fun t => (hw t).2.1) (fun _ => hx.2.1) (fun t => (hw t).2.2) (fun _ => hx.2.2)
      h2)).clm he (fun t => (hw t).1.prodMk_space (hs (hw t))) (fun _ => hx.1.prodMk_space (hs hx))
        (extendedValue : ℝ × (Fin 3 → ℝ) × ℍ[ℝ] →L[ℝ] SpinorPair)

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)}

/-- **The limits in Coulomb gauge** of a path which converges, if the gauge transformations do. -/
theorem IsCoulombPath.tendsto_embed (hj : IsJetScale hT) {γ : ℝ → BlownUp Y}
    {θ : ℝ → Y → ℝ} {v : ℝ → FrameFields e.isFrame SpinorPair} (hv : IsCoulombPath u γ θ v)
    (hγ : ∀ t, IsConfiguration e.toFun (γ t)) {l : Filter ℝ} {c : BlownUp Y} {θ₀ : Y → ℝ}
    (hc : IsConfiguration e.toFun c) (hθ₀ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ₀)
    (h : TendsToPoint e.toFun l γ c) (hl : TendsSmoothly e.toFun l θ θ₀)
    (hd : TendsSmoothly e.toFun l (fun t y => deriv (fun s => θ s y) t) 0)
    {x : FrameFields e.isFrame SpinorPair} (hx : ⇑x = extendedSection (0, (c.gauge e.isFrame u
      fun y => Complex.exp (θ₀ y * Complex.I)).toPair)) (n : ℕ) :
    Tendsto (fun t => hT.embed n (v t)) l (𝓝 (hT.embed n x)) := by
  have hg {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
      (fun y => Complex.exp (f y * Complex.I)) ∈ gaugeGroup Y := by
    simpa only [one_mul] using exp_mem_gaugeGroup hf 1
  have hs (t : ℝ) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (θ t) :=
    hv.contMDiff.comp (contMDiff_const (c := t).prodMk contMDiff_id)
  have h1 : TendsToField e.toFun l (fun t => (γ t).toPair) c.toPair :=
    tendsToField_blowDown e.isFrame (γ := fun t => ⟨(γ t).form, 1 + (γ t).radius, (γ t).spinor⟩)
      (c := ⟨c.form, 1 + c.radius, c.spinor⟩) (fun t => (hγ t).1) hc.1
      ⟨h.1, h.2.1.const_add 1, h.2.2⟩
  have h2 := tendsToField_gaugeField e.isFrame hn (fun t => hg (hs t)) (hg hθ₀)
    (isSupClose_exp e.isFrame hs hθ₀ ((tendsSmoothly_iff_isSupClose e.isFrame hs hθ₀).1 hl))
    (fun t => (hγ t).isSmoothField_toPair) hc.isSmoothField_toPair h1
  have hw (t : ℝ) := isSmoothExtended_symm (v t).contMDiff
  have hx' := isSmoothExtended_symm x.contMDiff
  simp only [hv.coe_eq, hx, LinearEquiv.symm_apply_apply] at hw hx'
  refine hj.tendsto_embed ?_ n
  rw [hx, funext hv.coe_eq]
  refine tendsSmoothly_extendedSection e.isFrame hw hx' ?_ ?_
  · have h3 := tendsSmoothly_smul e.isFrame (g := 0) (fun t => by simpa using (hw t).1.neg)
      contMDiff_const (tendsto_const_nhds (x := (-1 : ℝ))) hd
    simp only [neg_one_smul, neg_zero] at h3
    exact h3
  · simpa only [toPair_gauge] using h2

variable [T2Space Y] [ConnectedSpace Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

include hu hu0 in
/-- **Trajectories in Coulomb gauge** converge in every order. -/
theorem IsTrajectory.exists_isCoulombPath {q : Field Y → Field Y} (hq : IsTame e.isFrame u q)
    {a a' : CriticalClass e.isFrame u q} {γ : ℝ → BlownUp Y}
    (hγ : IsTrajectory e.isFrame u q a a' γ) :
    ∃ (θ : _) (v : ℝ → FrameFields e.isFrame SpinorPair) (c c' : BlownUp Y)
      (x x' : FrameFields e.isFrame SpinorPair), IsCoulombPath u γ θ v ∧
      (∀ t, ∫ y, θ t y ∂frameVolume e.toFun = 0) ∧
      (∀ t y, iteratedDeriv 2 (fun s => θ s y) t = orbitAdjoint e.isFrame u 0
        (fun y k => (γ t).form y k - 2 * frameDeriv e.toFun k (θ t) y, 0) y) ∧
      a.IsRepresentedBy e.isFrame u q c ∧ a'.IsRepresentedBy e.isFrame u q c' ∧
      ⇑x = extendedSection (0, c.toPair) ∧ ⇑x' = extendedSection (0, c'.toPair) ∧
      ∀ n, Tendsto (fun t => hT.embed n (v t)) atBot (𝓝 (hT.embed n x)) ∧
        Tendsto (fun t => hT.embed n (v t)) atTop (𝓝 (hT.embed n x')) := by
  obtain ⟨hγs, hγc, hγf, ⟨c₀, hc₀, h₀⟩, ⟨c₁, hc₁, h₁⟩⟩ := hγ
  obtain ⟨θ, θ₀, θ₁, hθ, hθ₀, hθ₁, hl₀, hl₁, hd₀, hd₁, hm, h2⟩ := exists_coulombGauge hu hu0
    (a := fun t => (γ t).form) hγs.1.1 hc₀.1.1.1.1 hc₁.1.1.1.1 h₀.1 h₁.1
  have hg {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
      (fun y => Complex.exp (f y * Complex.I)) ∈ gaugeGroup Y := by
    simpa only [one_mul] using exp_mem_gaugeGroup hf 1
  have hj := isJetScale_freeOperator hu hu0 hn hT
  have hE := isSmoothFamily_coulomb (e := e) hu hu0 hγs hθ
  set v : ℝ → FrameFields e.isFrame SpinorPair := fun t =>
    .mk e.isFrame _ (FarTopology.InstantonClosed.contMDiff_slice hE t)
  have hv : IsCoulombPath u γ θ v := ⟨hθ, fun _ => rfl⟩
  have hp {c : BlownUp Y} (hc : IsConfiguration e.toFun c) {f : Y → ℝ}
      (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) := (hc.gauge hn (hg hf) hu0).isSmoothField_toPair
  exact ⟨θ, v, _, _, pairSection e.isFrame (hp hc₀.1.1 hθ₀),
    pairSection e.isFrame (hp hc₁.1.1 hθ₁), hv, hm, h2, hc₀.gauge hu hu0 hq (hg hθ₀),
    hc₁.gauge hu hu0 hq (hg hθ₁), rfl, rfl, fun n =>
      ⟨hv.tendsto_embed hj hγc hc₀.1.1 hθ₀ h₀ hl₀ hd₀ rfl n,
        hv.tendsto_embed hj hγc hc₁.1.1 hθ₁ h₁ hl₁ hd₁ rfl n⟩⟩

variable {J : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
    Completion (FrameFields e.isFrame SpinorPair)}
  {ι P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {b : HilbertBasis ι ℝ (Completion (FrameFields e.isFrame SpinorPair))} {lam : ι → ℝ} {s : ℝ}
  {q : P → Field Y → Field Y}
  {N : ℕ → P → Completion (FrameFields e.isFrame SpinorPair) →
    Completion (FrameFields e.isFrame SpinorPair)} (h : IsCoulombFlow hT b lam J s q N)

include h

omit [T2Space Y] [ConnectedSpace Y] in
/-- The free operator in the coefficients of the basis. -/
theorem IsCoulombFlow.inner_embed_freeOperator (k : ι) (n : ℕ)
    (v : FrameFields e.isFrame SpinorPair) :
    ⟪b k, hT.embed n (freeOperator hn v)⟫ = -lam k * ⟪b k, hT.embed n v⟫ := by
  obtain ⟨x, hx, h1⟩ := h.exists_eigenvector k
  rw [hx, SolvableOperator.embed_apply, SolvableOperator.embed_apply, Completion.inner_coe,
    Completion.inner_coe, ← hT.apply_shiftEquiv_pow, ← hT.isSymmetric, h1, real_inner_smul_left]

variable (hq : ∀ ε, IsTame e.isFrame u (q ε)) {ε : P} {γ : ℝ → BlownUp Y}

include hu hu0 hq

omit [ConnectedSpace Y] in
/-- **Trajectories in Coulomb gauge** solve the equation of the semilinear flow. -/
theorem IsCoulombFlow.isSolution_embed {a a' : CriticalClass e.isFrame u (q ε)}
    (hγ : IsTrajectory e.isFrame u (q ε) a a' γ) (hs : s = 1 ∨ ∀ t, (γ t).radius = 0)
    {θ : ℝ → Y → ℝ} {v : ℝ → FrameFields e.isFrame SpinorPair} (hv : IsCoulombPath u γ θ v)
    (hm : ∀ t, ∫ y, deriv (fun s => θ s y) t ∂frameVolume e.toFun = 0)
    (h2 : ∀ t y, iteratedDeriv 2 (fun s => θ s y) t = orbitAdjoint e.isFrame u 0
      (fun y k => (γ t).form y k - 2 * frameDeriv e.toFun k (θ t) y, 0) y) :
    IsSolution b lam (fun t => -N 0 ε (hT.embed 2 (v t))) fun t => hT.embed 2 (v t) := fun k t => by
  have hj := isJetScale_freeOperator hu hu0 hn hT
  have hE : FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(v t) := by
    rw [funext hv.coe_eq]
    exact isSmoothFamily_coulomb hu hu0 hγ.1 hv.contMDiff
  obtain ⟨w, hw, hN⟩ := h.exists_value ε (v t) (hv.spinor_ne_zero hn hu0 hγ.2.1 t)
  have h1 := hj.hasDerivAt_embed hE (v := -w)
    (fun y => (hv.hasDerivAt_of_integral_deriv hu hu0 (hq ε) hγ.1 hγ.2.1 (hγ.2.2.1 t) hs (hm t)
      (h2 t) y).congr_deriv (congrArg Neg.neg (congrFun hw y).symm)) 2
  refine ((hasDerivAt_const t (b k)).inner ℝ h1).congr_deriv ?_
  have h3 : N 0 ε (hT.embed 2 (v t)) = hT.embed 2 (w + freeOperator hn (v t)) := hN 0
  beta_reduce
  rw [h3, map_add, inner_zero_left, inner_neg_right, inner_add_right, h.inner_embed_freeOperator,
    map_neg, inner_neg_right]
  ring

/-- **Trajectories are flow lines** in Coulomb gauge. -/
theorem IsCoulombFlow.exists_isFlowLine {a a' : CriticalClass e.isFrame u (q ε)}
    (hγ : IsTrajectory e.isFrame u (q ε) a a' γ) (hs : s = 1 ∨ ∀ t, (γ t).radius = 0) :
    ∃ (θ : _) (v : _) (c c' : BlownUp Y) (x x' : FrameFields e.isFrame SpinorPair),
      IsCoulombPath u γ θ v ∧ a.IsRepresentedBy e.isFrame u (q ε) c ∧
      a'.IsRepresentedBy e.isFrame u (q ε) c' ∧ ⇑x = extendedSection (0, c.toPair) ∧
      ⇑x' = extendedSection (0, c'.toPair) ∧
      IsFlowLine b lam (N 0 ε) (hT.embed 2 x) (hT.embed 2 x') fun t => hT.embed 2 (v t) := by
  obtain ⟨θ, v, c, c', x, x', hv, hm, h2, hc, hc', hx, hx', hl⟩ :=
    hγ.exists_isCoulombPath hu hu0 (hT := hT) (hq ε)
  have hj := isJetScale_freeOperator hu hu0 hn hT
  have hE : FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(v t) := by
    rw [funext hv.coe_eq]
    exact isSmoothFamily_coulomb hu hu0 hγ.1 hv.contMDiff
  exact ⟨θ, v, c, c', x, x', hv, hc, hc', hx, hx', hj.continuous_embed hE 2,
    h.isSolution_embed hu hu0 hq hγ hs hv (fun t =>
      (hasDerivAt_integral e.isFrame hv.contMDiff t).unique (by
        simp only [hm]
        exact hasDerivAt_const t 0)) h2, (hl 2).1, (hl 2).2⟩

end MonopoleFloer
