/-
Solutions of the linearised flow in Coulomb gauge give variations of trajectories on the blow-up.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.LinearOrders
import Canon.Lemmas.MonopoleFloer.BlownUp.CoulombLines
import Canon.Lemmas.MonopoleFloer.BlownUp.CoulombSymmetry
import Canon.Lemmas.MonopoleFloer.BlownUp.DecayingVariations
import Canon.Lemmas.MonopoleFloer.BlownUp.LiftedVariation
import Canon.Lemmas.MonopoleFloer.BlownUp.TangentFlow

/-!
# Variations from solutions in Coulomb gauge

The equation of trajectories, linearised in Coulomb gauge, is an ordinary equation on a Hilbert
space.  Its bounded solutions with a right hand side of compact support are smooth and decay.  So
they are variations of the trajectory on the blow-up, once an infinitesimal gauge transformation
that converges at both ends is added.

## Main definitions and results

* `MonopoleFloer.IsCoulombFlow.exists_hasDerivAt_turnedVariation`: the equation for triples.
* `MonopoleFloer.IsCoulombFlow.eq_linearisedFlow_add`: the equation on the blow-up.
* `MonopoleFloer.IsCoulombVariation hT J γ θ v w V`: the path `w` is the variation `V` in Coulomb
  gauge.
* `MonopoleFloer.IsCoulombFlow.exists_isCoulombVariation`,
  `MonopoleFloer.IsCoulombFlow.exists_isDecaying`: variations from bounded solutions.
* `MonopoleFloer.IsCoulombFlow.isRegularWithin`: if all bounded right hand sides have bounded
  solutions, then the trajectory is regular.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology BoundedContinuousFunction
open Set Manifold MeasureTheory UniformSpace Filter
open FarTopology.InstantonClosed (FrameFields)
open FarTopology.InstantonClosed.Cylinder (IsBddSmooth)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open SemilinearFlow (IsHyperbolicAt IsFlowLine IsLinearSolution linearTerm)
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
  {b : HilbertBasis ι ℝ (Completion (FrameFields e.isFrame SpinorPair))} {lam : ι → ℝ} {s : ℝ}
  {q : P → Field Y → Field Y}
  {N : ℕ → P → Completion (FrameFields e.isFrame SpinorPair) →
    Completion (FrameFields e.isFrame SpinorPair)} (h : IsCoulombFlow hT b lam J s q N)
  {ε : P} {γ : ℝ → BlownUp Y} {θ : ℝ → Y → ℝ} {v : ℝ → FrameFields e.isFrame SpinorPair}

section Equation

variable (hq : IsTame e.isFrame u (q ε)) (hγ : IsSmoothTangentPath (coordinates γ))
  (hc : ∀ t, IsConfiguration e.toFun (γ t))
  (hflow : ∀ t, tangentTimeDeriv (coordinates γ) t = -blownGradient e.isFrame u (q ε) (γ t))
  (hv : IsCoulombPath u γ θ v)

include hu hu0 h hq hγ hc hflow hv

omit [ConnectedSpace Y]

/-- **The equation for triples**: the right hand side of the linearised equation in Coulomb gauge,
in terms of functions and variations. -/
theorem IsCoulombFlow.exists_hasDerivAt_turnedVariation {V : ℝ → Tangent Y}
    (hV : IsTangentAlong e.toFun γ V) {ξ : ℝ → Y → ℝ}
    (hξ : FarTopology.InstantonClosed.IsSmoothFamily ξ)
    {g : ℝ → FrameFields e.isFrame SpinorPair}
    (hg : ∀ t, ⇑(g t) = extendedSection (ξ t, turnedVariation e.isFrame u (γ t) (θ t) (V t)))
    (t : ℝ) : ∃ f : FrameFields e.isFrame SpinorPair,
      extendedSection.symm ⇑f = (fun y => deriv (fun r => ξ r y) t +
          (orbitAdjoint e.isFrame u 0 (turnedVariation e.isFrame u (γ t) (θ t) (V t)) y +
            ∫ z, ξ t z ∂frameVolume e.toFun),
        turnedVariation e.isFrame u (γ t) (θ t) (linearisedFlow e.isFrame u (q ε) γ V t) +
          turnField e.isFrame u (fun y => Complex.exp (θ t y * Complex.I)) (0, (1 - s) •
            (((V t).2.1 - (hessian e.isFrame u (q ε) (γ t) (V t)).2.1) • (γ t).spinor +
              ((γ t).radius - (blownGradient e.isFrame u (q ε) (γ t)).2.1) • (V t).2.2)) +
          orbitDirection e.isFrame u (extendedSection.symm ⇑(v t)).2 (ξ t)) +
        ⟪J (hT.embed 2 (v t)), hT.embed 2 (g t)⟫ •
          (0, orbitDirection e.isFrame u (extendedSection.symm ⇑(v t)).2 1) ∧
      HasDerivAt (fun s => hT.embed 2 (g s)) (hT.embed 2 (f + freeOperator hn (g t)) -
        linearTerm J (N 0 ε) (hT.embed 2 (v t)) (hT.embed 2 (g t))) t := by
  obtain ⟨w', D, h1, h2, h3⟩ := h.exists_fderiv_turnedVariation hu hu0 hγ hc hV hq hflow hv hξ hg t
    rfl rfl
  obtain ⟨j, hj, hJ⟩ := h.exists_phase (v t)
  set κ := ⟪J (hT.embed 2 (v t)), hT.embed 2 (g t)⟫
  have hgs : FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(g t) := by
    rw [funext hg]
    exact isSmoothFamily_extendedSection_iff.2
      ⟨hξ, isSmoothFamily_turnedVariation hu hu0 hγ hV.1 hv.contMDiff⟩
  refine ⟨w' + D + κ • j, ?_, ((isJetScale_freeOperator hu hu0 hn hT).hasDerivAt_embed hgs h1
    2).congr_deriv ?_⟩
  · rw [FrameFields.coe_add, h3, FrameFields.coe_smul, hj, ← map_smul, ← map_add,
      LinearEquiv.symm_apply_apply]
  · have h6 : linearTerm J (N 0 ε) (hT.embed 2 (v t)) (hT.embed 2 (g t)) =
        hT.embed 2 (D + freeOperator hn (g t) + κ • j) := by
      rw [map_add, map_smul, ← h2 0, ← hJ]
      rfl
    rw [h6, ← map_sub]
    exact congrArg _ (by abel)

/-- **The equation on the blow-up** for a solution of the linearised equation in Coulomb gauge. -/
theorem IsCoulombFlow.eq_linearisedFlow_add (hs : s = 1 ∨ ∀ t, (γ t).radius = 0)
    {V : ℝ → Tangent Y} (hV : IsTangentAlong e.toFun γ V) {ξ : ℝ → Y → ℝ}
    (hξ : FarTopology.InstantonClosed.IsSmoothFamily ξ) {g : ℝ → FrameFields e.isFrame SpinorPair}
    (hg : ∀ t, ⇑(g t) = extendedSection (ξ t, turnedVariation e.isFrame u (γ t) (θ t) (V t)))
    {t : ℝ} {W : Tangent Y} (hW : IsTangent e.toFun (γ t) W) {f : FrameFields e.isFrame SpinorPair}
    (hf : ⇑f = extendedSection (0, turnedVariation e.isFrame u (γ t) (θ t) W))
    (hd : HasDerivAt (fun s => hT.embed 2 (g s)) (hT.embed 2 (f + freeOperator hn (g t)) -
      linearTerm J (N 0 ε) (hT.embed 2 (v t)) (hT.embed 2 (g t))) t) :
    W = linearisedFlow e.isFrame u (q ε) γ V t +
      gaugeDirection (e := e.toFun) e.isFrame u (γ t)
        (ξ t + fun _ => ⟪J (hT.embed 2 (v t)), hT.embed 2 (g t)⟫) +
      (0, (1 - s) * ((V t).2.1 - (hessian e.isFrame u (q ε) (γ t) (V t)).2.1), 0) := by
  obtain ⟨f', h5, hd'⟩ := h.exists_hasDerivAt_turnedVariation hu hu0 hq hγ hc hflow hv hV hξ hg t
  rw [hT.embed_injective 2 (sub_left_injective (hd'.unique hd)) |> add_right_cancel] at h5
  replace h5 := congrArg Prod.snd h5
  set κ := ⟪J (hT.embed 2 (v t)), hT.embed 2 (g t)⟫
  rw [hf, LinearEquiv.symm_apply_apply] at h5
  have hx : (extendedSection.symm ⇑(v t)).2 = ((γ t).gauge e.isFrame u fun y =>
      Complex.exp (θ t y * Complex.I)).toPair := by
    rw [hv.coe_eq, LinearEquiv.symm_apply_apply]
  have hξt := FarTopology.InstantonClosed.contMDiff_slice hξ t
  simp only [Prod.snd_add, Prod.smul_snd] at h5
  have h6 : turnField e.isFrame u (fun y => Complex.exp (θ t y * Complex.I)) (0, (1 - s) •
      (((V t).2.1 - (hessian e.isFrame u (q ε) (γ t) (V t)).2.1) • (γ t).spinor +
        ((γ t).radius - (blownGradient e.isFrame u (q ε) (γ t)).2.1) • (V t).2.2)) =
      turnedVariation e.isFrame u (γ t) (θ t)
        (0, (1 - s) * ((V t).2.1 - (hessian e.isFrame u (q ε) (γ t) (V t)).2.1), 0) := by
    refine congrArg (turnField e.isFrame u _) (Prod.ext rfl ?_)
    rcases hs with rfl | hr
    · simp [pushTangent]
    · simp [pushTangent, blownGradient, hr t, mul_smul]
  have hL := (hV.linearisedFlow hu hu0 hq hγ hc hflow).2 t
  have hκ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (ξ t + fun _ => κ) := hξt.add contMDiff_const
  have hG : IsTangent e.toFun (γ t) (gaugeDirection (e := e.toFun) e.isFrame u (γ t)
      (ξ t + fun _ => κ)) :=
    ⟨isSmoothField_gaugeDirection e.isFrame hn (hc t).1 hκ, integral_inner_gaugeDirection _ _⟩
  refine eq_of_turnedVariation_eq (he := e.isFrame) hu0 (hc t)
    (FarTopology.InstantonClosed.contMDiff_slice hv.contMDiff t) hW ?_ ?_
  · have h7 : IsTangent e.toFun (γ t)
        (0, (1 - s) * ((V t).2.1 - (hessian e.isFrame u (q ε) (γ t) (V t)).2.1), 0) :=
      ⟨⟨contMDiff_const, contMDiff_const⟩, by simp⟩
    simpa only [one_smul] using isTangent_add_smul e.isFrame (hc t)
      (isTangent_add_smul e.isFrame (hc t) hL hG 1) h7 1
  · have h7 := orbitDirection_add_smul (e := e) (u := u) (x := (extendedSection.symm ⇑(v t)).2) hξt
      (g := 1) contMDiff_const κ
    have h8 : ξ t + (fun _ => κ) = ξ t + κ • (1 : Y → ℝ) := by
      funext y
      simp
    rw [h5, turnedVariation_add, turnedVariation_add, turnedVariation_gaugeDirection_eq hu0, ← h6,
      ← hx, h8, h7]
    abel

end Equation

variable (hT J γ θ v) in
/-- The path `w` in the Hilbert space is the variation `V` of `γ` in Coulomb gauge: it consists of
smooth triples, whose pairs are `V` up to infinitesimal gauge transformations `F`.  The velocity of
`F` is the function of the triple, up to a constant. -/
def IsCoulombVariation (w : ℝ → Completion (FrameFields e.isFrame SpinorPair))
    (V : ℝ → Tangent Y) : Prop :=
  ∃ (g : ℝ → FrameFields e.isFrame SpinorPair) (F : ℝ → Y → ℝ), (∀ t, hT.embed 2 (g t) = w t) ∧
    FarTopology.InstantonClosed.IsSmoothFamily F ∧ F 0 = 0 ∧ (∃ C, ∀ t y, |F t y| ≤ C) ∧
    (∀ t y, HasDerivAt (fun s => F s y)
      ((extendedSection.symm ⇑(g t)).1 y + ⟪J (hT.embed 2 (v t)), w t⟫) t) ∧
    ∀ t, (extendedSection.symm ⇑(g t)).2 +
      orbitDirection e.isFrame u (extendedSection.symm ⇑(v t)).2 (F t) =
        turnedVariation e.isFrame u (γ t) (θ t) (V t)

/-- **Primitives of decaying functions** as infinitesimal gauge transformations. -/
theorem exists_smooth_primitive (hS : IsJetScale hT)
    (hcore : FurtherProofs.InstantonKnot.HasSmoothCore hT) {r : ℝ} (hr : 0 < r)
    {g : ℝ → FrameFields e.isFrame SpinorPair}
    (hg : g ∈ FurtherProofs.InstantonKnot.weightedPaths hT (-r) r) :
    ∃ F : ℝ → Y → ℝ, FarTopology.InstantonClosed.IsSmoothFamily F ∧ F 0 = 0 ∧
      (∀ t y, HasDerivAt (fun s => F s y) ((extendedSection.symm ⇑(g t)).1 y) t) ∧
      (∃ f, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧ TendsSmoothly e.toFun atBot F f) ∧
      ∃ f, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧ TendsSmoothly e.toFun atTop F f := by
  obtain ⟨G, X, hG, hG0, hG1⟩ := exists_pathPrimitive hcore hr hg
  have hd (n : ℕ) (t : ℝ) : HasDerivAt (fun s => hT.embed n (G s - G 0)) (hT.embed n (g t)) t := by
    simpa only [map_sub] using (hG n t).sub_const (hT.embed n (G 0))
  have hGs : FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(G t - G 0) :=
    (hS.isSmoothFamily_iff hcore).2 fun n => contDiff_infty_iff_deriv.2
      ⟨fun t => (hd n t).differentiableAt, by
        rw [funext fun t => (hd n t).deriv]
        exact contDiff_embed_of_mem hg n⟩
  obtain ⟨h5, -⟩ := isSmoothFamily_triple hGs
  refine ⟨_, h5, ?_, fun t y => ?_, ⟨_, (isSmoothExtended_symm (0 - G 0).contMDiff).1, ?_⟩,
    _, (isSmoothExtended_symm (X - G 0).contMDiff).1, ?_⟩
  · rw [sub_self]
    exact congrArg Prod.fst (map_zero extendedSection.symm)
  · exact (hasDerivAt_components (hS.hasDerivAt_of_coe hGs
      (by simpa only [SolvableOperator.embed_zero] using hd 0 t) y)).1
  · exact (tendsSmoothly_triple (hS.tendsSmoothly fun n => by
      simpa only [map_sub, map_zero] using (hG0 n).sub_const (hT.embed n (G 0)))).1
  · exact (tendsSmoothly_triple (hS.tendsSmoothly fun n => by
      simpa only [map_sub] using (hG1 n).sub_const (hT.embed n (G 0)))).1

omit [T2Space Y] [ConnectedSpace Y] in
/-- **Infinitesimal gauge transformations that converge** decay modulo gauge. -/
theorem IsTrajectory.isDecaying_gaugeDirection_path
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)) {q : Field Y → Field Y}
    {a a' : CriticalClass e.isFrame u q} (hγ : IsTrajectory e.isFrame u q a a' γ) {F : ℝ → Y → ℝ}
    (hF : FarTopology.InstantonClosed.IsSmoothFamily F)
    (h₀ : ∃ f, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧ TendsSmoothly e.toFun atBot F f)
    (h₁ : ∃ f, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧ TendsSmoothly e.toFun atTop F f) :
    IsDecaying e.isFrame u γ fun t => gaugeDirection (e := e.toFun) e.isFrame u (γ t) (F t) := by
  have hFt (t : ℝ) := FarTopology.InstantonClosed.contMDiff_slice hF t
  have key {l : Filter ℝ} {c : BlownUp Y} (hc : IsConfiguration e.toFun c)
      (hl : TendsToPoint e.toFun l γ c) {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
      (hFf : TendsSmoothly e.toFun l F f) : ∃ c w, TendsToPoint e.toFun l γ c ∧
        IsOrbitTangent e.isFrame u c w ∧ TendsToTangent e.toFun l
          (fun t => gaugeDirection (e := e.toFun) e.isFrame u (γ t) (F t)) w := by
    have h := tendsToField_orbitDirection hn (z := fun t => ((γ t).form, (γ t).spinor))
      (fun t => (hγ.2.1 t).1) hc.1 ⟨hl.1, hl.2.2⟩ hFt hf hFf
    exact ⟨c, _, hl, ⟨f, hf, rfl⟩, h.1, tendsto_const_nhds, h.2⟩
  obtain ⟨c, hc, hl⟩ := hγ.2.2.2.1
  obtain ⟨c', hc', hl'⟩ := hγ.2.2.2.2
  obtain ⟨f, hf, hFf⟩ := h₀
  obtain ⟨f', hf', hFf'⟩ := h₁
  exact ⟨⟨⟨isSmoothFamily_orbitDirection hn hγ.1.1 hF, contDiff_const⟩, fun t =>
    ⟨isSmoothField_gaugeDirection e.isFrame hn (hγ.2.1 t).1 (hFt t),
      integral_inner_gaugeDirection _ _⟩⟩, key hc.1.1 hl hf hFf, key hc'.1.1 hl' hf' hFf'⟩

variable (hq : ∀ ε, IsTame e.isFrame u (q ε)) {x x' : Completion (FrameFields e.isFrame SpinorPair)}
  (hγ : ∃ a a', IsTrajectory e.isFrame u (q ε) a a' γ) (hv : IsCoulombPath u γ θ v)
  (hy : IsFlowLine b lam (N 0 ε) x x' fun t => hT.embed 2 (v t))
  (hx : IsHyperbolicAt b lam J (N 0 ε) x) (hx' : IsHyperbolicAt b lam J (N 0 ε) x')

include hu hu0 h hq hγ hv hy hx hx'

/-- **Variations from bounded solutions**: a bounded solution in Coulomb gauge, whose right hand
side is a variation with compact support, is a decaying solution on the blow-up.  Here `T` consists
of all variations, or of those inside the boundary. -/
theorem IsCoulombFlow.exists_isCoulombVariation {T : Set (ℝ → Tangent Y)}
    (hs : s = 1 ∧ T = univ ∨ s = 0 ∧ (∀ t, (γ t).radius = 0) ∧ T = boundaryVariations)
    {W : ℝ → Tangent Y} (hW : W ∈ T) (hWγ : IsTangentAlong e.toFun γ W)
    (hWR : ∃ R : ℝ, ∀ t, R ≤ |t| → W t = 0) {f : ℝ → FrameFields e.isFrame SpinorPair}
    (hf : ∀ t, ⇑(f t) = extendedSection (0, turnField e.isFrame u
      (fun y => Complex.exp (θ t y * Complex.I))
      (pushTangent ⟨(γ t).form, 1 + (γ t).radius, (γ t).spinor⟩ (W t))))
    {w : ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair)}
    (hw : IsLinearSolution b lam J (N 0 ε) (fun t => hT.embed 2 (v t)) (fun t => hT.embed 2 (f t))
      w) :
    ∃ V ∈ T, IsDecaying e.isFrame u γ V ∧ linearisedFlow e.isFrame u (q ε) γ V = W ∧
      IsCoulombVariation hT J γ θ v w V := by
  obtain ⟨a, a', hγt⟩ := hγ
  obtain ⟨R, hR⟩ := hWR
  have hS := isJetScale_freeOperator hu hu0 hn hT
  have hcore := hasSmoothCore_freeOperator hu hu0 hn hT
  have hsc := h.isScaleField ε
  have hyU := h.apply_embed_path_ne_zero hu0 hγt.2.1 hv 2
  have hp := hsc.isBddFieldPath hy hyU hx.2.1 hx'.2.1
  obtain ⟨X, X', -, -, hlim⟩ := hsc.exists_limits hy hyU hx.2.1 hx'.2.1 hcore
  have hfs : FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(f t) := by
    rw [funext hf]
    exact isSmoothFamily_extendedSection_iff.2 ⟨contMDiff_const,
      isSmoothFamily_turnedVariation hu hu0 hγt.1 hWγ.1 hv.contMDiff⟩
  have hf0 (t : ℝ) (ht : R ≤ |t|) : f t = 0 := FrameFields.ext' <| by
    rw [hf, hR t ht]
    exact extendedSection_turnedVariation_zero _ _
  obtain ⟨r, hr, g, hg, hgw, hd⟩ := hsc.exists_hasDerivAt_embed hy hyU hx.2.1 hx'.2.1
    h.apply_inclusion hcore h.exists_finset hx hx' (hS.contDiff_embed hfs) hf0 hw
  have hgs : FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(g t) :=
    (hS.isSmoothFamily_iff hcore).2 (contDiff_embed_of_mem hg)
  obtain ⟨hξ, hk⟩ := isSmoothFamily_triple hgs
  obtain ⟨V, hV, hVk⟩ := exists_turnedVariation_eq (he := e.isFrame) hγt.2.1 hv.contMDiff hu hu0
    hγt.1 hk
  have hgV (t : ℝ) : ⇑(g t) = extendedSection ((extendedSection.symm ⇑(g t)).1,
      turnedVariation e.isFrame u (γ t) (θ t) (V t)) := by
    rw [hVk]
    exact (extendedSection.apply_symm_apply _).symm
  have hE (t : ℝ) := h.eq_linearisedFlow_add hu hu0 (hq ε) hγt.1 hγt.2.1 hγt.2.2.1 hv
    (hs.imp And.left fun h => h.2.1) hV hξ hgV (hWγ.2 t) (hf t) (hd t)
  have hG (t : ℝ) : (extendedSection.symm ⇑(v t)).2 = ((γ t).gauge e.isFrame u fun y =>
      Complex.exp (θ t y * Complex.I)).toPair := by
    rw [hv.coe_eq, LinearEquiv.symm_apply_apply]
  -- the variation tends to zero
  have hVlim {l : Filter ℝ} [l.IsCountablyGenerated] (hl : l ≤ cocompact ℝ) {c : BlownUp Y}
      (hc : IsConfiguration e.toFun c) (hlc : TendsToPoint e.toFun l γ c)
      {X : FrameFields e.isFrame SpinorPair}
      (hX : ∀ n, Tendsto (fun t => hT.embed n (v t)) l (𝓝 (hT.embed n X))) :
      TendsToTangent e.toFun l V 0 := by
    have h6 : ∀ n, Tendsto (fun t => hT.embed n (g t)) l (𝓝 (hT.embed n 0)) := fun n => by
      obtain ⟨C, -, hC⟩ := exists_norm_embed_le_exp hr hg n
      rw [map_zero]
      refine squeeze_zero_norm hC ?_
      have h7 : Tendsto (fun t : ℝ => -r * |t|) l atBot :=
        ((tendsto_norm_cocompact_atTop (E := ℝ)).mono_left hl).const_mul_atTop_of_neg
          (neg_lt_zero.2 hr)
      simpa using (Real.tendsto_exp_atBot.comp h7).const_mul C
    have h7 := (tendsSmoothly_triple (hS.tendsSmoothly h6)).2
    have h8 := (tendsSmoothly_triple (hS.tendsSmoothly hX)).2
    simp only [hG] at h8
    simp only [← hVk, FrameFields.coe_zero, map_zero] at h7
    exact tendsToTangent_zero (he := e.isFrame) hγt.2.1 hv.contMDiff hn hu0 hc hlc
      (isSmoothExtended_symm X.contMDiff).2 h8 hV h7
  obtain ⟨c, hc, hl⟩ := hγt.2.2.2.1
  obtain ⟨c', hc', hl'⟩ := hγt.2.2.2.2
  have hV0 := hVlim atBot_le_cocompact hc.1.1 hl fun n => (hlim n).1
  have hz (c : BlownUp Y) : gaugeDirection (e := e.toFun) e.isFrame u c 0 = 0 := by
    have h := orbitDirection_zero (he := e.isFrame) (u := u) (x := (c.form, c.spinor))
    exact Prod.ext (congrArg Prod.fst h :) (Prod.ext rfl (congrArg Prod.snd h :))
  have hVd : IsDecaying e.isFrame u γ V := ⟨hV, ⟨c, 0, hl, ⟨0, contMDiff_const, (hz c).symm⟩, hV0⟩,
    c', 0, hl', ⟨0, contMDiff_const, (hz c').symm⟩,
      hVlim atTop_le_cocompact hc'.1.1 hl' fun n => (hlim n).2⟩
  -- inside the boundary it has no normal part
  obtain ⟨hVT, hN⟩ : V ∈ T ∧ ∀ t, (1 - s) * ((V t).2.1 -
      (hessian e.isFrame u (q ε) (γ t) (V t)).2.1) = 0 := by
    rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, hr, rfl⟩
    · exact ⟨mem_univ _, fun t => by rw [sub_self, zero_mul]⟩
    · have h1 (t : ℝ) : deriv (fun s => (V s).2.1) t = -(V t).2.1 := by
        have h2 := congrArg (fun v : Tangent Y => v.2.1) (hE t)
        have h3 : (W t).2.1 = 0 := hW t
        simp only [h3, linearisedFlow, tangentTimeDeriv, gaugeDirection, Prod.snd_add,
          Prod.fst_add] at h2
        linarith
      have h2 (t : ℝ) : HasDerivAt (fun s => Real.exp s * (V s).2.1) 0 t :=
        ((Real.hasDerivAt_exp t).mul ((hV.1.2.differentiable (by simp) t).hasDerivAt)).congr_deriv
          (by rw [h1]; ring)
      have h3 : Tendsto (fun s => Real.exp s * (V s).2.1) atBot (𝓝 0) := by
        simpa using Real.tendsto_exp_atBot.mul hV0.2.1
      have h4 (t : ℝ) : (V t).2.1 = 0 := by
        have h5 (s : ℝ) : Real.exp s * (V s).2.1 = Real.exp t * (V t).2.1 :=
          is_const_of_deriv_eq_zero (fun s => (h2 s).differentiableAt) (fun s => (h2 s).deriv) s t
        simp only [h5] at h3
        exact (mul_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds h3)).resolve_left
          (Real.exp_pos t).ne'
      exact ⟨h4, fun t => by simp [hessian, blownGradient, BlownUp.move, hr, h4]⟩
  -- the infinitesimal gauge transformations
  let E : FrameFields e.isFrame SpinorPair := .mk e.isFrame (extendedSection ((1, 0) : Extended Y))
    (contMDiff_extendedSection ⟨contMDiff_const, contMDiff_const, contMDiff_const⟩)
  have hκ : (fun t => ⟪J (hT.embed 2 (v t)), hT.embed 2 (g t)⟫ • E) ∈
      FurtherProofs.InstantonKnot.weightedPaths hT (-r) r := fun n j => by
    refine Eq.mp (congrArg (IsBddSmooth j) (funext fun t => ?_)) ((((hp 2 j).map J).bilinear
      (hg 2 j) (innerSL ℝ)).map (ContinuousLinearMap.toSpanSingleton ℝ (hT.embed n E)))
    simp only [map_smul, ContinuousLinearMap.toSpanSingleton_apply, smul_smul]
    rfl
  obtain ⟨F, hF, hF0, hFd, hFb, hFt⟩ := exists_smooth_primitive hS hcore hr (add_mem hg hκ)
  have hFd' (t : ℝ) : (fun y => deriv (fun s => F s y) t) = (extendedSection.symm ⇑(g t)).1 +
      fun _ => ⟪J (hT.embed 2 (v t)), hT.embed 2 (g t)⟫ := by
    funext y
    refine (hFd t y).deriv.trans ?_
    rw [Pi.add_apply, FrameFields.coe_add, FrameFields.coe_smul, map_add, map_smul,
      show ⇑E = extendedSection ((1, 0) : Extended Y) from rfl, LinearEquiv.symm_apply_apply]
    simp
  have hGd := hγt.isDecaying_gaugeDirection_path hn hF hFb hFt
  refine ⟨fun t => V t + gaugeDirection (e := e.toFun) e.isFrame u (γ t) (F t), ?_,
    hVd.add hn hγt hGd, ?_, g, F, hgw, hF, hF0, ?_, fun t y => ?_, fun t => ?_⟩
  · rcases hs with ⟨-, rfl⟩ | ⟨-, -, rfl⟩
    · exact mem_univ _
    · exact fun t => (add_zero _).trans (hVT t)
  · rw [linearisedFlow_add hu hu0 (hq ε) (fun t => (hγt.2.1 t).1) hV.1 hGd.1.1]
    funext t
    rw [Pi.add_apply, linearisedFlow_gaugeDirection_path hu hu0 (hq ε) hγt.1 hγt.2.2.1 hF, hFd',
      hE t, hN]
    exact (add_zero _).symm
  · obtain ⟨f, hf, hFf⟩ := hFb
    obtain ⟨f', hf', hFf'⟩ := hFt
    exact exists_norm_le_of_eventually hF.continuous hf.continuous hf'.continuous
      (hFf [] 1 one_pos) (hFf' [] 1 one_pos)
  · rw [← hgw]
    have h1 := (hFd t y).differentiableAt.hasDerivAt
    rwa [congrFun (hFd' t) y] at h1
  · rw [turnedVariation_add, turnedVariation_gaugeDirection_eq hu0, ← hG, hVk]

/-- **Variations from bounded solutions**, at time zero. -/
theorem IsCoulombFlow.exists_isDecaying {T : Set (ℝ → Tangent Y)}
    (hs : s = 1 ∧ T = univ ∨ s = 0 ∧ (∀ t, (γ t).radius = 0) ∧ T = boundaryVariations)
    {W : ℝ → Tangent Y} (hW : W ∈ T) (hWγ : IsTangentAlong e.toFun γ W)
    (hWR : ∃ R : ℝ, ∀ t, R ≤ |t| → W t = 0) {f : ℝ → FrameFields e.isFrame SpinorPair}
    (hf : ∀ t, ⇑(f t) = extendedSection (0, turnField e.isFrame u
      (fun y => Complex.exp (θ t y * Complex.I))
      (pushTangent ⟨(γ t).form, 1 + (γ t).radius, (γ t).spinor⟩ (W t))))
    {w : ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair)}
    (hw : IsLinearSolution b lam J (N 0 ε) (fun t => hT.embed 2 (v t)) (fun t => hT.embed 2 (f t))
      w) :
    ∃ h ∈ T, IsDecaying e.isFrame u γ h ∧ linearisedFlow e.isFrame u (q ε) γ h = W ∧
      ∃ (ξ : Y → ℝ) (z : FrameFields e.isFrame SpinorPair), w 0 = hT.embed 2 z ∧
        ⇑z = extendedSection (ξ, turnField e.isFrame u (fun y => Complex.exp (θ 0 y * Complex.I))
          (pushTangent ⟨(γ 0).form, 1 + (γ 0).radius, (γ 0).spinor⟩ (h 0))) := by
  obtain ⟨h₁, h1, h2, h3, g, F, hg, -, hF0, -, -, h4⟩ :=
    h.exists_isCoulombVariation hu hu0 hq hγ hv hy hx hx' hs hW hWγ hWR hf hw
  refine ⟨h₁, h1, h2, h3, (extendedSection.symm ⇑(g 0)).1, g 0, (hg 0).symm, ?_⟩
  have h5 := h4 0
  rw [hF0, orbitDirection_zero, add_zero] at h5
  exact (extendedSection.apply_symm_apply _).symm.trans
    (congrArg extendedSection (Prod.ext rfl h5))

/-- **Onto in the Hilbert space gives regular trajectories**: if in some order the linearised
equation in Coulomb gauge has a bounded solution for each bounded right hand side, then the
trajectory is regular on the blow-up, or inside the boundary. -/
theorem IsCoulombFlow.isRegularWithin {n : ℕ}
    (hr : ∀ f : ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair),
      ∃ w : ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair),
        IsLinearSolution b lam J (N n ε) (fun t => hT.embed (2 + n) (v t)) f w) :
    (s = 1 → IsRegularWithin e.isFrame u (q ε) univ γ) ∧
      (s = 0 → (∀ t, (γ t).radius = 0) →
        IsRegularWithin e.isFrame u (q ε) boundaryVariations γ) := by
  have key {T : Set (ℝ → Tangent Y)}
      (hs : s = 1 ∧ T = univ ∨ s = 0 ∧ (∀ t, (γ t).radius = 0) ∧ T = boundaryVariations) :
      IsRegularWithin e.isFrame u (q ε) T γ := fun W hW hWγ hWR => by
    obtain ⟨a, a', hγt⟩ := hγ
    let F (t : ℝ) : Extended Y := (0, turnedVariation e.isFrame u (γ t) (θ t) (W t))
    have hF : FarTopology.InstantonClosed.IsSmoothFamily fun t => extendedSection (F t) :=
      isSmoothFamily_extendedSection_iff.2 ⟨contMDiff_const,
        isSmoothFamily_turnedVariation hu hu0 hγt.1 hWγ.1 hv.contMDiff⟩
    let f (t : ℝ) : FrameFields e.isFrame SpinorPair :=
      .mk e.isFrame _ (FarTopology.InstantonClosed.contMDiff_slice hF t)
    have hc : Continuous fun t => hT.embed (2 + n) (f t) :=
      ((isJetScale_freeOperator hu hu0 hn hT).contDiff_embed hF (2 + n)).continuous
    obtain ⟨R, hR⟩ := hWR
    have hf0 (t : ℝ) (ht : t ∉ Icc (-R) R) : hT.embed (2 + n) (f t) = 0 := by
      have h0 : W t = 0 := hR t (le_of_not_gt fun h => ht (abs_le.1 h.le))
      refine (congrArg (hT.embed (2 + n)) (FrameFields.ext' ?_)).trans (map_zero _)
      exact (congrArg (fun w => extendedSection (0, turnedVariation e.isFrame u (γ t) (θ t) w))
        h0).trans (extendedSection_turnedVariation_zero _ _)
    obtain ⟨C, hC⟩ := (HasCompactSupport.intro isCompact_Icc hf0).exists_bound_of_continuous hc
    obtain ⟨w₀, hw₀⟩ := hr (.ofNormedAddCommGroup _ hc C hC)
    obtain ⟨hJ, hNJ, hJR, -, -⟩ := h.isCircleAction hu hu0 hq
    obtain ⟨w, -, hw, -⟩ := (h.isScaleField ε).exists_isLinearSolution_zero hy
      (h.apply_embed_path_ne_zero hu0 hγt.2.1 hv 2) hx.2.1 hx'.2.1 hJR hJ h.exists_finset
      (fun x hx => hx) (fun n θ x hx => ⟨fun h0 => hx (norm_eq_zero.1 (by
        rw [← hJ.norm_rotate θ, hJ.rotate_comm, h0, norm_zero])), hNJ n ε θ x hx⟩) hw₀
    simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup, hT.inclusion_pow_embed] at hw
    obtain ⟨V, hV, hVd, hVW, -⟩ := h.exists_isDecaying hu hu0 hq ⟨a, a', hγt⟩ hv hy hx hx' hs hW hWγ
      ⟨R, hR⟩ (f := f) (fun _ => rfl) hw
    exact ⟨V, hV, hVd, hVW⟩
  exact ⟨fun hs => key (.inl ⟨hs, rfl⟩), fun hs hr => key (.inr ⟨hs, hr, rfl⟩)⟩

end MonopoleFloer
