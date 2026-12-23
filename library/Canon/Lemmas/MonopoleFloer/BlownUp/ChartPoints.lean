/-
The trajectories of a chart of flow lines as points of a family.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.FlowVariation
import Canon.Lemmas.MonopoleFloer.BlownUp.BlownPerturbation
import Canon.Lemmas.MonopoleFloer.BlownUp.CoulombSolutions
import Canon.Lemmas.MonopoleFloer.BlownUp.CoulombSymmetry
import Canon.Lemmas.MonopoleFloer.BlownUp.Phase
import Canon.Lemmas.MonopoleFloer.BlownUp.PointFamilies
import Canon.Lemmas.MonopoleFloer.BlownUp.SmoothFamilies

/-!
# Trajectories in a chart

In Coulomb gauge a trajectory on the blow-up is a flow line of a semilinear flow.  The values at
time zero of the flow lines near a regular one are a smooth family of triples, and its derivatives
are the values of the solutions of the linearised equation.  Each of these solutions is the value of
a decaying variation of the trajectory, so the points which the triples record are a family whose
derivatives at the trajectory are decaying solutions of the linearised flow.

## Main results

* `MonopoleFloer.rotate_embed`: the rotations of triples are constant gauge transformations.
* `MonopoleFloer.IsCoulombFlow.exists_isDecaying_of_variation`: variations of flow lines are
  decaying variations.
* `MonopoleFloer.IsCoulombFlow.isPointFamilyAt`: the trajectory belongs to the family.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology BoundedContinuousFunction
open Set Manifold MeasureTheory UniformSpace Filter
open FarTopology.InstantonClosed (FrameFields)
open FarTopology.InstantonClosed.Cylinder (IsSolution)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction spinorSMul)
open SemilinearFlow (IsHyperbolicAt IsFlowLine rotate rotate_apply)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x} (hu0 : ∀ x, u x ≠ 0)
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)}
  {J : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
    Completion (FrameFields e.isFrame SpinorPair)}

/-- The rotations of smooth triples are the constant gauge transformations. -/
theorem rotate_embed
    (hJ : ∀ v : FrameFields e.isFrame SpinorPair, ∃ w : FrameFields e.isFrame SpinorPair,
      ⇑w = extendedSection (0, orbitDirection e.isFrame u (extendedSection.symm ⇑v).2 1) ∧
        ∀ n, J (hT.embed n v) = hT.embed n w) (n : ℕ) (θ : ℝ)
    (v : FrameFields e.isFrame SpinorPair) :
    rotate J θ (hT.embed n v) = hT.embed n (turnFields hn hu0
      (const_mem_gaugeGroup (Complex.norm_exp_ofReal_mul_I θ)) v) := by
  choose R hR hJR using hJ
  simp only [rotate_apply, hJR, ← map_smul, ← map_add]
  exact congrArg _ (FrameFields.ext'
    ((coe_add_phase hu0 hR v θ).trans (coe_turnFields hn hu0 _ v).symm))

variable [T2Space Y] [ConnectedSpace Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)))

include hu hu0

/-- The velocity of the pairs along a line in a smooth family of triples. -/
theorem timeDeriv_pair_add_smul {k : ℕ} {z : (Fin k → ℝ) → FrameFields e.isFrame SpinorPair}
    (hz : ∀ n, ContDiff ℝ ∞ fun w => hT.embed n (z w)) {w₀ w : Fin k → ℝ}
    {z₂ : FrameFields e.isFrame SpinorPair}
    (h : fderiv ℝ (fun w => hT.embed 2 (z w)) w₀ w = hT.embed 2 z₂) :
    IsSmoothFamily (fun t : ℝ => (extendedSection.symm ⇑(z (w₀ + t • w))).2) ∧
      timeDeriv 1 (fun t : ℝ => (extendedSection.symm ⇑(z (w₀ + t • w))).2) 0 =
        (extendedSection.symm ⇑z₂).2 := by
  have hj := isJetScale_freeOperator hu hu0 hn hT
  have hl : ContDiff ℝ ∞ fun t : ℝ => w₀ + t • w := by fun_prop
  have hP : FarTopology.InstantonClosed.IsSmoothFamily fun t : ℝ => ⇑(z (w₀ + t • w)) :=
    (contMDiff_of_contDiff_embed hj (hasSmoothCore_freeOperator hu hu0 hn hT) hz).comp
      ((hl.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  have h1 : HasDerivAt (fun t : ℝ => w₀ + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add w₀
  have h2 : HasDerivAt (fun t : ℝ => hT.embed 2 (z (w₀ + t • w))) (hT.embed 2 z₂) 0 := by
    rw [← h]
    exact ((hz 2).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt_of_eq 0 h1 (by simp)
  have h3 : HasDerivAt
      (fun t : ℝ => (z (w₀ + t • w) : Completion (FrameFields e.isFrame SpinorPair))) z₂ 0 := by
    have h3 := (hT.inclusion ^ 2).hasFDerivAt.comp_hasDerivAt 0 h2
    simpa only [Function.comp_def,
      FarTopology.InstantonClosed.Cylinder.inclusion_pow_embed_self] using h3
  have h4 (y : Y) := (hasDerivAt_components (hj.hasDerivAt_of_coe hP h3 y)).2
  refine ⟨(isSmoothFamily_triple hP).2, ?_⟩
  rw [timeDeriv_one]
  exact Prod.ext (funext fun y => (h4 y).1.deriv) (funext fun y => (h4 y).2.deriv)

variable {ι P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {b : HilbertBasis ι ℝ (Completion (FrameFields e.isFrame SpinorPair))} {lam : ι → ℝ} {s : ℝ}
  {q : P → Field Y → Field Y}
  {N : ℕ → P → Completion (FrameFields e.isFrame SpinorPair) →
    Completion (FrameFields e.isFrame SpinorPair)} (h : IsCoulombFlow hT b lam J s q N)
  (hq : ∀ ε, IsTame e.isFrame u (q ε)) {ε : P} {γ : ℝ → BlownUp Y}

include h hq

/-- **Variations of flow lines are decaying variations**: the value at time zero of a solution of
the linearised equation with limits at both ends. -/
theorem IsCoulombFlow.exists_isDecaying_of_variation {a a' : CriticalClass e.isFrame u (q ε)}
    (hγ : IsTrajectory e.isFrame u (q ε) a a' γ) {T : Set (ℝ → Tangent Y)}
    (hs : s = 1 ∧ T = univ ∨ s = 0 ∧ (∀ t, (γ t).radius = 0) ∧ T = boundaryVariations)
    {θ : ℝ → Y → ℝ} {v : ℝ → FrameFields e.isFrame SpinorPair} (hv : IsCoulombPath u γ θ v)
    {x x' : Completion (FrameFields e.isFrame SpinorPair)}
    (hy : IsFlowLine b lam (N 0 ε) x x' fun t => hT.embed 2 (v t))
    (hx : IsHyperbolicAt b lam J (N 0 ε) x) (hx' : IsHyperbolicAt b lam J (N 0 ε) x')
    {p : ℝ → Completion (FrameFields e.isFrame SpinorPair)} (hpc : Continuous p)
    (hp : IsSolution b lam (fun t => -fderiv ℝ (N 0 ε) (hT.embed 2 (v t)) (p t)) p)
    {l l' : Completion (FrameFields e.isFrame SpinorPair)} (hl : Tendsto p atBot (𝓝 l))
    (hl' : Tendsto p atTop (𝓝 l')) :
    ∃ h ∈ T, IsDecaying e.isFrame u γ h ∧ linearisedFlow e.isFrame u (q ε) γ h = 0 ∧
      ∃ (ξ : Y → ℝ) (z : FrameFields e.isFrame SpinorPair), p 0 = hT.embed 2 z ∧
        ⇑z = extendedSection (ξ, turnField e.isFrame u (fun y => Complex.exp (θ 0 y * Complex.I))
          (pushTangent ⟨(γ 0).form, 1 + (γ 0).radius, (γ 0).spinor⟩ (h 0))) := by
  obtain ⟨hJ, hNJ, -, -, -⟩ := h.isCircleAction hu hu0 hq
  have hU : IsOpen {x | J x ≠ 0} := isOpen_ne_fun J.continuous continuous_const
  have hyU (t : ℝ) : J (hT.embed 2 (v t)) ≠ 0 := fun h0 => hv.spinor_ne_zero hn hu0 hγ.2.1 t
    ((h.apply_embed_eq_zero_iff hu0 2 (v t)).1 h0)
  have hUJ (θ : ℝ) (x : Completion (FrameFields e.isFrame SpinorPair)) (hx : J x ≠ 0) :
      J (rotate J θ x) ≠ 0 := fun h0 => hx (norm_eq_zero.1 (by
    rw [← hJ.norm_rotate θ, hJ.rotate_comm, h0, norm_zero]))
  obtain ⟨w, r, hw, hwr⟩ := hy.exists_isLinearSolution_add hJ h.exists_finset hU
    (fun x hx => ((h.contDiffAt 0 ε hx).differentiableAt (by simp)).differentiableWithinAt)
    (fun θ x hx => ⟨hUJ θ x hx, hNJ 0 ε θ x hx⟩) (fun x hx => hx) hyU hx.2.1 hx'.2.1 hpc hp hl hl'
  have h0T : (fun _ => 0 : ℝ → Tangent Y) ∈ T := by
    rcases hs with ⟨-, rfl⟩ | ⟨-, -, rfl⟩
    exacts [mem_univ _, fun _ => rfl]
  have h0γ : IsTangentAlong e.toFun γ fun _ => 0 :=
    ⟨⟨⟨contMDiff_const, contMDiff_const⟩, contDiff_const⟩, fun t =>
      ⟨⟨contMDiff_const, contMDiff_const⟩, by simp⟩⟩
  obtain ⟨h₁, h1T, h1, h2, ξ, z, hz, hzξ⟩ := h.exists_isDecaying hu hu0 hq ⟨a, a', hγ⟩ hv hy hx hx'
    hs h0T h0γ ⟨0, fun _ _ => rfl⟩ (f := fun _ => 0) (fun t => by
      rw [FrameFields.coe_zero]
      exact ((map_zero extendedSection).symm.trans (congrArg extendedSection (Prod.ext rfl
        (Prod.ext rfl (funext fun y => by simp [turnField, pushTangent, spinorSMul])))))) (w := w)
    (by simpa using hw)
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun _ : Y => r := contMDiff_const
  have h3 := hγ.isDecaying_gaugeDirection hn hf
  obtain ⟨z', hz', hJz⟩ := h.exists_phase (v 0)
  refine ⟨fun t => h₁ t + gaugeDirection e.isFrame u (γ t) fun _ => r, ?_, h1.add hn hγ h3, ?_, ξ,
    z + r • z', ?_, ?_⟩
  · rcases hs with ⟨-, rfl⟩ | ⟨-, -, rfl⟩
    exacts [mem_univ _, fun t => (add_zero _).trans (h1T t)]
  · rw [linearisedFlow_add hu hu0 (hq ε) (fun t => (hγ.2.1 t).1) h1.1.1 h3.1.1, h2,
      linearisedFlow_gaugeDirection hu hu0 (hq ε) hγ.1 hγ.2.2.1 hf]
    exact add_zero _
  · rw [hwr, hz, hJz, map_add, map_smul]
  · rw [FrameFields.coe_add, FrameFields.coe_smul, hzξ, hz', ← map_smul, ← map_add]
    have h4 : orbitDirection e.isFrame u (γ 0).toPair (fun _ => r) =
        r • orbitDirection e.isFrame u (γ 0).toPair 1 := by
      rw [orbitDirection_one]
      refine Prod.ext (funext fun y => funext fun k => ?_) rfl
      simp [orbitDirection, frameDeriv_fun_const]
    have h5 : pushTangent ⟨(γ 0).form, 1 + (γ 0).radius, (γ 0).spinor⟩
        (gaugeDirection e.isFrame u (γ 0) fun _ => r) =
          r • orbitDirection e.isFrame u (γ 0).toPair 1 :=
      (pushTangent_gaugeDirection ⟨(γ 0).form, 1 + (γ 0).radius, (γ 0).spinor⟩ _).trans h4
    refine congrArg extendedSection (Prod.ext (by simp) ?_)
    rw [pushTangent_add, h5, turnField_add, hv.coe_eq, LinearEquiv.symm_apply_apply, toPair_gauge,
      orbitDirection_gaugeField hu0]
    exact congrArg (_ + ·) (Prod.ext rfl (funext fun y =>
      (SeibergWitten.spinorSMul_smul _ _ _ _).symm))

/-- **A trajectory in a chart**: let the triples `z w` be smooth in `w`, let `z w₀` be the value of
the flow line at time zero up to a rotation, and let the derivatives of `z` at `w₀` be values of
solutions of the linearised equation.  Then the points which the triples record are a family through
the trajectory, up to a gauge transformation. -/
theorem IsCoulombFlow.isPointFamilyAt {a a' : CriticalClass e.isFrame u (q ε)}
    (hγ : IsTrajectory e.isFrame u (q ε) a a' γ) {T : Set (ℝ → Tangent Y)}
    (hs : s = 1 ∧ T = univ ∨ s = 0 ∧ (∀ t, (γ t).radius = 0) ∧ T = boundaryVariations)
    {θ : ℝ → Y → ℝ} {v : ℝ → FrameFields e.isFrame SpinorPair} (hv : IsCoulombPath u γ θ v)
    {x x' : Completion (FrameFields e.isFrame SpinorPair)}
    (hy : IsFlowLine b lam (N 0 ε) x x' fun t => hT.embed 2 (v t))
    (hx : IsHyperbolicAt b lam J (N 0 ε) x) (hx' : IsHyperbolicAt b lam J (N 0 ε) x')
    {k : ℕ} {z : (Fin k → ℝ) → FrameFields e.isFrame SpinorPair}
    (hz : ∀ n, ContDiff ℝ ∞ fun w => hT.embed n (z w))
    (hz0 : ∀ w, (extendedSection.symm ⇑(z w)).2.2 ≠ 0) {w₀ : Fin k → ℝ} {θ₁ : ℝ}
    (h0 : hT.embed 2 (z w₀) = rotate J θ₁ (hT.embed 2 (v 0)))
    (hd : ∀ w, ∃ (p : ℝ → Completion (FrameFields e.isFrame SpinorPair))
      (l l' : Completion (FrameFields e.isFrame SpinorPair)), Continuous p ∧
        IsSolution b lam (fun t => -fderiv ℝ (N 0 ε) (hT.embed 2 (v t)) (p t)) p ∧
        Tendsto p atBot (𝓝 l) ∧ Tendsto p atTop (𝓝 l') ∧
        rotate J θ₁ (p 0) = fderiv ℝ (fun w => hT.embed 2 (z w)) w₀ w) :
    IsPointFamilyAt e.isFrame u (q ε) T
      (fun w => scaledPoint e.toFun s (extendedSection.symm ⇑(z w)).2) w₀ fun t =>
        (γ t).gauge e.isFrame u fun y =>
          Complex.exp (θ 0 y * Complex.I) * Complex.exp (θ₁ * Complex.I) := by
  have hg₀ := hv.mem_gaugeGroup 0
  have hg₁ := const_mem_gaugeGroup (Y := Y) (Complex.norm_exp_ofReal_mul_I θ₁)
  have hg : (fun y => Complex.exp (θ 0 y * Complex.I) * Complex.exp (θ₁ * Complex.I)) ∈
      gaugeGroup Y := mul_mem_gaugeGroup hg₀ hg₁
  set g : Y → ℂ := fun y => Complex.exp (θ 0 y * Complex.I) * Complex.exp (θ₁ * Complex.I)
  have hc := (hγ.2.1 0).gauge hn hg hu0
  have h1 : z w₀ = turnFields hn hu0 hg₁ (v 0) :=
    hT.embed_injective 2 (h0.trans (rotate_embed hu0 h.exists_phase 2 θ₁ (v 0)))
  have hc' (x : Field Y) : turnField e.isFrame u (fun _ => Complex.exp (θ₁ * Complex.I)) x =
      gaugeField e.isFrame u (fun _ => Complex.exp (θ₁ * Complex.I)) x :=
    Prod.ext (funext fun y => funext fun k => by
      simp [gaugeField, turnField, frameDeriv_fun_const]) rfl
  have h2 : (extendedSection.symm ⇑(z w₀)).2 = ((γ 0).gauge e.isFrame u g).toPair := by
    rw [h1, coe_turnFields, LinearEquiv.symm_apply_apply, hv.coe_eq, LinearEquiv.symm_apply_apply,
      hc', toPair_gauge, toPair_gauge, gaugeField_gaugeField hu0 hg₁ hg₀]
  refine ⟨?_, fun w => ?_⟩
  · show (γ 0).gauge e.isFrame u g = scaledPoint e.toFun s _
    rw [h2, scaledPoint, pairPoint_toPair hc]
    refine BlownUp.ext rfl ?_ rfl
    rcases hs with ⟨rfl, -⟩ | ⟨rfl, hr, -⟩
    exacts [(one_mul _).symm, (hr 0).trans (zero_mul _).symm]
  · obtain ⟨p, l, l', hpc, hp, hl, hl', hpw⟩ := hd w
    obtain ⟨h₂, h2T, h3, h4, ξ, z₂, hz₂, hz₂ξ⟩ := h.exists_isDecaying_of_variation hu0 hu hq hγ hs
      hv hy hx hx' hpc hp hl hl'
    have h5 := h3.gauge hu hu0 hg hγ
    refine ⟨fun t => turnTangent e.isFrame u g (h₂ t), ?_, h5, funext fun t => ?_, ?_⟩
    · rcases hs with ⟨-, rfl⟩ | ⟨-, -, rfl⟩
      exacts [mem_univ _, fun t => h2T t]
    · rw [linearisedFlow_gauge hu hu0 (hq ε) hg (hγ.2.1 t).1 (h3.1.2 t).1, h4]
      exact Prod.ext rfl (Prod.ext rfl (funext fun y => by simp [turnTangent, spinorSMul]))
    · have h6 : fderiv ℝ (fun w => hT.embed 2 (z w)) w₀ w =
          hT.embed 2 (turnFields hn hu0 hg₁ z₂) := by
        rw [← rotate_embed hu0 h.exists_phase, ← hz₂, hpw]
      obtain ⟨hP, h7⟩ := timeDeriv_pair_add_smul hu0 hu hz h6
      have h8 : (extendedSection.symm ⇑(turnFields hn hu0 hg₁ z₂)).2 =
          pushTangent ⟨((γ 0).gauge e.isFrame u g).form, 1 + ((γ 0).gauge e.isFrame u g).radius,
            ((γ 0).gauge e.isFrame u g).spinor⟩ (turnTangent e.isFrame u g (h₂ 0)) := by
        rw [coe_turnFields, LinearEquiv.symm_apply_apply, hz₂ξ, LinearEquiv.symm_apply_apply]
        refine Prod.ext rfl (funext fun y => (SeibergWitten.spinorSMul_spinorSMul
          (SeibergWitten.direction_sq_add_sq_add_sq e.isFrame u (hu0 y)) _ _ _).trans ?_)
        exact (SeibergWitten.spinorSMul_add _ _ _ _).trans (congrArg₂ (· + ·)
          (SeibergWitten.spinorSMul_smul _ _ _ _) (SeibergWitten.spinorSMul_smul _ _ _ _))
      refine Eq.trans ?_ (tangentTimeDeriv_scaledPoint e.isFrame hP (fun t => hz0 _) hc
        (by simpa using h2) (h5.1.2 0) (h7.trans h8) s).symm
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      rcases hs with ⟨rfl, -⟩ | ⟨rfl, -, rfl⟩
      exacts [(one_mul _).symm, (h2T 0).trans (zero_mul _).symm]

end MonopoleFloer
