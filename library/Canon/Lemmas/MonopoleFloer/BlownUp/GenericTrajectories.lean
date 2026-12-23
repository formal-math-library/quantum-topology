/-
Generic perturbations make the detected trajectories on the blow-up regular.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.GenericParameters
import Canon.Lemmas.Analysis.SemilinearFlow.RestPoint
import Canon.Lemmas.MonopoleFloer.BlownUp.CoulombPath
import Canon.Lemmas.MonopoleFloer.BlownUp.CoulombSolutions
import Canon.Lemmas.MonopoleFloer.BlownUp.DetectedFlow
import Canon.Lemmas.MonopoleFloer.BlownUp.FlatPerturbation
import Canon.Lemmas.MonopoleFloer.BlownUp.Hyperbolic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.BlowDownZero

/-!
# Generic perturbations and trajectories

Let the perturbations of a separable Banach space vanish to second order at the zeros of the
gradient.  For generic ones the trajectories whose obstructions are detected are regular: those
with positive radius on the blow-up, and those on its boundary within the boundary.

## Main result

* `MonopoleFloer.exists_isGδ_isRegularWithin`: this statement.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology BoundedContinuousFunction
open Set Manifold MeasureTheory UniformSpace Filter
open FarTopology.InstantonClosed (FrameFields)
open FarTopology.InstantonClosed.Cylinder (IsSolution IsDecayingPath IsBddSmooth)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction contMDiff_direction)
open SemilinearFlow (IsCircleAction IsHyperbolicAt IsFlowLine IsLinearSolution linearTerm rotate)
open FurtherProofs.InstantonKnot (IsDiagonal IsEigenvalueAt)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}

/-- Representatives of a class have the same distance from the boundary. -/
theorem CriticalClass.IsRepresentedBy.radius_eq {a : CriticalClass he u q} {c c' : BlownUp Y}
    (h : a.IsRepresentedBy he u q c) (h' : a.IsRepresentedBy he u q c') : c.radius = c'.radius := by
  obtain ⟨hc, h1⟩ := h
  obtain ⟨hc', h2⟩ := h'
  exact congrArg (Quot.lift (fun c : {c : BlownUp Y // IsCriticalPoint he u q c} => c.1.radius)
    fun _ _ ⟨_, _, h⟩ => (congrArg BlownUp.radius h).symm) (h1.trans h2.symm)

variable [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]

/-- Generic perturbations and trajectories, on the blow-up or on its boundary. -/
private theorem isRegular_aux {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    (hq : IsTame e.isFrame u q)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] {Q : TameFamily e.isFrame u E}
    (hQ : Q.IsFlatOn 2 {x | IsSmoothField x ∧ gradient e.isFrame u q x = 0}) (s : ℝ) :
    ∃ G : Set E, IsGδ G ∧ Dense G ∧ ∀ ε ∈ G, ∀ (a b : CriticalClass e.isFrame u (q + Q.map ε)) γ,
      IsTrajectory e.isFrame u (q + Q.map ε) a b γ →
      (∀ c, a.IsRepresentedBy e.isFrame u (q + Q.map ε) c ∨
        b.IsRepresentedBy e.isFrame u (q + Q.map ε) c → IsNondegenerate e.isFrame u q c) →
      (s = 1 → Q.DetectsWithin univ (q + Q.map ε) γ →
        IsRegularWithin e.isFrame u (q + Q.map ε) univ γ) ∧
      (s = 0 → (∀ t, (γ t).radius = 0) → Q.DetectsWithin boundaryVariations (q + Q.map ε) γ →
        IsRegularWithin e.isFrame u (q + Q.map ε) boundaryVariations γ) := by
  have hn := contMDiff_direction e.isFrame u hu hu0
  have hT := solvableOperator_freeOperator hu hu0 hn
  obtain ⟨ι, b, lam, J, N, h⟩ := exists_isCoulombFlow hu hu0 (hT := hT) hq Q s
  have hqε (ε : E) : IsTame e.isFrame u (q + Q.map ε) := isTame_add hu hu0 hq (Q.isTame ε)
  obtain ⟨hJ, hNJ, -⟩ := h.isCircleAction hu hu0 hqε
  have hU : IsOpen {x | J x ≠ 0} := isOpen_ne_fun J.continuous continuous_const
  obtain ⟨G, hG, hGd, hG1⟩ := SemilinearFlow.exists_isGδ_forall_isLinearSolution h.exists_finset hJ
    hU (h.contDiffOn 0) (fun ε θ x hx => ⟨fun h1 => hx (norm_eq_zero.1 (by
      rw [← hJ.norm_rotate θ, hJ.rotate_comm, h1, norm_zero])), hNJ 0 ε θ x hx⟩) fun x hx => hx
  refine ⟨G, hG, hGd, fun ε hε a a' γ hγ hcr => ?_⟩
  have hnd (c : BlownUp Y) (h1 : a.IsRepresentedBy e.isFrame u (q + Q.map ε) c ∨
      a'.IsRepresentedBy e.isFrame u (q + Q.map ε) c) :
      IsNondegenerate e.isFrame u (q + Q.map ε) c := by
    have h2 := (hcr c h1).1
    have h3 : IsSmoothField c.blowDown :=
      ⟨h2.1.1.1, (c.radius • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp h2.1.1.2⟩
    have h4 := gradient_blowDown_eq_zero_of_isTame hq hu0 hn h2
    have h5 := hQ _ ⟨h3, h4⟩ ε
    refine (h2.of_eq hu hu0 hq (hqε ε) ?_ fun h hh => ?_).2 (hcr c h1)
    · rw [gradient_add_apply, h4, zero_add]
      exact h5 0 (by norm_num) ![] fun i => i.elim0
    · rw [fieldDerivative_gradient_eq_add hn (hqε ε).isSmoothMap h3 hh,
        fieldDerivative_gradient_eq_add hn hq.isSmoothMap h3 hh,
        fieldDerivative_add hq.isSmoothMap (Q.isTame ε).isSmoothMap h3 hh,
        h5 1 (by norm_num) ![h] (by simpa using hh), add_zero]
  have key (hd : s = 1 ∧ Q.DetectsWithin univ (q + Q.map ε) γ ∨
      s = 0 ∧ (∀ t, (γ t).radius = 0) ∧ Q.DetectsWithin boundaryVariations (q + Q.map ε) γ) :
      (s = 1 → IsRegularWithin e.isFrame u (q + Q.map ε) univ γ) ∧
        (s = 0 → (∀ t, (γ t).radius = 0) →
          IsRegularWithin e.isFrame u (q + Q.map ε) boundaryVariations γ) := by
    obtain ⟨θ, v, c, c', x, x', hv, hac, hac', hx, hx', hy⟩ :=
      h.exists_isFlowLine hu hu0 hqε hγ (hd.imp And.left fun h => h.2.1)
    have hr {l : Filter ℝ} [l.NeBot] {a : CriticalClass e.isFrame u (q + Q.map ε)} {c : BlownUp Y}
        (h1 : a.IsRepresentedBy e.isFrame u (q + Q.map ε) c)
        (h2 : ∃ c, a.IsRepresentedBy e.isFrame u (q + Q.map ε) c ∧ TendsToPoint e.toFun l γ c) :
        s = 1 ∨ s = 0 ∧ c.radius = 0 := by
      obtain ⟨c₀, h2, h3⟩ := h2
      refine hd.imp And.left fun h => ⟨h.1, (h1.radius_eq h2).trans ?_⟩
      exact tendsto_nhds_unique h3.2.1 (tendsto_const_nhds.congr fun t => (h.2.1 t).symm)
    have hJ0 {c : BlownUp Y} (h1 : IsConfiguration e.toFun c) {x : FrameFields e.isFrame SpinorPair}
        {f : Y → ℝ} (hx : ⇑x = extendedSection (f, c.toPair)) : J (hT.embed 2 x) ≠ 0 := by
      rw [Ne, h.apply_embed_eq_zero_iff hu0, hx, LinearEquiv.symm_apply_apply]
      exact smul_ne_zero (by linarith [h1.2.1]) (spinor_ne_zero h1)
    have hJx := hJ0 hac.1.1 hx
    have hJx' := hJ0 hac'.1.1 hx'
    have hJv (t : ℝ) : J (hT.embed 2 (v t)) ≠ 0 := by
      refine hJ0 (IsConfiguration.gauge hn ?_ hu0 (hγ.2.1 t)) (hv.coe_eq t)
      simpa using exp_mem_gaugeGroup (hv.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)) 1
    have h1 := h.isHyperbolicAt hu hu0 hqε (hnd c (.inl hac)) (hr hac hγ.2.2.2.1) hx
      (hy.isDiagonal_left (h.contDiffAt 0 ε hJx).continuousAt)
    have h2 := h.isHyperbolicAt hu hu0 hqε (hnd c' (.inr hac')) (hr hac' hγ.2.2.2.2) hx'
      (hy.isDiagonal_right (h.contDiffAt 0 ε hJx').continuousAt)
    exact h.isRegularWithin hu hu0 hqε ⟨a, a', hγ⟩ hv hy h1 h2 (hG1 ε hε _ hJx _ hJx' _ hy hJv h1 h2
      (IsCoulombFlow.exists_isLinearSolution hu hu0 hq h ⟨a, a', hγ⟩ hv hy h1 h2 hd))
  exact ⟨fun h1 h2 => (key (.inl ⟨h1, h2⟩)).1 h1,
    fun h1 h2 h3 => (key (.inr ⟨h1, h2, h3⟩)).2 h1 h2⟩

/-- **Generic perturbations make the detected trajectories regular.** -/
theorem exists_isGδ_isRegularWithin
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] {Q : TameFamily he u E}
    (hQ : Q.IsFlatOn 2 {x | IsSmoothField x ∧ gradient he u q x = 0}) :
    ∃ G : Set E, IsGδ G ∧ Dense G ∧ ∀ ε ∈ G, ∀ (a b : CriticalClass he u (q + Q.map ε)) γ,
      IsTrajectory he u (q + Q.map ε) a b γ →
      (∀ c, a.IsRepresentedBy he u (q + Q.map ε) c ∨ b.IsRepresentedBy he u (q + Q.map ε) c →
        IsNondegenerate he u q c) →
      ((∀ t, 0 < (γ t).radius) → Q.DetectsWithin univ (q + Q.map ε) γ →
        IsRegularWithin he u (q + Q.map ε) univ γ) ∧
      ((∀ t, (γ t).radius = 0) → Q.DetectsWithin boundaryVariations (q + Q.map ε) γ →
        IsRegularWithin he u (q + Q.map ε) boundaryVariations γ) := by
  obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
  obtain ⟨G, hG, hGd, h⟩ := isRegular_aux hu hu0 hq hQ 1
  obtain ⟨G', hG', hGd', h'⟩ := isRegular_aux hu hu0 hq hQ 0
  exact ⟨G ∩ G', hG.inter hG', hGd.inter_of_Gδ hG hG' hGd', fun ε hε a b γ hγ hc =>
    ⟨fun _ hd => (h ε hε.1 a b γ hγ hc).1 rfl hd, fun hr hd => (h' ε hε.2 a b γ hγ hc).2 rfl hr hd⟩⟩

end MonopoleFloer
