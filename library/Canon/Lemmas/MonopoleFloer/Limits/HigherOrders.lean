/-
Limits of lines on the blow-up in every order of the scale.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.HillLimits
import Canon.Lemmas.Analysis.SemilinearFlow.IntervalLimits
import Canon.Lemmas.Analysis.SemilinearFlow.LiftLimits
import Canon.Lemmas.MonopoleFloer.BlownUp.OrderRadius
import Canon.Lemmas.MonopoleFloer.Limits.Below
import Canon.Lemmas.MonopoleFloer.Limits.SolutionLines
import Canon.Lemmas.MonopoleFloer.Push.Gradient

/-!
# Limits in every order

Lines on the blow-up for perturbations with hills solve a semilinear equation in every order of the
scale.  The hills add a multiple of the unit spinor, which is small and uniformly Lipschitz when the
radii of the hills are small.  So a limit in the second order solves the equation without hills, and
the lines converge to it in every order.

## Main results

* `MonopoleFloer.TendsToPerturbation.isSolution_hillTerm`: the equation with a hill.
* `MonopoleFloer.TendsToPerturbation.isSolution_of_tendsto`: the equation of a limit.
* `MonopoleFloer.TendsToPerturbation.tendstoLocallyUniformly_embed`: **limits in every order**.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory UniformSpace Filter
open FarTopology.InstantonClosed (FrameFields)
open FarTopology.InstantonClosed.Cylinder (IsSolution)
open InstantonFloer.Closed (OrientedFrame)
open SemilinearFlow (hillTerm)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o} {u : (x : Y) → TangentSpace (𝓡 3) x}
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)}
  {J : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
    Completion (FrameFields e.isFrame SpinorPair)} {ι : Type*}
  {b : HilbertBasis ι ℝ (Completion (FrameFields e.isFrame SpinorPair))} {lam : ι → ℝ} [T2Space Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {q : Field Y → Field Y} (hq : IsTame e.isFrame u q) {E : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {Q : TameFamily e.isFrame u E}
  {N : ℕ → E → Completion (FrameFields e.isFrame SpinorPair) →
    Completion (FrameFields e.isFrame SpinorPair)}
  (hF : IsCoulombFlow hT b lam J 1 (fun ε => q + Q.map ε) N) {k : ℝ → ℝ} {ε : ℕ → E} {δ : ℕ → ℝ}
  {q' : ℕ → Field Y → Field Y} (h : TendsToPerturbation Q k q ε δ q')
include hu hu0 hq hF h

omit hF h in
/-- A function of the norm of the spinor changes the vector field on triples in the direction of the
unit spinor. -/
theorem coulombField_add_radialTerm {κ : ℝ → ℝ} (hκ : ContDiff ℝ ∞ κ) {w : Extended Y}
    (hw : IsConfiguration e.toFun (pairPoint e.toFun w.2)) :
    coulombField e.isFrame u 1 (q + radialTerm e.toFun κ) w = coulombField e.isFrame u 1 q w +
      (0, 0, (κ ((pairPoint e.toFun w.2).radius ^ 2) * (pairPoint e.toFun w.2).radius) •
        (pairPoint e.toFun w.2).spinor) := by
  have h1 := (blownGradient_add_radialTerm hu hu0 hq hκ hw).2
  simp only [coulombField, h1]
  refine Prod.ext (by simp) (Prod.ext (by simp) (funext fun y => ?_))
  simp
  module

/-- Lines for perturbations with hills are solutions in every order. -/
theorem TendsToPerturbation.isSolution_hillTerm (n m : ℕ) {v : ℝ → FrameFields e.isFrame SpinorPair}
    (hv : IsSmoothLine (fun _ => coulombField e.isFrame u 1 (q' n)) univ v)
    (hr : ∀ t, 0 ≤ (pairPoint e.toFun (extendedSection.symm ⇑(v t)).2).radius) :
    (Continuous fun t => hillTerm (N m) (orderRadius hT J (m + 2)) (orderSpinor hT J (m + 2)) k
        (ε n, δ n) (hT.embed (m + 2) (v t))) ∧
      IsSolution b lam (fun t => -hillTerm (N m) (orderRadius hT J (m + 2))
        (orderSpinor hT J (m + 2)) k (ε n, δ n) (hT.embed (m + 2) (v t)))
          fun t => hT.embed (m + 2) (v t) := by
  have hj := isJetScale_freeOperator hu hu0 hn hT
  have h0 (t : ℝ) : (extendedSection.symm ⇑(v t)).2.2 ≠ 0 :=
    ne_zero_of_radius_pairPoint_nonneg (hr t)
  have hJ (t : ℝ) : J (hT.embed (m + 2) (v t)) ≠ 0 :=
    (hF.apply_embed_eq_zero_iff hu0 (m + 2) (v t)).not.2 (h0 t)
  let c (t : ℝ) : BlownUp Y := pairPoint e.toFun (extendedSection.symm ⇑(v t)).2
  have hc (t : ℝ) : IsConfiguration e.toFun (c t) :=
    isConfiguration_pairPoint e.isFrame (isSmoothExtended_symm (v t).contMDiff).2 (hr t)
  constructor
  · have h1 := contDiffOn_orderSpinor (hT := hT) hF.exists_phase (m + 2)
    have h2 : ContinuousOn (hillTerm (N m) (orderRadius hT J (m + 2)) (orderSpinor hT J (m + 2)) k
        (ε n, δ n)) {x | J x ≠ 0} := (hF.continuousOn m (ε n)).add
      (((h.contDiff.continuous.comp_continuousOn ((h1.fst.continuousOn.pow 2).div_const _)).mul
        h1.fst.continuousOn).smul h1.snd.continuousOn)
    exact h2.comp_continuous (hj.continuous_embed hv.isSmoothFamily (m + 2)) hJ
  · choose w hw hN using fun t => hF.exists_value (ε n) (v t) (h0 t)
    let φ (t : ℝ) : FrameFields e.isFrame SpinorPair := .mk e.isFrame _ (contMDiff_extendedSection
      (w := (0, 0, (c t).spinor)) ⟨contMDiff_const, contMDiff_const, (hc t).1.2⟩)
    let g (t : ℝ) : ℝ := k ((c t).radius ^ 2 / δ n ^ 2) * (c t).radius
    have h1 (t : ℝ) : extendedSection (coulombField e.isFrame u 1 (q' n)
        (extendedSection.symm ⇑(v t))) = ⇑(w t + g t • φ t) := by
      rw [h.eq_add, coulombField_add_radialTerm hu hu0 (isTame_add hu hu0 hq (Q.isTame (ε n)))
        (κ := fun x => k (x / δ n ^ 2)) (h.contDiff.comp (contDiff_id.div_const _)) (hc t), map_add,
        FrameFields.coe_add, hw, FrameFields.coe_smul]
      refine congrArg _ ((map_smul extendedSection (g t) _).symm.trans (congrArg _ ?_)).symm
      exact Prod.ext (smul_zero _) (Prod.ext (smul_zero _) rfl)
    have h2 := SemilinearFlow.isSolution_embed (v' := fun t => -(w t + g t • φ t))
      hF.exists_eigenvector fun t => hj.hasDerivAt_embed hv.isSmoothFamily (fun y =>
        (hv.hasDerivAt t y (mem_univ t)).congr_deriv (congrArg Neg.neg (congrFun (h1 t) y))) (m + 2)
    refine fun i t => (h2 i t).congr_deriv ?_
    beta_reduce
    rw [hillTerm, orderRadius_embed hu0 hF.exists_phase, orderSpinor_embed hu0 hF.exists_phase
      (m + 2) (φ := φ t) rfl, hN, ← map_smul, ← map_add, ← map_neg]
    congr 4
    simp only [g]
    abel

/-- **Limits in the second order are solutions.** -/
theorem TendsToPerturbation.isSolution_of_tendsto {v : ℕ → ℝ → FrameFields e.isFrame SpinorPair}
    (hv : ∀ n, IsSmoothLine (fun _ => coulombField e.isFrame u 1 (q' n)) univ (v n))
    (hr : ∀ n t, 0 ≤ (pairPoint e.toFun (extendedSection.symm ⇑(v n t)).2).radius)
    {y : ℝ → Completion (FrameFields e.isFrame SpinorPair)} (hy : Continuous y)
    (h0 : ∀ t, J (y t) ≠ 0)
    (hlim : TendstoLocallyUniformly (fun n t => hT.embed 2 (v n t)) y atTop) :
    IsSolution b lam (fun t => -N 0 0 (y t)) y := by
  have hU : IsOpen {x | J x ≠ 0} := isOpen_ne_fun J.continuous continuous_const
  have h1 (t : ℝ) : Tendsto (fun p : ℕ × ℝ => hT.embed 2 (v p.1 p.2)) (atTop ×ˢ 𝓝 t) (𝓝 (y t)) :=
    (tendsto_iff_of_dist (tendsto_uniformity_iff_dist_tendsto_zero.1
      (tendstoLocallyUniformly_iff_forall_tendsto.1 hlim t))).1 ((hy.tendsto t).comp tendsto_snd)
  have h2 (t : ℝ) : Tendsto (fun p : ℕ × ℝ => -hillTerm (N 0) (orderRadius hT J 2)
      (orderSpinor hT J 2) k (ε p.1, δ p.1) (hT.embed 2 (v p.1 p.2))) (atTop ×ˢ 𝓝 t)
        (𝓝 (-N 0 0 (y t))) :=
    ((SemilinearFlow.tendsto_hillTerm (((hF.contDiffOn 0).contDiffAt ((isOpen_univ.prod hU).mem_nhds
      (mk_mem_prod (mem_univ (0 : E)) (h0 t)))).of_le (by simp))
      (((contDiffOn_orderSpinor (hT := hT) hF.exists_phase 2).contDiffAt
        (hU.mem_nhds (h0 t))).snd.of_le (by simp)) (h.contDiff.of_le (by simp))
          h.eq_zero h.tendsto_parameter h.pos h.tendsto_radius).comp
            (tendsto_fst.prodMk (h1 t))).neg
  have h3 := h.isSolution_hillTerm hu hu0 hq hF
  exact fun i t => SemilinearFlow.hasDerivAt_of_tendsto (fun n => (h3 n 0 (hv n) (hr n)).2)
    isOpen_univ (((hF.continuousOn 0 0).comp_continuous hy h0).neg.continuousOn) hy.continuousOn
      (fun t _ => h1 t) (fun t _ => tendsto_const_nhds.inner (h2 t)) (mem_univ t)

/-- **Limits in the second order are limits in every order.** -/
theorem TendsToPerturbation.tendstoLocallyUniformly_embed
    {v : ℕ → ℝ → FrameFields e.isFrame SpinorPair} {v' : ℝ → FrameFields e.isFrame SpinorPair}
    (hv : ∀ n, IsSmoothLine (fun _ => coulombField e.isFrame u 1 (q' n)) univ (v n))
    (hr : ∀ n t, 0 ≤ (pairPoint e.toFun (extendedSection.symm ⇑(v n t)).2).radius)
    (hv' : IsSmoothLine (fun _ => coulombField e.isFrame u 1 q) univ v')
    (h0' : ∀ t, (extendedSection.symm ⇑(v' t)).2.2 ≠ 0)
    (hlim : TendstoLocallyUniformly (fun n t => hT.embed 2 (v n t)) (fun t => hT.embed 2 (v' t))
      atTop) (m : ℕ) : TendstoLocallyUniformly (fun n t => hT.embed m (v n t))
        (fun t => hT.embed m (v' t)) atTop := by
  have hj := isJetScale_freeOperator hu hu0 hn hT
  obtain ⟨σ, c, hc, hR, hσ⟩ := SemilinearFlow.exists_inner_inclusion_basis (hT := hT)
    hF.exists_eigenvector
  have hJ (n : ℕ) (t : ℝ) : J (hT.embed n (v' t)) ≠ 0 :=
    (hF.apply_embed_eq_zero_iff hu0 n (v' t)).not.2 (h0' t)
  have hU : IsOpen {x | J x ≠ 0} := isOpen_ne_fun J.continuous continuous_const
  have hv0 : IsSmoothLine (fun _ => coulombField e.isFrame u 1 (q + Q.map 0)) univ v' := by
    rwa [map_zero, add_zero]
  have key (m : ℕ) : TendstoLocallyUniformly (fun n t => hT.embed (m + 2) (v n t))
      (fun t => hT.embed (m + 2) (v' t)) atTop := by
    induction m with
    | zero => exact hlim
    | succ m ih =>
      have hρ (t : ℝ) := (contDiffOn_orderSpinor (hT := hT) hF.exists_phase (m + 2)).contDiffAt
        (hU.mem_nhds (hJ (m + 2) t))
      have hN (t : ℝ) := (hF.contDiffOn m).contDiffAt ((isOpen_univ.prod hU).mem_nhds
        (mk_mem_prod (mem_univ (0 : E)) (hJ (m + 2) t)))
      have h1 := h.isSolution_hillTerm hu hu0 hq hF
      refine SemilinearFlow.tendstoLocallyUniformly_lift hR hc hσ
        (N := fun n => hillTerm (N m) (orderRadius hT J (m + 2)) (orderSpinor hT J (m + 2)) k
          (ε n, δ n)) (f₀ := fun t => N m 0 (hT.embed (m + 2) (v' t)))
        (fun n => hj.continuous_embed (hv n).isSmoothFamily (m + 2))
        (fun n => (h1 n m (hv n) (hr n)).1) (fun n => (h1 n m (hv n) (hr n)).2)
        (hj.continuous_embed hv'.isSmoothFamily (m + 2))
        ((hF.continuousOn m 0).comp_continuous (hj.continuous_embed hv'.isSmoothFamily (m + 2))
          (hJ (m + 2))) (hF.isSolution_of_isSmoothLine hu hu0 hv0 h0' m) (fun t => ?_)
        (fun t => ?_) ih (fun n t => hT.inclusion_embed _ _) fun t => hT.inclusion_embed _ _
      · exact SemilinearFlow.exists_norm_hillTerm_sub_le ((hN t).of_le (by simp))
          ((hρ t).fst.of_le (by simp)) ((hρ t).snd.of_le (by simp)) (h.contDiff.of_le (by simp))
          h.eq_zero h.tendsto_parameter h.pos h.tendsto_radius
      · exact (SemilinearFlow.tendsto_hillTerm ((hN t).of_le (by simp))
          ((hρ t).snd.of_le (by simp)) (h.contDiff.of_le (by simp))
          h.eq_zero h.tendsto_parameter h.pos h.tendsto_radius).comp
            (tendsto_id.prodMk tendsto_const_nhds)
  have h1 (x : FrameFields e.isFrame SpinorPair) : (hT.inclusion ^ 2) (hT.embed (m + 2) x) =
      hT.embed m x := hT.inclusion_pow_embed m 2 x
  simp only [← h1]
  exact (hT.inclusion ^ 2).uniformContinuous.comp_tendstoLocallyUniformly (key m)

end MonopoleFloer
