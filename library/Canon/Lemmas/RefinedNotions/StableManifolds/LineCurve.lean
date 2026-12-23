/-
Curves of lines in Coulomb gauge with a given velocity.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.AdjointSolutions
import Canon.Lemmas.MonopoleFloer.BlownUp.RadialFlow
import Canon.Lemmas.MonopoleFloer.Limits.SolutionLines
import Canon.Lemmas.RefinedNotions.StableManifolds.SectionCurve

/-!
# Curves of lines in Coulomb gauge

Let `v` be a flow line in Coulomb gauge along which the linearised equation is onto.  Every bounded
solution of the linearised equation, whose right side `f` has compact support, is the velocity of a
smooth curve of paths that are lines where `f` is zero.

## Main result

* `RefinedNotions.exists_lineCurve`
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology BoundedContinuousFunction
open Set Manifold MeasureTheory UniformSpace Filter MonopoleFloer
open FarTopology.InstantonClosed (FrameFields contMDiff_slice contMDiff_timeDeriv
  hasDerivAt_timePartial)
open FarTopology.InstantonClosed.Cylinder (inclusion_pow_embed_self)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open FurtherProofs.InstantonKnot (eq_of_forall_inner_basis)
open SemilinearFlow (IsHyperbolicAt IsFlowLine IsLinearSolution rotate)
open FurtherProofs.MonopoleKnot hiding IsFlowLine

noncomputable section

namespace RefinedNotions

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
  {q : P → MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  {N : ℕ → P → Completion (FrameFields e.isFrame SpinorPair) →
    Completion (FrameFields e.isFrame SpinorPair)} {ε : P}

include hu hu0

omit [T2Space Y] [ConnectedSpace Y] hu in
/-- The norm of the spinor of a triple. -/
private theorem norm_apply_eq (h : IsCoulombFlow hT b lam J s q N)
    (v : FrameFields e.isFrame SpinorPair) : ‖J (v : Completion _)‖ =
      1 + (pairPoint e.toFun (extendedSection.symm ⇑v).2).radius := by
  have h1 := orderRadius_embed (hT := hT) hu0 h.exists_phase 0 v
  rw [orderRadius, inclusion_pow_embed_self] at h1
  linarith

omit [ConnectedSpace Y] in
/-- The radial part of the vector field for `s = 0`. -/
private theorem inner_phase_coulombField_zero (h : IsCoulombFlow hT b lam J s q N)
    {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y} (hq : IsTame e.isFrame u q)
    {v w : FrameFields e.isFrame SpinorPair} (hv : (extendedSection.symm ⇑v).2.2 ≠ 0)
    (hw : ⇑w = extendedSection (coulombField e.isFrame u 0 q (extendedSection.symm ⇑v)))
    {c : BlownUp Y} (hc : c = pairPoint e.toFun (extendedSection.symm ⇑v).2) :
    ⟪J (v : Completion _), J (w : Completion _)⟫ = (1 + c.radius) * c.radius := by
  have hx := (isSmoothExtended_symm v.contMDiff).2
  let z : FrameFields e.isFrame SpinorPair := .mk e.isFrame
    (extendedSection (0, 0, (extendedSection.symm ⇑v).2.2))
    (contMDiff_extendedSection ⟨contMDiff_const, contMDiff_const, hx.2⟩)
  have hz : J (J (v : Completion _)) = -(z : Completion _) :=
    phase_phase hu0 h.exists_phase (v := v) (w := z) rfl 0
  have hJ := h.isCircleAction_phase hu0
  have hr : ‖J (v : Completion _)‖ = 1 + c.radius := hc ▸ norm_apply_eq hu0 h v
  have hr0 : 1 + c.radius ≠ 0 := by
    rw [← hr, norm_ne_zero_iff, ← hT.embed_zero]
    exact (h.apply_embed_eq_zero_iff hu0 0 v).not.2 hv
  set κ := (rate e.isFrame u q c - 1) * c.radius / (1 + c.radius)
  have h1 : ⇑(w + κ • z) =
      extendedSection (coulombField e.isFrame u 1 q (extendedSection.symm ⇑v)) := by
    have h2 : (extendedSection.symm ⇑v).2.2 = (1 + c.radius) • c.spinor := by
      rw [hc]
      exact (congrArg Prod.snd (toPair_pairPoint e.isFrame hx hv)).symm
    rw [FrameFields.coe_add, FrameFields.coe_smul, hw, show ⇑z = extendedSection _ from rfl,
      ← map_smul, ← map_add]
    refine congrArg extendedSection (Prod.ext ?_ (Prod.ext ?_ ?_))
    · simp [coulombField]
    · simp [coulombField]
    · simp only [Prod.snd_add, Prod.smul_snd, h2, smul_smul, κ, div_mul_cancel₀ _ hr0]
      simp only [coulombField, ← hc, blownGradient, Prod.snd_add]
      module
  have h2 := h.inner_phase_coulombField hu hu0 hq hv h1 hc
  have h3 : J (z : Completion _) = J (v : Completion _) := by
    rw [← neg_eq_iff_eq_neg.2 hz, map_neg, hJ.apply_apply_apply, neg_neg]
  rw [Completion.coe_add, Completion.coe_smul, map_add, map_smul, h3, inner_add_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq, hr] at h2
  simp only [κ] at h2
  field_simp at h2
  linear_combination h2

omit [ConnectedSpace Y] in
/-- The radius of a solution of the flow for `s = 0` is zero if it tends to zero at `-∞`, also if
there are further terms that do not change the radius. -/
private theorem radius_eq_zero (h : IsCoulombFlow hT b lam J s q N)
    {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y} (hq : IsTame e.isFrame u q)
    {V W : ℝ → FrameFields e.isFrame SpinorPair}
    {p : ℝ → Completion (FrameFields e.isFrame SpinorPair)}
    (hV : ∀ t, (extendedSection.symm ⇑(V t)).2.2 ≠ 0)
    (hW : ∀ t, ⇑(W t) =
      extendedSection (coulombField e.isFrame u 0 q (extendedSection.symm ⇑(V t))))
    (hd : ∀ t, HasDerivAt (fun t => (V t : Completion (FrameFields e.isFrame SpinorPair)))
      (p t - W t) t) (hp : ∀ t, ⟪J (V t : Completion _), J (p t)⟫ = 0)
    (hl : Tendsto (fun t => ‖J (V t : Completion _)‖) atBot (𝓝 1)) (t : ℝ) :
    (pairPoint e.toFun (extendedSection.symm ⇑(V t)).2).radius = 0 := by
  have hJr (t : ℝ) := norm_apply_eq hu0 h (V t)
  have h1 (t : ℝ) : HasDerivAt (fun t => ‖J (V t : Completion _)‖ - 1)
      (-(‖J (V t : Completion _)‖ - 1)) t := by
    have h3 : ⟪J (V t : Completion _), J (W t - p t)⟫ =
        ‖J (V t : Completion _)‖ * (‖J (V t : Completion _)‖ - 1) := by
      rw [map_sub, inner_sub_right, hp, sub_zero,
        inner_phase_coulombField_zero hu hu0 h hq (hV t) (hW t) rfl, hJr, add_sub_cancel_left]
    have h4 : J (V t : Completion _) ≠ 0 := by
      rw [← hT.embed_zero]
      exact (h.apply_embed_eq_zero_iff hu0 0 (V t)).not.2 (hV t)
    refine (((h.isCircleAction_phase hu0).hasDerivAt_norm_apply (c := 0) (g := 0)
      ((hd t).congr_deriv ?_) h4 h3).sub_const 1).congr_deriv (by rw [add_zero])
    rw [zero_smul, zero_smul, add_zero, add_zero, neg_sub]
  have h2 := eq_zero_of_hasDerivAt_mul (f := fun t => ‖J (V (-t) : Completion _)‖ - 1)
    (K := fun _ => 1) (fun t => ((h1 (-t)).scomp t (hasDerivAt_neg t)).congr_deriv (by simp))
    (fun _ => zero_le_one) (by simpa using (hl.comp tendsto_neg_atTop_atBot).sub_const 1) (-t)
  rw [neg_neg, hJr, add_sub_cancel_left] at h2
  exact h2

/-- **Curves of lines** with the velocity `w`.  The right side `f` of its equation is arbitrary for
`s = 1`; for `s = 0` the path is in the boundary, and `f` is tangent to the boundary. -/
theorem exists_lineCurve (h : IsCoulombFlow hT b lam J s q N) (hq : ∀ ε, IsTame e.isFrame u (q ε))
    {v : ℝ → FrameFields e.isFrame SpinorPair} {x x' : FrameFields e.isFrame SpinorPair}
    (hy : IsFlowLine b lam (N 0 ε) (hT.embed 2 x) (hT.embed 2 x') fun t => hT.embed 2 (v t))
    (h0 : ∀ t, (extendedSection.symm ⇑(v t)).2.2 ≠ 0)
    (hx : IsHyperbolicAt b lam J (N 0 ε) (hT.embed 2 x))
    (hx' : IsHyperbolicAt b lam J (N 0 ε) (hT.embed 2 x'))
    (hs : ∀ f : ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair),
      ∃ w : ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair),
        IsLinearSolution b lam J (N 0 ε) (fun t => hT.embed 2 (v t)) f w)
    {f : ℝ → FrameFields e.isFrame SpinorPair} (hf : ∀ n, ContDiff ℝ ∞ fun t => hT.embed n (f t))
    {R : ℝ} (hR : ∀ t, R ≤ |t| → f t = 0)
    (hf0 : s = 1 ∨ s = 0 ∧ (∀ t, (pairPoint e.toFun (extendedSection.symm ⇑(v t)).2).radius = 0) ∧
      ∀ t, ⟪J (hT.embed 0 (v t)), J (hT.embed 0 (f t))⟫ = 0)
    {w : ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair)}
    (hw : IsLinearSolution b lam J (N 0 ε) (fun t => hT.embed 2 (v t)) (fun t => hT.embed 2 (f t))
      w) :
    ∃ V : ℝ → ℝ → FrameFields e.isFrame SpinorPair, V 0 = v ∧
      (∀ n, ContDiff ℝ ∞ fun p : ℝ × ℝ => hT.embed n (V p.1 p.2)) ∧
      (∀ t, HasDerivAt (fun r => hT.embed 2 (V r t)) (w t +
        (∫ τ in 0..t, ⟪J (hT.embed 2 (v τ)), w τ⟫) • J (hT.embed 2 (v t))) 0) ∧
      (∀ r, IsSmoothLine (fun _ => coulombField e.isFrame u s (q ε)) {t | f t = 0} (V r)) ∧
      (∀ r t, (extendedSection.symm ⇑(V r t)).2.2 ≠ 0 ∧
        (s = 0 → (pairPoint e.toFun (extendedSection.symm ⇑(V r t)).2).radius = 0)) ∧
      ∃ μ > 0, ∀ r, ∃ α β : ℝ, ∀ n, ∃ C, ∀ t,
        (t ≤ 0 → ‖hT.embed n (V r t) - rotate J α (hT.embed n x)‖ ≤ C * Real.exp (μ * t)) ∧
        (0 ≤ t → ‖hT.embed n (V r t) - rotate J β (hT.embed n x')‖ ≤ C * Real.exp (-μ * t)) := by
  have hj := isJetScale_freeOperator hu hu0 hn hT
  have hc := hasSmoothCore_freeOperator hu hu0 hn hT
  have hU (t : ℝ) : J (hT.embed 2 (v t)) ≠ 0 := (h.apply_embed_eq_zero_iff hu0 2 (v t)).not.2 (h0 t)
  obtain ⟨V, hV0, hVs, hVw, hVU, hV, μ, hμ, hVe⟩ := exists_sectionCurve h.exists_finset hc
    (h.isScaleField ε) (h.isCircleAction_phase hu0)
    (fun v => by
      obtain ⟨w, -, hw⟩ := h.exists_phase v
      exact ⟨w, hw⟩) (fun θ x hx => h.apply_rotate hu0 hu hq 0 ε θ hx) hy hU hx hx' hs hf hR
    (δ := 1 - s) (by
      rcases hf0 with rfl | ⟨-, -, hf0⟩
      · exact .inl (sub_self 1)
      · refine .inr fun t => ?_
        rw [real_inner_comm]
        exact hf0 t) hw
  have hVψ (r t : ℝ) : (extendedSection.symm ⇑(V r t)).2.2 ≠ 0 :=
    (h.apply_embed_eq_zero_iff hu0 2 (V r t)).not.1 (hVU r t)
  have hVr (r : ℝ) : FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(V r t) :=
    (hj.isSmoothFamily_iff hc).2 fun n => (hVs n).comp (contDiff_const.prodMk contDiff_id)
  let V' (r t : ℝ) : FrameFields e.isFrame SpinorPair :=
    .mk e.isFrame _ (contMDiff_slice (contMDiff_timeDeriv (hVr r)) t)
  have hVd (r t : ℝ) (y : Y) : HasDerivAt (fun s => V r s y) (V' r t y) t :=
    hasDerivAt_timePartial (hVr r) t y
  choose p hp hp0 hpδ using hV
  choose W hW hWN using fun r t => h.exists_value ε (V r t) (hVψ r t)
  have hV' (r t : ℝ) : hT.embed 2 (V' r t) = p r t - hT.embed 2 (W r t) := by
    refine eq_of_forall_inner_basis (b := b) fun k => ?_
    have h1 := (SemilinearFlow.isSolution_embed h.exists_eigenvector
      (fun t => hj.hasDerivAt_embed (hVr r) (hVd r t) 2) k t).unique (hp r k t)
    have h2 : N 0 ε (hT.embed 2 (V r t)) = hT.embed 2 (W r t + freeOperator hn (V r t)) :=
      hWN r t 0
    beta_reduce at h1
    rw [h2, map_sub, map_add, inner_sub_right, inner_sub_right, inner_add_right] at h1
    rw [inner_sub_right]
    linear_combination h1
  refine ⟨V, hV0, hVs, hVw, fun r => ⟨hVr r, fun t y ht => ?_⟩, fun r t =>
    ⟨hVψ r t, fun hs0 => ?_⟩, μ, hμ, hVe⟩
  · have h1 : V' r t = -W r t := hT.embed_injective 2 (by rw [hV', hp0 r t ht, zero_sub, map_neg])
    refine (hVd r t y).congr_deriv ?_
    rw [h1]
    exact congrArg (fun f => -f y) (hW r t)
  · obtain ⟨hr, -⟩ := (hf0.resolve_left fun h1 => zero_ne_one (hs0.symm.trans h1)).2
    refine radius_eq_zero hu hu0 h (hq ε) (hVψ r) (W := W r)
      (p := fun t => (hT.inclusion ^ 2) (p r t)) (fun t => by rw [hW, hs0]) (fun t => ?_)
      (hpδ r (by rw [hs0, sub_zero])) ?_ t
    · refine (hj.hasDerivAt_embed (hVr r) (hVd r t) 0).congr_deriv ?_
      rw [hT.embed_zero, ← inclusion_pow_embed_self hT 2, hV', map_sub, inclusion_pow_embed_self]
    · obtain ⟨α, _, h1⟩ := hVe r
      obtain ⟨C, hC⟩ := h1 0
      have h2 : Tendsto (fun t => hT.embed 0 (V r t)) atBot (𝓝 (rotate J α (hT.embed 0 x))) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero' (.of_forall fun t => norm_nonneg _)
          ((eventually_le_atBot 0).mono fun t ht => (hC t).1 ht) ?_
        simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hμ)).const_mul C
      have h3 : ‖J (hT.embed 0 x)‖ = 1 := by
        have h3 := (((J.comp (hT.inclusion ^ 2)).continuous.tendsto _).comp hy.tendsto_atBot).norm
        simp only [Function.comp_def, ContinuousLinearMap.comp_apply, inclusion_pow_embed_self,
          norm_apply_eq hu0 h (v _), hr, add_zero] at h3
        exact tendsto_nhds_unique h3 tendsto_const_nhds
      have h4 := ((J.continuous.tendsto _).comp h2).norm
      rw [← (h.isCircleAction_phase hu0).rotate_comm, (h.isCircleAction_phase hu0).norm_rotate,
        h3] at h4
      exact h4

end RefinedNotions
