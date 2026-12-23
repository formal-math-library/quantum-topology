/-
Families of fields with several parameters which are smooth in every order.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.SliceTerm

/-!
# Smooth families with several parameters

Let the orders of the scale of a solvable operator on the smooth fields of a closed framed
three-manifold be the jet norms.  A family of fields with finitely many parameters which is smooth
in every order is smooth in the parameters and the point together: all mixed derivatives, in the
parameters and along the frame, are continuous.  So a smooth family in the completion is one of
smooth fields if it lifts to all orders.

## Main results

* `MonopoleFloer.contMDiff_of_contDiff_embed`: families which are smooth in every order.
* `MonopoleFloer.exists_isSmoothFamily_of_lifts`: families of pairs on a three-manifold.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Module Filter UniformSpace
open FarTopology.InstantonClosed (FrameFields)
open FarTopology.InstantonClosed.Cylinder (chartFrameMap contDiffOn_inverse_chartFrameMap
  hasFDerivAt_chart inclusion_pow_embed_self)
open InstantonFloer.Closed (OrientedFrame)
open FurtherProofs.InstantonKnot (HasSmoothCore exists_derivative_of_contDiff)
open FurtherProofs.MonopoleKnot
open SeibergWitten (direction)
open SpectralFlow (SolvableOperator)

noncomputable section

namespace MonopoleFloer

/-- Functions are smooth if their derivatives are combinations of functions of the same kind with
smooth coefficients. -/
theorem contDiffOn_of_forall_hasFDerivAt {X V A ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι] {S : Set X} (hS : IsOpen S)
    {G : A → X → V} {b : A → ι → A} {c : ι → X → X →L[ℝ] ℝ} (hc : ∀ i, ContDiffOn ℝ ∞ (c i) S)
    (hG : ∀ a, ∀ x ∈ S, HasFDerivAt (G a) (∑ i, (c i x).smulRight (G (b a i) x)) x) (a : A) :
    ContDiffOn ℝ ∞ (G a) S := by
  refine contDiffOn_infty.2 fun m => ?_
  induction m generalizing a with
  | zero => exact contDiffOn_zero.2 fun x hx => (hG a x hx).continuousAt.continuousWithinAt
  | succ m ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hS]
    refine ⟨fun x hx => (hG a x hx).differentiableAt.differentiableWithinAt, by simp,
      ContDiffOn.congr ?_ fun x hx => (hG a x hx).fderiv⟩
    exact ContDiffOn.sum fun i _ =>
      ((hc i).of_le (by exact_mod_cast le_top)).smulRight (ih (b a i))

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o} {P : Type} [NormedAddCommGroup P]
  [InnerProductSpace ℝ P] {T : End ℝ (FrameFields e.isFrame P)} {hT : SolvableOperator T} {k : ℕ}

/-- The partial derivatives of a family which is smooth in every order. -/
private theorem exists_partial (hc : HasSmoothCore hT) {p : (Fin k → ℝ) → FrameFields e.isFrame P}
    (hp : ∀ n, ContDiff ℝ ∞ fun s => hT.embed n (p s)) (i : Fin k) :
    ∃ q : (Fin k → ℝ) → FrameFields e.isFrame P, (∀ n, ContDiff ℝ ∞ fun s => hT.embed n (q s)) ∧
      ∀ n s, fderiv ℝ (fun s => hT.embed n (p s)) s (Pi.single i 1) = hT.embed n (q s) := by
  have h1 (s : Fin k → ℝ) : ∃ v : FrameFields e.isFrame P, ∀ n,
      fderiv ℝ (fun s => hT.embed n (p s)) s (Pi.single i 1) = hT.embed n v := by
    obtain ⟨q, hq⟩ := exists_derivative_of_contDiff hc
      (p := fun t : ℝ => p (s + t • Pi.single i 1)) fun n => (hp n).comp (by fun_prop)
    have h2 : HasDerivAt (fun t : ℝ => s + t • (Pi.single i 1 : Fin k → ℝ)) (Pi.single i 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (1 : ℝ))).const_add s
    exact ⟨q 0, fun n => (((hp n).differentiable (by simp)
      s).hasFDerivAt.comp_hasDerivAt_of_eq 0 h2 (by simp)).unique (hq n 0)⟩
  choose q hq using h1
  refine ⟨q, fun n => ?_, fun n s => hq s n⟩
  rw [← funext fun s => hq s n]
  exact ((hp n).fderiv_right (by simp)).clm_apply contDiff_const

/-- **Families which are smooth in every order** are smooth in the parameters and the point
together. -/
theorem contMDiff_of_contDiff_embed [FiniteDimensional ℝ P] [T2Space Y] [ConnectedSpace Y]
    (h : IsJetScale hT) (hc : HasSmoothCore hT) {z : (Fin k → ℝ) → FrameFields e.isFrame P}
    (hz : ∀ n, ContDiff ℝ ∞ fun s => hT.embed n (z s)) :
    ContMDiff (𝓘(ℝ, Fin k → ℝ).prod (𝓡 3)) 𝓘(ℝ, P) ∞ fun p : (Fin k → ℝ) × Y => z p.1 p.2 := by
  let Q : Type _ := {p : (Fin k → ℝ) → FrameFields e.isFrame P //
    ∀ n, ContDiff ℝ ∞ fun s => hT.embed n (p s)}
  have hd (p : Q) (i : Fin k) : ∃ q : Q, ∀ n s,
      fderiv ℝ (fun s => hT.embed n (p.1 s)) s (Pi.single i 1) = hT.embed n (q.1 s) :=
    let ⟨q, hq, h⟩ := exists_partial hc p.2 i
    ⟨⟨q, hq⟩, h⟩
  choose D hD using hd
  choose n C L hL hC using h.exists_evaluation
  let G (a : Q × List (Fin 3)) (p : (Fin k → ℝ) × Y) : P :=
    a.2.foldr (Manifold.frameDeriv e.toFun) ⇑(a.1.1 p.1) p.2
  -- the functions are continuous
  have hG (a : Q × List (Fin 3)) : Continuous (G a) := by
    obtain ⟨p, w⟩ := a
    refine continuous_iff_continuousAt.2 fun q => ?_
    have h1 : Tendsto (fun z : (Fin k → ℝ) × Y => L w z.2 (p.1 z.1 - p.1 q.1)) (𝓝 q) (𝓝 0) := by
      refine squeeze_zero_norm (fun z => hC w z.2 _) ?_
      have h2 := (((p.2 (n w)).continuous.comp continuous_fst).tendsto q).sub_const
        (hT.embed (n w) (p.1 q.1))
      simpa [map_sub] using h2.norm.const_mul (C w)
    have h3 := ((contMDiff_foldr_frameDeriv e.isFrame (p.1 q.1).contMDiff w).continuous.comp
      (continuous_snd (X := Fin k → ℝ))).tendsto q
    refine ((h1.add h3).congr fun z => ?_).trans_eq ?_
    · rw [map_sub, hL, hL, Function.comp_apply, sub_add_cancel]
    · rw [zero_add]
      rfl
  -- their derivatives in the parameters
  have hGs (a : Q × List (Fin 3)) (s : Fin k → ℝ) (y : Y) : HasFDerivAt (fun s => G a (s, y))
      (∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) i).smulRight
        (G (D a.1 i, a.2) (s, y))) s := by
    obtain ⟨p, w⟩ := a
    have h1 := ((p.2 (n w)).differentiable (by simp) s).hasFDerivAt
    have h2 (v : Fin k → ℝ) : fderiv ℝ (fun s => hT.embed (n w) (p.1 s)) s v =
        hT.embed (n w) (∑ i, v i • (D p i).1 s) := by
      conv_lhs => rw [pi_eq_sum_univ' v]
      simp only [map_sum, map_smul, hD]
    rw [hasFDerivAt_iff_isLittleO] at h1 ⊢
    refine (Asymptotics.IsBigO.of_bound (C w) (.of_forall fun s' => ?_)).trans_isLittleO h1
    rw [h2, ← map_sub, ← map_sub]
    refine le_trans (le_of_eq (congrArg _ ?_)) (hC w y _)
    have h3 (f : Fin k → FrameFields e.isFrame P) (v : Fin k → ℝ) :
        L w y (∑ i, v i • f i) = ∑ i, v i • L w y (f i) := by simp only [map_sum, map_smul]
    rw [LinearMap.map_sub, LinearMap.map_sub, h3]
    simp only [hL, G, _root_.sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply]
  -- smoothness in a chart
  have hU (x₀ : Y) (a : Q × List (Fin 3)) : ContDiffOn ℝ ∞
      (fun q : (Fin k → ℝ) × EuclideanSpace ℝ (Fin 3) => G a (q.1, (extChartAt (𝓡 3) x₀).symm q.2))
      (univ ×ˢ (extChartAt (𝓡 3) x₀).target) := by
    set U := (extChartAt (𝓡 3) x₀).target
    have hS : IsOpen (univ ×ˢ U : Set ((Fin k → ℝ) × EuclideanSpace ℝ (Fin 3))) :=
      isOpen_univ.prod (isOpen_extChartAt_target x₀)
    have hinv := (contDiffOn_inverse_chartFrameMap e x₀).1
    let G' (a : Q × List (Fin 3)) (q : (Fin k → ℝ) × EuclideanSpace ℝ (Fin 3)) : P :=
      G a (q.1, (extChartAt (𝓡 3) x₀).symm q.2)
    have hG' (a : Q × List (Fin 3)) : ContinuousOn (G' a) (univ ×ˢ U) :=
      (hG a).comp_continuousOn (continuousOn_fst.prodMk
        ((continuousOn_extChartAt_symm x₀).comp continuousOn_snd fun q hq => hq.2))
    let b (a : Q × List (Fin 3)) : Fin k ⊕ Fin 3 → Q × List (Fin 3) :=
      Sum.elim (fun i => (D a.1 i, a.2)) fun j => (a.1, j :: a.2)
    let c : Fin k ⊕ Fin 3 → (Fin k → ℝ) × EuclideanSpace ℝ (Fin 3) →
        (Fin k → ℝ) × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
      Sum.elim (fun i _ => (ContinuousLinearMap.proj i).comp (.fst ℝ _ _)) fun j q =>
        ((ContinuousLinearMap.proj j).comp (chartFrameMap e x₀ q.2).inverse).comp (.snd ℝ _ _)
    refine contDiffOn_of_forall_hasFDerivAt hS (G := G') (b := b) (c := c) (fun i => ?_)
      (fun a q hq => ?_) a
    · rcases i with i | j
      · exact contDiffOn_const
      · exact ((contDiffOn_const (c := ContinuousLinearMap.proj j)).clm_comp
          (hinv.comp contDiffOn_snd fun q hq => hq.2)).clm_comp contDiffOn_const
    · let L1 (q : (Fin k → ℝ) × EuclideanSpace ℝ (Fin 3)) : (Fin k → ℝ) →L[ℝ] P :=
        ∑ i, (ContinuousLinearMap.proj i).smulRight (G' (D a.1 i, a.2) q)
      let L2 (q : (Fin k → ℝ) × EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) →L[ℝ] P :=
        (∑ j, (ContinuousLinearMap.proj j).smulRight (G' (a.1, j :: a.2) q)).comp
          (chartFrameMap e x₀ q.2).inverse
      have hL1 : ContinuousOn L1 (univ ×ˢ U) := continuousOn_finsetSum _ fun i _ =>
        (ContinuousLinearMap.smulRightL ℝ (Fin k → ℝ) P
          (ContinuousLinearMap.proj i)).continuous.comp_continuousOn (hG' _)
      have hL2 : ContinuousOn L2 (univ ×ˢ U) := (continuousOn_finsetSum _ fun j _ =>
        (ContinuousLinearMap.smulRightL ℝ (Fin 3 → ℝ) P
          (ContinuousLinearMap.proj j)).continuous.comp_continuousOn (hG' _)).clm_comp
        (hinv.continuousOn.comp continuousOn_snd fun q hq => hq.2)
      refine (hasStrictFDerivAt_uncurry_coprod (f := fun s y => G' a (s, y))
        (f₁ := fun s y => L1 (s, y)) (f₂ := fun s y => L2 (s, y))
        (Eventually.of_forall fun p => hGs a p.1 ((extChartAt (𝓡 3) x₀).symm p.2))
        (Filter.eventually_of_mem (hS.mem_nhds hq) fun p hp => hasFDerivAt_chart e
          (Manifold.contMDiff_foldr_frameDeriv e.isFrame (a.1.1 p.1).contMDiff a.2) x₀ hp.2)
        (hL1.continuousAt (hS.mem_nhds hq))
        (hL2.continuousAt (hS.mem_nhds hq))).hasFDerivAt.congr_fderiv ?_
      refine ContinuousLinearMap.ext fun v => ?_
      change L1 q v.1 + L2 q v.2 = _
      simp [L1, L2, b, c, Fintype.sum_sum_type]
  intro p
  set φ := extChartAt (𝓡 3) p.2
  have h1 : ContMDiffOn (𝓘(ℝ, Fin k → ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) 𝓘(ℝ, P) ∞
      (fun q : (Fin k → ℝ) × EuclideanSpace ℝ (Fin 3) => z q.1 (φ.symm q.2))
      (univ ×ˢ φ.target) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (hU p.2 (⟨z, hz⟩, [])).contMDiffOn
  have h2 : ContMDiffOn (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ φ φ.source := by
    simpa [φ, extChartAt_source] using contMDiffOn_extChartAt (I := 𝓡 3) (n := ∞) (x := p.2)
  have h3 := h1.comp (contMDiffOn_fst.prodMk (h2.comp (t := φ.source)
      (contMDiffOn_snd (I := 𝓘(ℝ, Fin k → ℝ)) (s := (univ ×ˢ φ.source : Set ((Fin k → ℝ) × Y))))
      fun q hq => hq.2)) fun q hq => ⟨hq.1, φ.map_source hq.2⟩
  refine (h3.congr fun q hq => ?_).contMDiffAt
    ((isOpen_univ.prod (isOpen_extChartAt_source p.2)).mem_nhds
      ⟨trivial, mem_extChartAt_source p.2⟩)
  exact (congrArg (z q.1) (φ.left_inv hq.2)).symm

/-- The vectors of which a family in the completion consists if it has lifts to all orders. -/
theorem exists_embed_eq_of_lifts (hc : HasSmoothCore hT)
    {Z : (Fin k → ℝ) → Completion (FrameFields e.isFrame P)}
    (hZ : ∀ n, ∃ Z' : (Fin k → ℝ) → Completion (FrameFields e.isFrame P),
      ContDiff ℝ ∞ Z' ∧ ∀ s, (hT.inclusion ^ n) (Z' s) = Z s) (m : ℕ) :
    ∃ z : (Fin k → ℝ) → FrameFields e.isFrame P, (∀ s, hT.embed m (z s) = Z s) ∧
      ∀ n, ContDiff ℝ ∞ fun s => hT.embed n (z s) := by
  choose Z' hZ' hZ'' using hZ
  have h1 (n : ℕ) (s : Fin k → ℝ) :
      (hT.inclusion ^ (m + n)) (Z' n s) = (hT.inclusion ^ m) (Z s) := by
    rw [pow_add, ← hZ'' n s]
    rfl
  have h2 (s : Fin k → ℝ) : ∃ z : FrameFields e.isFrame P,
      (z : Completion (FrameFields e.isFrame P)) = (hT.inclusion ^ m) (Z s) := by
    refine hc _ fun n => ⟨(hT.inclusion ^ m) (Z' n s), ?_⟩
    rw [← h1 n s, add_comm, pow_add]
    rfl
  choose z hz using h2
  have h3 (n : ℕ) (s : Fin k → ℝ) : hT.embed (m + n) (z s) = Z' n s :=
    hT.injective_inclusion_pow (m + n) ((inclusion_pow_embed_self hT _ _).trans
      ((hz s).trans (h1 n s).symm))
  refine ⟨z, fun s => hT.injective_inclusion_pow m ((inclusion_pow_embed_self hT _ _).trans (hz s)),
    fun n => ?_⟩
  have h4 (s : Fin k → ℝ) : hT.embed n (z s) = (hT.inclusion ^ m) (Z' n s) := by
    rw [← h3, add_comm, hT.inclusion_pow_embed]
  rw [funext h4]
  exact (hT.inclusion ^ m).contDiff.comp (hZ' n)

/-- **Families of pairs which lift to all orders** of the free operator are smooth. -/
theorem exists_isSmoothFamily_of_lifts [T2Space Y] [ConnectedSpace Y]
    {u : (x : Y) → TangentSpace (𝓡 3) x}
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
    {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)}
    {Z : (Fin k → ℝ) → Completion (FrameFields e.isFrame SpinorPair)}
    (hZ : ∀ n, ∃ Z' : (Fin k → ℝ) → Completion (FrameFields e.isFrame SpinorPair),
      ContDiff ℝ ∞ Z' ∧ ∀ s, (hT.inclusion ^ n) (Z' s) = Z s) :
    ∃ z : (Fin k → ℝ) → FrameFields e.isFrame SpinorPair, (∀ s, hT.embed 2 (z s) = Z s) ∧
      IsSmoothFamily fun s => (extendedSection.symm ⇑(z s)).2 := by
  have hc := hasSmoothCore_freeOperator hu hu0 hn hT
  obtain ⟨z, hz, hzs⟩ := exists_embed_eq_of_lifts hc hZ 2
  have h1 := extendedValue.symm.contDiff.contMDiff.comp
    (contMDiff_of_contDiff_embed (isJetScale_freeOperator hu hu0 hn hT) hc hzs)
  exact ⟨z, hz, (contDiff_fst.comp contDiff_snd).contMDiff.comp h1,
    (contDiff_snd.comp contDiff_snd).contMDiff.comp h1⟩

end MonopoleFloer
