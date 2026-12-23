/-
A decomposing surface crosses the edges of the annuli.
-/
import Canon.Lemmas.Sutured.BoundaryCoordinate
import Canon.Lemmas.Sutured.Decomposition.Move
import Canon.Sutured.DecomposingSurface

/-!
# Crossing the edges

The fibre of the product neighbourhood over a point of the boundary in an edge runs in that edge,
so it is not tangent to the boundary curve through the point: the height across the annulus is a
coordinate on that curve there.  So no path in the trace of the surface on the annuli runs through
an edge.

## Main results

* `Sutured.GoodSurface.exists_edge_coordinate`: the height is a coordinate of the boundary curve.
* `Sutured.GoodSurface.notMem_surfaceR_of_path`: paths in the annuli do not run through edges.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold Filter Module

noncomputable section

namespace Sutured.GoodSurface

attribute [local instance] boundaryCharts isManifold_boundaryCharts

/-- The boundary of a surface is a curve, with the restricted charts. -/
@[instance_reducible] def curveCharts (F : Type*) [TopologicalSpace F]
    [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] :
    ChartedSpace (EuclideanSpace ℝ (Fin 1)) ((𝓡∂ 2).boundary F) :=
  Manifold.BoundaryChart.boundaryChartedSpace 2 F

attribute [local instance] curveCharts

/-- The boundary of a smooth surface is a smooth curve. -/
theorem isManifold_curveCharts (F : Type*) [TopologicalSpace F]
    [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] :
    IsManifold (𝓡 1) ∞ ((𝓡∂ 2).boundary F) :=
  Manifold.BoundaryChart.isManifold_boundary 2 F

attribute [local instance] isManifold_curveCharts

/-- The inclusion of the boundary curve is smooth, with injective differentials. -/
theorem curveCharts_subtypeVal (F : Type*) [TopologicalSpace F]
    [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] :
    ContMDiff (𝓡 1) (𝓡∂ 2) ∞ (Subtype.val : (𝓡∂ 2).boundary F → F) ∧
      ∀ b, Injective (mfderiv (𝓡 1) (𝓡∂ 2) (Subtype.val : (𝓡∂ 2).boundary F → F) b) := by
  refine ⟨Manifold.BoundaryChart.contMDiff_subtypeVal _
    (Manifold.BoundaryChart.chartsRestrict_boundaryChartedSpace 2 F),
    fun b (v : EuclideanSpace ℝ (Fin 1)) (v' : EuclideanSpace ℝ (Fin 1)) h => ?_⟩
  have e := Manifold.BoundaryChart.mfderiv_subtypeVal (n := 2) _
    (Manifold.BoundaryChart.chartsRestrict_boundaryChartedSpace 2 F) b
  have h' : Manifold.BoundaryStatement.insertZero 2 v =
      Manifold.BoundaryStatement.insertZero 2 v' := (e v).symm.trans (h.trans (e v'))
  refine WithLp.ofLp_injective 2 (funext fun i => ?_)
  rw [Subsingleton.elim i 0]
  have := congrArg (fun q : EuclideanSpace ℝ (Fin 2) => q 1) h'
  simpa [Manifold.BoundaryStatement.insertZero] using this

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} (S : DecomposingSurface γ)

/-- The middle of the neighbourhood over the boundary of the surface, into the boundary of `M`. -/
theorem tube_mem_boundary (x : (𝓡∂ 2).boundary S.Surface) (t : ℝ) :
    S.tube (x.1, t) ∈ (𝓡∂ 3).boundary M :=
  (S.isDecomposingTube.2.2.2.1 (x.1, t)).2 x.2

/-- **The height is a coordinate:** where a boundary curve meets an edge, the collar height maps a
neighbourhood in the curve injectively onto a neighbourhood of the height of the edge. -/
theorem exists_edge_coordinate (x : (𝓡∂ 2).boundary S.Surface) {i : Fin γ.numAnnuli} {z : Circle}
    {t : ℝ} (ht : t = 1 ∨ t = -1) (he : γ.collar i (z, t) = S.tube (x.1, 0)) :
    ∃ (U : Set ((𝓡∂ 2).boundary S.Surface)) (h : (𝓡∂ 2).boundary S.Surface → ℝ),
      IsOpen U ∧ x ∈ U ∧ InjOn h U ∧ ContinuousOn h U ∧ h x = t ∧
      (∀ V ∈ 𝓝 x, h '' (U ∩ V) ∈ 𝓝 t) ∧
      ∀ y ∈ U, ∃ w, γ.collar i (w, h y) = S.tube (y.1, 0) := by
  obtain ⟨hval, hvald⟩ := curveCharts_subtypeVal S.Surface
  let F : (𝓡∂ 2).boundary S.Surface × ℝ → (𝓡∂ 3).boundary M :=
    fun q => ⟨S.tube (q.1.1, q.2), tube_mem_boundary S q.1 q.2⟩
  let P : (𝓡∂ 2).boundary S.Surface × ℝ → S.Surface × ℝ := Prod.map Subtype.val id
  have hP : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ P :=
    hval.prodMap contMDiff_id
  have hF : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 2) ∞ F := fun q =>
    (Manifold.contMDiffWithinAt_boundary_iff (m := 2) (cs := boundaryCharts M)
      (Manifold.BoundaryChart.chartsRestrict_boundaryChartedSpace 3 M)).2
      ((S.isDecomposingTube.1.comp hP) q)
  have hl := γ.isLocalDiffeomorph_collarToBoundary i (z, t)
  have he' : F (x, 0) = γ.collarToBoundary i (z, t) := Subtype.ext he.symm
  set L : (𝓡∂ 2).boundary S.Surface × ℝ → Circle × ℝ := fun q => hl.localInverse (F q) with hL
  have hL0 : L (x, 0) = (z, t) := by
    show hl.localInverse (F (x, 0)) = _
    rw [he']
    exact hl.localInverse_left_inv hl.localInverse_mem_target
  have hsrc : ∀ᶠ q in 𝓝 (x, (0 : ℝ)), F q ∈ hl.localInverse.source :=
    hF.continuous.continuousAt.eventually_mem
      (hl.localInverse.open_source.mem_nhds (he' ▸ hl.localInverse_mem_source))
  have hLF : (fun q => γ.collar i (L q)) =ᶠ[𝓝 (x, (0 : ℝ))] fun q => S.tube (P q) := by
    filter_upwards [hsrc] with q hq
    exact congrArg Subtype.val (hl.localInverse_right_inv hq)
  have hLs : ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ L (x, 0) :=
    (he' ▸ hl.localInverse_contMDiffAt : ContMDiffAt (𝓡 2) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞
      hl.localInverse (F (x, 0))).comp (x, (0 : ℝ)) (hF _)
  have hLd := hLs.mdifferentiableAt (by simp)
  -- the differential of the change of coordinates is bijective
  set A : (EuclideanSpace ℝ (Fin 1) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 1) × ℝ :=
    mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) L (x, 0) with hA
  have hPinj : Injective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) P (x, 0)) := by
    rw [show P = Prod.map (Subtype.val : (𝓡∂ 2).boundary S.Surface → S.Surface) id from rfl,
      mfderiv_prodMap (p := (x, (0 : ℝ))) ((hval x).mdifferentiableAt (by simp))
        mdifferentiableAt_id, mfderiv_id]
    exact (hvald x).prodMap injective_id
  have hAinj : Injective A := fun v w hvw => by
    refine hPinj ((S.isDecomposingTube.2.2.1 (x.1, (0 : ℝ))).1 ?_)
    have h1 := mfderiv_comp (I := (𝓡 1).prod 𝓘(ℝ, ℝ)) (I' := (𝓡 1).prod 𝓘(ℝ, ℝ)) (I'' := 𝓡∂ 3)
      (x, (0 : ℝ)) (g := γ.collar i) (((γ.collar i).contMDiff _).mdifferentiableAt (by simp)) hLd
    have h2 := mfderiv_comp (I := (𝓡 1).prod 𝓘(ℝ, ℝ)) (I' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (I'' := 𝓡∂ 3)
      (x, (0 : ℝ)) (g := S.tube) ((S.isDecomposingTube.1 _).mdifferentiableAt (by simp))
      ((hP _).mdifferentiableAt (by simp))
    have h3 : mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) (S.tube ∘ P) (x, 0) =
        mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) (γ.collar i ∘ L) (x, 0) := hLF.symm.mfderiv_eq
    have hv := DFunLike.congr_fun h3 v
    have hw := DFunLike.congr_fun h3 w
    rw [h1, h2] at hv hw
    refine hv.trans (Eq.trans ?_ hw.symm)
    exact congrArg (fun a : EuclideanSpace ℝ (Fin 1) × ℝ =>
      (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) (γ.collar i) (L (x, 0)) a :
        EuclideanSpace ℝ (Fin 3))) hvw
  have hAsurj : Surjective A :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := A.toLinearMap) rfl).1 hAinj
  -- along the fibre the height stays at the edge
  have hfib : ∀ᶠ s in 𝓝 (0 : ℝ), (L (x, s)).2 = t := by
    have hc : Continuous fun s : ℝ => (x, s) := continuous_const.prodMk continuous_id
    have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), γ.collar i (L (x, s)) = S.tube (x.1, s) :=
      hc.continuousAt.eventually hLF
    have h2 : ∀ᶠ s in 𝓝 (0 : ℝ), s ∈ Icc (-1 : ℝ) 1 := Icc_mem_nhds (by norm_num) (by norm_num)
    have h3 : ∀ᶠ s in 𝓝 (0 : ℝ), |(L (x, s)).2 - t| < 1 :=
      ((continuous_snd.continuousAt.comp (hLd.continuousAt.comp hc.continuousAt)).sub
        continuousAt_const).abs.eventually (gt_mem_nhds (by simp [hL0]))
    filter_upwards [h1, h2, h3] with s hs hs2 hs3
    obtain ⟨hp, hm, ha⟩ := S.isDecomposingTube.2.2.2.2.2.1 x.1 x.2 s hs2
    rw [← hs, ← he, γ.mem_rPlus_iff, γ.mem_rPlus_iff] at hp
    rw [← hs, ← he, γ.mem_rMinus_iff, γ.mem_rMinus_iff] at hm
    rw [← hs, ← he, γ.collar_mem_annuli_iff, γ.collar_mem_annuli_iff] at ha
    obtain ⟨a1, a2⟩ := ha.2 (by rcases ht with rfl | rfl <;> constructor <;> norm_num)
    rcases ht with rfl | rfl
    · exact le_antisymm a2 (hp.2 le_rfl)
    · exact le_antisymm (hm.2 le_rfl) a1
  set h : (𝓡∂ 2).boundary S.Surface → ℝ := fun y => (L (y, 0)).2 with hh
  have hj : HasMFDerivAt (𝓡 1) ((𝓡 1).prod 𝓘(ℝ, ℝ))
      (fun y : (𝓡∂ 2).boundary S.Surface => (y, (0 : ℝ))) x
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))).prod 0) :=
    (hasMFDerivAt_id x).prodMk (hasMFDerivAt_const (0 : ℝ) x)
  have hA' : HasMFDerivAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) L (x, 0) A := hLd.hasMFDerivAt
  let π : (EuclideanSpace ℝ (Fin 1) × ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) ℝ
  let ι : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) × ℝ :=
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))).prod 0
  let D : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := (π.comp A).comp ι
  have hπA := (hasMFDerivAt_snd (I := 𝓡 1) (I' := 𝓘(ℝ, ℝ)) (L (x, 0))).comp (x, (0 : ℝ)) hA'
  have hhd : HasMFDerivAt (𝓡 1) 𝓘(ℝ, ℝ) h x D :=
    HasMFDerivAt.comp (g := Prod.snd ∘ L) x hπA hj
  -- the fibre direction does not change the height
  have hzero : π (A (0, 1)) = 0 := by
    have hc : HasMFDerivAt 𝓘(ℝ, ℝ) ((𝓡 1).prod 𝓘(ℝ, ℝ)) (fun s : ℝ => (x, s)) 0
        ((0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)).prod (ContinuousLinearMap.id ℝ ℝ)) :=
      (hasMFDerivAt_const x (0 : ℝ)).prodMk (hasMFDerivAt_id (0 : ℝ))
    have h1 := ((hasMFDerivAt_snd (I := 𝓡 1) (I' := 𝓘(ℝ, ℝ)) (L (x, 0))).comp (x, (0 : ℝ))
      hA').comp (0 : ℝ) hc
    have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => (L (x, s)).2) 0 (0 : ℝ →L[ℝ] ℝ) :=
      (hasMFDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hfib
    exact DFunLike.congr_fun (hasMFDerivAt_unique h1 h2) (1 : ℝ)
  have hDinj : Injective D := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => by_contra fun hv0 => ?_
    obtain ⟨w, hw⟩ := hAsurj (0, 1)
    have hsplit : π (A w) = w.1 0 / v 0 * D v + w.2 * π (A (0, 1)) := by
      have hv0' : v 0 ≠ 0 := fun h0 => hv0 (by ext k; fin_cases k; exact h0)
      have : w =
          (w.1 0 / v 0) • (v, (0 : ℝ)) + w.2 • ((0 : EuclideanSpace ℝ (Fin 1)), (1 : ℝ)) := by
        refine Prod.ext ?_ (by simp)
        ext k
        fin_cases k
        simp [div_mul_cancel₀ _ hv0']
      conv_lhs => rw [this]
      rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul]
      rfl
    rw [hv, hzero, hw] at hsplit
    simp [π] at hsplit
  have hDb : Bijective D := ⟨hDinj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D.toLinearMap) (by simp)).1
      hDinj⟩
  have hhs : ∀ᶠ y in 𝓝 x, ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ h y := by
    have hev : ∀ᶠ q in 𝓝 (x, (0 : ℝ)), ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞
        L q := by
      filter_upwards [hsrc] with q hq
      exact ((hl.localInverse.contMDiffOn _ hq).contMDiffAt
        (hl.localInverse.open_source.mem_nhds hq)).comp q (hF _)
    filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.eventually hev] with y hy
    have h0 : ContMDiffAt (𝓡 1) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞
        (fun y : (𝓡∂ 2).boundary S.Surface => (y, (0 : ℝ))) y :=
      contMDiffAt_id.prodMk contMDiffAt_const
    exact ContMDiffAt.comp (g := Prod.snd ∘ L) y (contMDiff_snd.contMDiffAt.comp _ hy) h0
  have hld : IsLocalDiffeomorphAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ h x :=
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint hhs (by rw [hhd.mfderiv]; exact hDb)
  obtain ⟨Φ, hxΦ, hΦ⟩ := hld
  obtain ⟨V, hV, hVo, hxV⟩ := eventually_nhds_iff.1
    ((continuous_id.prodMk continuous_const).continuousAt.eventually hLF :
      ∀ᶠ y in 𝓝 x, γ.collar i (L (y, 0)) = S.tube (P (y, 0)))
  refine ⟨Φ.source ∩ V, h, Φ.open_source.inter hVo, ⟨hxΦ, hxV⟩,
    fun a ha b hb hab => Φ.injOn ha.1 hb.1 (by rw [← hΦ ha.1, ← hΦ hb.1, hab]),
    (Φ.contMDiffOn.continuousOn.mono inter_subset_left).congr fun a ha => hΦ ha.1,
    by simp [hh, hL0], fun W hW => ?_, fun y hy => ⟨(L (y, 0)).1, hV y hy.2⟩⟩
  rw [image_congr fun a (ha : a ∈ (Φ.source ∩ V) ∩ W) => hΦ ha.1.1]
  have : Φ.toOpenPartialHomeomorph x = t := by
    show Φ x = t
    rw [← hΦ hxΦ]
    simp [hh, hL0]
  exact this ▸ Φ.toOpenPartialHomeomorph.image_mem_nhds hxΦ
    (inter_mem ((Φ.open_source.inter hVo).mem_nhds ⟨hxΦ, hxV⟩) hW)

/-- **No path in the trace on the annuli runs through an edge.** -/
theorem notMem_surfaceR_of_path {a b τ : ℝ} (hτ : τ ∈ Ioo a b) {c : ℝ → M}
    (hc : ContinuousOn c (Ioo a b)) (hi : InjOn c (Ioo a b))
    (hmem : ∀ s ∈ Ioo a b, c s ∈ S.carrier ∩ γ.annuli) : c τ ∉ γ.surfaceR := by
  intro hR
  let e : (𝓡∂ 2).boundary S.Surface → M := fun y => S.tube (y.1, 0)
  have hemb : Topology.IsEmbedding e :=
    (S.isDecomposingTube.2.1.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))).comp
      Topology.IsEmbedding.subtypeVal
  have hlift : ∀ s ∈ Ioo a b, ∃ y, e y = c s := fun s hs => by
    obtain ⟨⟨⟨p, r⟩, (hr : r = 0), hp⟩, hA⟩ := hmem s hs
    subst hr
    obtain ⟨j, q, -, hq⟩ := mem_iUnion.1 hA
    exact ⟨⟨p, (S.isDecomposingTube.2.2.2.1 (p, 0)).1
      (hp ▸ hq ▸ γ.collar_subset j (mem_range_self q))⟩, hp⟩
  obtain ⟨x, hx⟩ := hlift τ hτ
  obtain ⟨i, ⟨z, t⟩, ht, he⟩ := mem_iUnion.1 (hmem τ hτ).2
  have ht' : t = 1 ∨ t = -1 := by
    rcases hR with h | h <;> rw [← he] at h
    · exact Or.inl (le_antisymm ht.2 ((γ.mem_rPlus_iff i _).1 h))
    · exact Or.inr (le_antisymm ((γ.mem_rMinus_iff i _).1 h) ht.1)
  obtain ⟨U, h, hU, hxU, hhi, hhc, hht, -, hcol⟩ :=
    exists_edge_coordinate S x ht' (he.trans hx.symm)
  have : Nonempty ((𝓡∂ 2).boundary S.Surface) := ⟨x⟩
  set l : ℝ → (𝓡∂ 2).boundary S.Surface := fun s => invFun e (c s)
  have hel : ∀ s ∈ Ioo a b, e (l s) = c s := fun s hs => invFun_eq (hlift s hs)
  have hlc : ContinuousOn l (Ioo a b) :=
    hemb.isInducing.continuousOn_iff.2 (hc.congr fun s hs => hel s hs)
  have hlx : l τ = x := by
    show invFun e (c τ) = x
    rw [← hx]
    exact leftInverse_invFun hemb.injective x
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem (Ioo_mem_nhds hτ.1 hτ.2)
    ((hlc.continuousAt (Ioo_mem_nhds hτ.1 hτ.2)).preimage_mem_nhds (hU.mem_nhds (hlx ▸ hxU))))
  have hsub : ∀ s ∈ Ioo (τ - ε) (τ + ε), s ∈ Ioo a b ∧ l s ∈ U := fun s hs =>
    hball (by rwa [Real.ball_eq_Ioo])
  have hval : ∀ s ∈ Ioo (τ - ε) (τ + ε), h (l s) ∈ Icc (-1 : ℝ) 1 := fun s hs => by
    obtain ⟨h1, h2⟩ := hsub s hs
    obtain ⟨w, hw⟩ := hcol _ h2
    have := (hmem s h1).2
    rw [← hel s h1, show e (l s) = γ.collar i (w, h (l s)) from hw.symm,
      γ.collar_mem_annuli_iff] at this
    exact this
  have hgc : ContinuousOn (fun s => h (l s)) (Ioo (τ - ε) (τ + ε)) :=
    hhc.comp (hlc.mono fun s hs => (hsub s hs).1) fun s hs => (hsub s hs).2
  have hgi : InjOn (fun s => h (l s)) (Ioo (τ - ε) (τ + ε)) := fun s hs s' hs' hss =>
    hi (hsub s hs).1 (hsub s' hs').1 (by
      rw [← hel s (hsub s hs).1, ← hel s' (hsub s' hs').1,
        hhi (hsub s hs).2 (hsub s' hs').2 hss])
  have h0 : τ ∈ Ioo (τ - ε) (τ + ε) := ⟨by linarith, by linarith⟩
  have hm : τ - ε / 2 ∈ Ioo (τ - ε) (τ + ε) := ⟨by linarith, by linarith⟩
  have hp : τ + ε / 2 ∈ Ioo (τ - ε) (τ + ε) := ⟨by linarith, by linarith⟩
  have hgt : h (l τ) = t := by rw [hlx, hht]
  rcases ContinuousOn.strictMonoOn_of_injOn_Ioo (by linarith) hgc hgi with
    hmo | hmo <;> rcases ht' with rfl | rfl
  · linarith [hmo h0 hp (by linarith), (hval _ hp).2]
  · linarith [hmo hm h0 (by linarith), (hval _ hm).1]
  · linarith [hmo hm h0 (by linarith), (hval _ hm).2]
  · linarith [hmo h0 hp (by linarith), (hval _ hp).1]

end Sutured.GoodSurface
