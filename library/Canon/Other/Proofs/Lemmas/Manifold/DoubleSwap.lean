import Canon.Other.Proofs.Lemmas.Manifold.DoubleComponents
import Canon.Other.Proofs.Lemmas.Manifold.OrientedHomeomorphTrans
import Canon.Other.Proofs.Lemmas.Manifold.OrientationAt

/-!
# Exchanging the copies of a double

A map is orientation preserving at a point when it carries one open embedding of a manifold to
another and both preserve the orientation. So when a manifold has empty boundary, the exchange of
the two copies in its double reverses the orientation of the double.

## Main results

* `Canon.IsTopologicallyOrientationPreserving.at_of_comp`;
* `Canon.IsDoubleAlong.isOpen_range_left`, `isOpen_range_right`: the copies are open;
* `Canon.IsDoubleAlong.exists_swap`: the exchange.
-/

noncomputable section

open Set Filter Topology TopologicalSpace Function
open scoped Manifold

namespace Canon

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M] {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) 1 N] {N' : Type*}
  [TopologicalSpace N'] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N'] [IsManifold (𝓡 n) 1 N']
  {o : ManifoldOrientation I M} {oN : ManifoldOrientation (𝓡 n) N}
  {oN' : ManifoldOrientation (𝓡 n) N'}

/-- The opposite orientation restricts to the opposite of the restriction. -/
theorem ManifoldOrientation.neg_restrict {o : ManifoldOrientation I M} (U : Opens M) :
    (-o).restrict U = -o.restrict U := by
  ext1
  funext x
  rw [ManifoldOrientation.orient_restrict]
  exact (congrArg Neg.neg (o.orient_restrict U x)).symm

/-- A map preserving orientations preserves the opposite ones, also from a manifold with
boundary. -/
theorem IsTopologicallyOrientationPreserving.neg_neg_orientations {f : M → N}
    (h : IsTopologicallyOrientationPreserving o oN f) :
    IsTopologicallyOrientationPreserving (-o) (-oN) f := by
  refine ⟨h.1, fun x hx => ?_⟩
  obtain ⟨L, hL, hd⟩ := h.2 x hx
  exact ⟨L, preservesOrientation_neg_iff.2 hL, hd⟩

/-- A map which carries an open embedding to an injective map preserves orientation at the image of
an interior point when both maps preserve it. -/
theorem IsTopologicallyOrientationPreserving.at_of_comp {f : M → N} {g : M → N'} {Φ : N → N'}
    (hf : IsTopologicallyOrientationPreserving o oN f) (hfe : IsOpenEmbedding f)
    (hg : IsTopologicallyOrientationPreserving o oN' g) (hgi : Injective g)
    (hΦ : ∀ x, Φ (f x) = g x) {x : M} (hx : I.IsInteriorPoint x) :
    IsTopologicallyOrientationPreservingAt oN oN' Φ (f x) := by
  have : Nonempty M := ⟨x⟩
  obtain ⟨A, hA, hAd⟩ := hf.2 x hx
  obtain ⟨B, hB, hBd⟩ := hg.2 x hx
  refine ⟨A.symm.trans B, (hA.symm A.apply_symm_apply).comp (hΦ x ▸ hB), ?_⟩
  rw [hΦ x]
  set c := extChartAt I x with hc
  set d := extChartAt (𝓡 n) (f x) with hd
  set e := extChartAt (𝓡 n) (g x) with he
  set φ := hfe.toOpenPartialHomeomorph f with hφ
  have hφl : ∀ y, φ.symm (f y) = y := fun y => φ.left_inv (mem_univ y)
  set F := fun v => A.symm (d (f (c.symm v)))
  set G := fun v => B.symm (e (g (c.symm v)))
  set K := fun v => c (φ.symm (d.symm (A v)))
  have hca : c.symm (c x) = x := c.left_inv (mem_extChartAt_source x)
  have hci : c x ∈ interior c.target := ModelWithCorners.isInteriorPoint_iff.1 hx
  -- the part of the manifold read in both charts
  set T := c.source ∩ c ⁻¹' interior c.target ∩ g ⁻¹' e.source
  have hT : IsOpen T := (isOpen_extChartAt_preimage' x isOpen_interior).inter
    (hg.1.isOpen_preimage _ (isOpen_extChartAt_source _))
  have hxT : x ∈ T := ⟨⟨mem_extChartAt_source x, hci⟩, mem_extChartAt_source (g x)⟩
  set S := A ⁻¹' (d.target ∩ d.symm ⁻¹' (f '' T))
  have hS : IsOpen S := A.continuous.isOpen_preimage _
    ((continuousOn_extChartAt_symm (f x)).isOpen_inter_preimage (isOpen_extChartAt_target _)
      (hfe.isOpenMap T hT))
  have hq : F (c x) = A.symm (d (f x)) := by simp only [F, hca]
  have hqS : F (c x) ∈ S := by
    rw [hq]
    refine ⟨?_, ?_⟩
    · rw [A.apply_symm_apply]
      exact d.map_source (mem_extChartAt_source _)
    · rw [mem_preimage, A.apply_symm_apply, d.left_inv (mem_extChartAt_source _)]
      exact ⟨x, hxT, rfl⟩
  have hKS : ∀ v ∈ S, ContinuousAt K v := by
    rintro v ⟨hv₁, y, hy, hyv⟩
    have h₁ : ContinuousAt (fun w => d.symm (A w)) v :=
      (continuousAt_extChartAt_symm'' hv₁).comp A.continuous.continuousAt
    have h₂ : ContinuousAt φ.symm (d.symm (A v)) := φ.continuousAt_symm (by
      rw [← hyv, hφ, IsOpenEmbedding.toOpenPartialHomeomorph_target]
      exact mem_range_self y)
    have h₃ : ContinuousAt c (φ.symm (d.symm (A v))) := by
      rw [← hyv, hφl]
      exact continuousAt_extChartAt' hy.1.1
    exact ContinuousAt.comp (g := c) (f := fun w => φ.symm (d.symm (A w))) h₃
      (h₂.comp (f := fun w => d.symm (A w)) h₁)
  have hKc : ∀ᶠ v in 𝓝 (F (c x)), ContinuousAt K v :=
    eventually_of_mem (hS.mem_nhds hqS) hKS
  have hKi : InjOn K S := by
    intro v hv w hw hvw
    obtain ⟨hv₁, y, hy, hyv⟩ := hv
    obtain ⟨hw₁, z, hz, hzw⟩ := hw
    simp only [K, ← hyv, ← hzw, hφl] at hvw
    have hyz := c.injOn hy.1.1 hz.1.1 hvw
    subst hyz
    exact A.injective (d.symm.injOn hv₁ hw₁ (hyv.symm.trans hzw))
  have hKne : ∀ᶠ v in 𝓝[≠] (F (c x)), K v ≠ K (F (c x)) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hS.mem_nhds hqS), self_mem_nhdsWithin]
      with v hv hne h using hne (hKi hv hqS h)
  -- the inverse of `F` preserves orientation
  set Nx := interior c.target ∩ c.symm ⁻¹' (f ⁻¹' d.source ∩ g ⁻¹' e.source)
  have hNx : IsOpen Nx :=
    ((continuousOn_extChartAt_symm x).mono interior_subset).isOpen_inter_preimage
    isOpen_interior ((hf.1.isOpen_preimage _ (isOpen_extChartAt_source _)).inter
      (hg.1.isOpen_preimage _ (isOpen_extChartAt_source _)))
  have hxN : c x ∈ Nx := ⟨hci, by
    rw [mem_preimage, hca]; exact ⟨mem_extChartAt_source _, mem_extChartAt_source _⟩⟩
  have hcc : ∀ v ∈ Nx, ContinuousAt c.symm v := fun v hv =>
    ((continuousOn_extChartAt_symm x).mono interior_subset).continuousAt
      (isOpen_interior.mem_nhds hv.1)
  have hFc : ContinuousAt F (c x) := by
    refine A.symm.continuous.continuousAt.comp (f := fun v => d (f (c.symm v))) ?_
    refine ContinuousAt.comp (g := d) ?_ (hf.1.continuousAt.comp (hcc _ hxN))
    simp only [hca]
    exact continuousAt_extChartAt (f x)
  have hKF : ∀ᶠ v in 𝓝 (c x), K (F v) = v := by
    filter_upwards [hNx.mem_nhds hxN] with v hv
    simp only [K, F, A.apply_symm_apply, d.left_inv hv.2.1, hφl,
      c.right_inv (interior_subset hv.1)]
  obtain ⟨β, hβ⟩ := exists_hasLocalClass
    (fun v hv => (hKS v hv).continuousWithinAt) hKi (hS.mem_nhds hqS)
  have hcomp := hβ.comp (f := F) (show HasLocalClass F (c x) (sphereToPunctured n) from hAd)
    hFc hKc hKne
  rw [sphereClassComp_sphereToPunctured] at hcomp
  have hK : IsOrientationPreservingAt K (F (c x)) :=
    hβ.of_homotopic ((hcomp.congr hKF).homotopic (isOrientationPreservingAt_id _))
  -- `G` after the inverse of `F`
  have hKx : K (F (c x)) = c x := hKF.self_of_nhds
  have hGc : ∀ᶠ v in 𝓝 (c x), ContinuousAt G v := by
    filter_upwards [hNx.mem_nhds hxN] with v hv
    refine B.symm.continuous.continuousAt.comp (f := fun v => e (g (c.symm v))) ?_
    exact ContinuousAt.comp (g := e) (continuousAt_extChartAt' hv.2.2)
      (hg.1.continuousAt.comp (hcc v hv))
  have hGi : InjOn G Nx := fun v hv w hw h => c.symm.injOn (interior_subset hv.1)
    (interior_subset hw.1) (hgi (e.injOn hv.2.2 hw.2.2 (B.symm.injective h)))
  have hGne : ∀ᶠ v in 𝓝[≠] (c x), G v ≠ G (c x) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hNx.mem_nhds hxN), self_mem_nhdsWithin]
      with v hv hne h using hne (hGi hv hxN h)
  have hH : IsOrientationPreservingAt (G ∘ K) (F (c x)) :=
    IsOrientationPreservingAt.comp (hKx.symm ▸ hBd) hK hKc.self_of_nhds (hKx.symm ▸ hGc)
      (hKx.symm ▸ hGne)
  have hKN : ∀ᶠ v in 𝓝 (F (c x)), K v ∈ Nx :=
    hKc.self_of_nhds.preimage_mem_nhds (hNx.mem_nhds (hKx.symm ▸ hxN))
  have hHc : ∀ᶠ v in 𝓝 (F (c x)), ContinuousAt (G ∘ K) v := by
    filter_upwards [hKc, hKc.self_of_nhds.preimage_mem_nhds (hKx.symm ▸ hGc)] with v hv hv'
    exact ContinuousAt.comp hv' hv
  have hHne : ∀ᶠ v in 𝓝[≠] (F (c x)), (G ∘ K) v ≠ (G ∘ K) (F (c x)) := by
    filter_upwards [hKne, mem_nhdsWithin_of_mem_nhds hKN] with v hv hv' h
    exact hv (hGi hv' (hKx.symm ▸ hxN) h)
  have hp : A.symm (d (f x)) = F (c x) := hq.symm
  rw [← hp] at hH hHc hHne
  have hfin := hH.conj A.symm hHc hHne
  rw [isOrientationPreservingAt_iff] at hfin ⊢
  refine hfin.congr ?_
  have hsrc : ∀ᶠ v in 𝓝 (d (f x)), v ∈ d.target ∧ d.symm v ∈ f '' T := by
    refine ((continuousOn_extChartAt_symm (f x)).isOpen_inter_preimage
      (isOpen_extChartAt_target _) (hfe.isOpenMap T hT)).mem_nhds ⟨d.map_source
        (mem_extChartAt_source _), ?_⟩
    rw [mem_preimage, d.left_inv (mem_extChartAt_source _)]
    exact ⟨x, hxT, rfl⟩
  filter_upwards [hsrc] with v hv
  obtain ⟨y, hy, hyv⟩ := hv.2
  simp only [G, K, Function.comp_apply, A.apply_symm_apply, ContinuousLinearEquiv.symm_symm]
  rw [← hyv, hφl, c.left_inv hy.1.1]
  show A (B.symm (e (g y))) = (A.symm.trans B).symm (e (Φ (f y)))
  rw [hΦ]
  rfl

namespace IsDoubleAlong

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) 1 M] {D : Type*} [TopologicalSpace D]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) D] [IsManifold (𝓡 n) 1 D]
  {o : ManifoldOrientation (𝓡∂ n) M} {oD : ManifoldOrientation (𝓡 n) D} {i j : M → D}

/-- Without boundary the copies are complementary. -/
theorem isCompl_range (h : IsDoubleAlong o oD i j) (hb : (𝓡∂ n).boundary M = ∅) :
    IsCompl (range i) (range j) :=
  ⟨disjoint_iff_inter_eq_empty.2 (by rw [h.inter_eq, hb, image_empty]),
    codisjoint_iff.2 h.union_eq⟩

/-- Without boundary the first copy is open. -/
theorem isOpen_range_left (h : IsDoubleAlong o oD i j) (hb : (𝓡∂ n).boundary M = ∅) :
    IsOpen (range i) := by
  rw [← compl_compl (range i), (h.isCompl_range hb).compl_eq]
  exact h.isClosedEmbedding_right.isClosed_range.isOpen_compl

/-- Without boundary the second copy is open. -/
theorem isOpen_range_right (h : IsDoubleAlong o oD i j) (hb : (𝓡∂ n).boundary M = ∅) :
    IsOpen (range j) := by
  rw [← compl_compl (range j), (h.isCompl_range hb).symm.compl_eq]
  exact h.isClosedEmbedding_left.isClosed_range.isOpen_compl

/-- **Exchange of the copies.** Without boundary the map exchanging the two copies is a
homeomorphism of the double that reverses its orientation. -/
theorem exists_swap (h : IsDoubleAlong o oD i j) (hb : (𝓡∂ n).boundary M = ∅) :
    ∃ Φ : D ≃ₜ D, (∀ x, Φ (i x) = j x) ∧ (∀ x, Φ (j x) = i x) ∧
      IsTopologicallyOrientationPreserving (-oD) oD Φ := by
  have hi : IsOpenEmbedding i :=
    ⟨h.isClosedEmbedding_left.isEmbedding, h.isOpen_range_left hb⟩
  have hj : IsOpenEmbedding j :=
    ⟨h.isClosedEmbedding_right.isEmbedding, h.isOpen_range_right hb⟩
  have hinj : Injective (Sum.elim i j) := hi.injective.sumElim hj.injective fun x y e =>
    Set.disjoint_left.1 (h.isCompl_range hb).disjoint ⟨x, rfl⟩ ⟨y, e.symm⟩
  have hsur : Surjective (Sum.elim i j) := by
    rw [← range_eq_univ, Sum.elim_range, h.union_eq]
  let φ : M ⊕ M ≃ₜ D := (Equiv.ofBijective _ ⟨hinj, hsur⟩).toHomeomorphOfIsInducing
    (IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_sumElim.2 ⟨hi.continuous,
      hj.continuous⟩) hinj (isOpenMap_sumElim.2 ⟨hi.isOpenMap, hj.isOpenMap⟩)).isInducing
  let Φ : D ≃ₜ D := φ.symm.trans ((Homeomorph.sumComm M M).trans φ)
  have h₁ : ∀ x, Φ (i x) = j x := fun x => by
    show φ (Sum.swap (φ.symm (φ (.inl x)))) = _
    rw [φ.symm_apply_apply]
    rfl
  have h₂ : ∀ x, Φ (j x) = i x := fun x => by
    show φ (Sum.swap (φ.symm (φ (.inr x)))) = _
    rw [φ.symm_apply_apply]
    rfl
  have hint : ∀ x : M, (𝓡∂ n).IsInteriorPoint x := fun x => by
    by_contra hx
    exact (eq_empty_iff_forall_notMem.1 hb x)
      ((ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).2 hx)
  refine ⟨Φ, h₁, h₂, isTopologicallyOrientationPreserving_iff_forall_at.2
    ⟨Φ.continuous, fun z => ?_⟩⟩
  rcases (h.union_eq.symm ▸ mem_univ z : z ∈ range i ∪ range j) with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · exact h.preserving.neg_neg_orientations.at_of_comp hi h.reversing hj.injective h₁ (hint x)
  · have hr := h.reversing.neg_neg_orientations
    rw [neg_neg] at hr
    exact hr.at_of_comp hj h.preserving hi.injective h₂ (hint x)

end IsDoubleAlong

end Canon

end
