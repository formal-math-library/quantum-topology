/-
A compact surface minus finitely many points has finitely many components and finitely many
boundary components.
-/
import Canon.Lemmas.Surface.PuncturedBoundary

/-!
# Finiteness for a punctured compact surface

Let `K` be a compact Hausdorff surface with boundary and `P` a finite subset of `K`, and let the
surface `S` be the complement of `P`, given by an open embedding of `S` into `K` with range the
complement of `P`.  This file shows that `S` has only finitely many connected components and
that the boundary of `S` has only finitely many connected components.  Both follow from one
fact about a coordinate half-disc `N` around a point `c` of `K`: the points of `N` that the
chart sends into a given convex subset of the plane form a connected set.  So `N` minus `c` is
covered by four such sets, its boundary points other than `c` by two, and finitely many
half-discs cover the compact surface `K`.

## Main results

* `Surface.finite_image_connectedComponentIn`: a set covered by finitely many preconnected
  subsets has finitely many connected components.
* `Surface.exists_isOpen_forall_convex_isPreconnected`: coordinate half-discs.
* `Surface.finite_range_connectedComponent`: a compact surface minus finitely many points has
  finitely many connected components.
* `Surface.finite_image_connectedComponentIn_boundary`: the boundary of a compact surface minus
  finitely many points has finitely many connected components.
-/

open Set Topology Metric

open scoped Manifold

namespace Surface

/-- A set that is covered by finitely many preconnected subsets has only finitely many connected
components. -/
theorem finite_image_connectedComponentIn {X : Type*} [TopologicalSpace X] {E : Set X}
    {T : Set (Set X)} (hT : T.Finite) (hM : ∀ M ∈ T, IsPreconnected M ∧ M ⊆ E)
    (hE : E ⊆ ⋃₀ T) : (connectedComponentIn E '' E).Finite := by
  classical
  let g : Set X → Set X := fun M =>
    if h : M.Nonempty then connectedComponentIn E h.some else ∅
  refine (hT.image g).subset ?_
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨M, hMT, hyM⟩ := hE hy
  have hne : M.Nonempty := ⟨y, hyM⟩
  refine ⟨M, hMT, ?_⟩
  simp only [g, dif_pos hne]
  have h1 : M ⊆ connectedComponentIn E hne.some :=
    (hM M hMT).1.subset_connectedComponentIn hne.some_mem (hM M hMT).2
  exact connectedComponentIn_eq (h1 hyM)

/-- Let `D` be a subset of a compact set `C`.  If every point of `C` has an open neighbourhood
whose part in `D` is covered by finitely many preconnected subsets of `D`, then `D` is covered
by finitely many preconnected subsets of `D`. -/
theorem exists_finite_isPreconnected_cover {X : Type*} [TopologicalSpace X] {C D : Set X}
    (hC : IsCompact C) (hDC : D ⊆ C)
    (h : ∀ c ∈ C, ∃ N : Set X, IsOpen N ∧ c ∈ N ∧ ∃ T : Set (Set X), T.Finite ∧
      (∀ M ∈ T, IsPreconnected M ∧ M ⊆ D) ∧ N ∩ D ⊆ ⋃₀ T) :
    ∃ T : Set (Set X), T.Finite ∧ (∀ M ∈ T, IsPreconnected M ∧ M ⊆ D) ∧ D ⊆ ⋃₀ T := by
  choose! N hNo hcN T hTf hTM hTcov using h
  obtain ⟨t, htC, htcov⟩ :=
    hC.elim_nhds_subcover N fun c hc => (hNo c hc).mem_nhds (hcN c hc)
  refine ⟨⋃ c ∈ (t : Set X), T c, t.finite_toSet.biUnion fun c hc => hTf c (htC c hc), ?_, ?_⟩
  · intro M hM
    obtain ⟨c, hc, hMc⟩ := mem_iUnion₂.1 hM
    exact hTM c (htC c hc) M hMc
  · intro y hy
    obtain ⟨c, hc, hyN⟩ := mem_iUnion₂.1 (htcov (hDC hy))
    obtain ⟨M, hM, hyM⟩ := hTcov c (htC c hc) ⟨hyN, hy⟩
    exact ⟨M, mem_iUnion₂.2 ⟨c, hc, hM⟩, hyM⟩

variable {S K : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [TopologicalSpace K] [ChartedSpace (EuclideanHalfSpace 2) K]

/-- **Coordinate half-discs.**  A point `c` of a surface outside a closed set `P` has an open
neighbourhood `N`, disjoint from `P` and inside the domain of the chart at `c`, such that for
every convex subset `W` of the plane the points of `N` that the chart sends into `W` form a
preconnected set. -/
theorem exists_isOpen_forall_convex_isPreconnected {P : Set K} (hP : IsClosed P) {c : K}
    (hcP : c ∉ P) :
    ∃ N : Set K, IsOpen N ∧ c ∈ N ∧ Disjoint N P ∧
      N ⊆ (chartAt (EuclideanHalfSpace 2) c).source ∧
      ∀ W : Set (EuclideanSpace ℝ (Fin 2)), Convex ℝ W →
        IsPreconnected {y | y ∈ N ∧ (chartAt (EuclideanHalfSpace 2) c y).1 ∈ W} := by
  set Φ := chartAt (EuclideanHalfSpace 2) c with hΦ
  have hcs : c ∈ Φ.source := mem_chart_source _ c
  have hW : IsOpen (Φ.source ∩ Pᶜ) := Φ.open_source.inter hP.isOpen_compl
  have hΦW : IsOpen (Φ '' (Φ.source ∩ Pᶜ)) :=
    Φ.isOpen_image_of_subset_source hW inter_subset_left
  obtain ⟨V, hV, hVeq⟩ := isOpen_induced_iff.1 hΦW
  have hcV : (Φ c).1 ∈ V := by
    have : Φ c ∈ Subtype.val ⁻¹' V := hVeq ▸ ⟨c, ⟨hcs, hcP⟩, rfl⟩
    exact this
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.1 hV _ hcV
  set U : Set (EuclideanHalfSpace 2) := Subtype.val ⁻¹' ball (Φ c).1 ε with hU
  have hUo : IsOpen U := isOpen_ball.preimage continuous_subtype_val
  have hball : U ⊆ Φ '' (Φ.source ∩ Pᶜ) := fun z hz => hVeq ▸ (hεV hz : z.1 ∈ V)
  have hUt : U ⊆ Φ.target := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := hball hz
    exact Φ.map_source hw.1
  have hNW : Φ.source ∩ Φ ⁻¹' U ⊆ Φ.source ∩ Pᶜ := by
    rintro y ⟨hys, hy⟩
    obtain ⟨w, hw, hwy⟩ := hball hy
    rwa [← Φ.injOn hw.1 hys hwy]
  refine ⟨Φ.source ∩ Φ ⁻¹' U, Φ.isOpen_inter_preimage hUo, ⟨hcs, mem_ball_self hε⟩, ?_,
    inter_subset_left, ?_⟩
  · exact Set.disjoint_left.2 fun y hy hyP => (hNW hy).2 hyP
  · intro W hWc
    have heq : {y | y ∈ Φ.source ∩ Φ ⁻¹' U ∧ (Φ y).1 ∈ W} =
        Φ.symm '' {z : EuclideanHalfSpace 2 | z ∈ U ∧ z.1 ∈ W} := by
      ext y
      constructor
      · rintro ⟨⟨hys, hy⟩, hyW⟩
        exact ⟨Φ y, ⟨hy, hyW⟩, Φ.left_inv hys⟩
      · rintro ⟨z, ⟨hz, hzW⟩, rfl⟩
        have hzt := hUt hz
        refine ⟨⟨Φ.map_target hzt, ?_⟩, ?_⟩
        · show Φ (Φ.symm z) ∈ U
          rw [Φ.right_inv hzt]
          exact hz
        · show (Φ (Φ.symm z)).1 ∈ W
          rw [Φ.right_inv hzt]
          exact hzW
    rw [heq]
    refine IsPreconnected.image ?_ _ (Φ.continuousOn_symm.mono fun z hz => hUt hz.1)
    have hind : IsInducing (Subtype.val : EuclideanHalfSpace 2 → EuclideanSpace ℝ (Fin 2)) :=
      IsInducing.subtypeVal
    rw [← hind.isPreconnected_image]
    have himg : Subtype.val '' {z : EuclideanHalfSpace 2 | z ∈ U ∧ z.1 ∈ W} =
        ball (Φ c).1 ε ∩ {v : EuclideanSpace ℝ (Fin 2) | 0 ≤ v 0} ∩ W := by
      ext v
      constructor
      · rintro ⟨z, ⟨hz, hzW⟩, rfl⟩
        exact ⟨⟨hz, z.2⟩, hzW⟩
      · rintro ⟨⟨hv, hv0⟩, hvW⟩
        exact ⟨⟨v, hv0⟩, ⟨hv, hvW⟩, rfl⟩
    rw [himg]
    have hlin : IsLinearMap ℝ fun v : EuclideanSpace ℝ (Fin 2) => v 0 :=
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    exact (((convex_ball _ _).inter (convex_halfSpace_ge hlin 0)).inter hWc).isPreconnected

/-- Near a point `c` of a Hausdorff surface, the complement of a finite set `P` is covered by
finitely many preconnected sets that miss `P`: four pieces of a coordinate half-disc around
`c`, and the point `c` itself when it is not in `P`. -/
theorem exists_isOpen_inter_compl_subset_sUnion [T1Space K] {P : Set K} (hP : P.Finite)
    (c : K) :
    ∃ N : Set K, IsOpen N ∧ c ∈ N ∧ ∃ T : Set (Set K), T.Finite ∧
      (∀ M ∈ T, IsPreconnected M ∧ M ⊆ Pᶜ) ∧ N ∩ Pᶜ ⊆ ⋃₀ T := by
  set Φ := chartAt (EuclideanHalfSpace 2) c with hΦ
  have hcs : c ∈ Φ.source := mem_chart_source _ c
  obtain ⟨N, hNo, hcN, hNP, hNs, hN⟩ := exists_isOpen_forall_convex_isPreconnected
    (P := P \ {c}) (hP.subset sdiff_subset).isClosed (fun h => h.2 rfl)
  have hlin : ∀ i : Fin 2, IsLinearMap ℝ fun v : EuclideanSpace ℝ (Fin 2) => v i :=
    fun i => ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  let A : Fin 2 → Set K := fun i =>
    {y | y ∈ N ∧ (Φ y).1 ∈ {v : EuclideanSpace ℝ (Fin 2) | (Φ c).1 i < v i}}
  let B : Fin 2 → Set K := fun i =>
    {y | y ∈ N ∧ (Φ y).1 ∈ {v : EuclideanSpace ℝ (Fin 2) | v i < (Φ c).1 i}}
  have hsub : ∀ y ∈ N, y ≠ c → y ∈ Pᶜ :=
    fun y hyN hyc hyP => Set.disjoint_left.1 hNP hyN ⟨hyP, hyc⟩
  refine ⟨N, hNo, hcN, range A ∪ range B ∪ {{c} \ P},
    ((finite_range _).union (finite_range _)).union (finite_singleton _), ?_, ?_⟩
  · rintro M ((⟨i, rfl⟩ | ⟨i, rfl⟩) | rfl)
    · refine ⟨hN _ (convex_halfSpace_gt (hlin i) _), ?_⟩
      rintro y ⟨hyN, hy⟩
      refine hsub y hyN fun hyc => ?_
      have h1 : (Φ c).1 i < (Φ y).1 i := hy
      rw [hyc] at h1
      exact lt_irrefl _ h1
    · refine ⟨hN _ (convex_halfSpace_lt (hlin i) _), ?_⟩
      rintro y ⟨hyN, hy⟩
      refine hsub y hyN fun hyc => ?_
      have h1 : (Φ y).1 i < (Φ c).1 i := hy
      rw [hyc] at h1
      exact lt_irrefl _ h1
    · exact ⟨(subsingleton_singleton.anti sdiff_subset).isPreconnected, fun y hy => hy.2⟩
  · rintro y ⟨hyN, hyP⟩
    by_cases hyc : y = c
    · exact ⟨{c} \ P, Or.inr rfl, hyc, hyP⟩
    · have hne : ∃ i : Fin 2, (Φ y).1 i ≠ (Φ c).1 i := by
        by_contra hall
        have hall' : ∀ i : Fin 2, (Φ y).1 i = (Φ c).1 i :=
          fun i => by_contra fun hi => hall ⟨i, hi⟩
        exact hyc (Φ.injOn (hNs hyN) hcs (Subtype.ext (by ext i; exact hall' i)))
      obtain ⟨i, hi⟩ := hne
      rcases lt_or_gt_of_ne hi with hlt | hgt
      · exact ⟨B i, Or.inl (Or.inr ⟨i, rfl⟩), hyN, hlt⟩
      · exact ⟨A i, Or.inl (Or.inl ⟨i, rfl⟩), hyN, hgt⟩

/-- Near a boundary point `c` of a Hausdorff surface, the boundary minus a finite set `P` is
covered by finitely many preconnected sets of boundary points outside `P`: the two arcs of the
boundary on either side of `c` in a coordinate half-disc, and the point `c` itself when it is
not in `P`. -/
theorem exists_isOpen_inter_boundary_diff_subset_sUnion [T1Space K] {P : Set K}
    (hP : P.Finite) {c : K} (hc : c ∈ (𝓡∂ 2).boundary K) :
    ∃ N : Set K, IsOpen N ∧ c ∈ N ∧ ∃ T : Set (Set K), T.Finite ∧
      (∀ M ∈ T, IsPreconnected M ∧ M ⊆ (𝓡∂ 2).boundary K \ P) ∧
      N ∩ ((𝓡∂ 2).boundary K \ P) ⊆ ⋃₀ T := by
  set Φ := chartAt (EuclideanHalfSpace 2) c with hΦ
  have hcs : c ∈ Φ.source := mem_chart_source _ c
  have hc0 : (Φ c).1 0 = 0 := (mem_boundary_iff_chart Φ hcs).1 hc
  obtain ⟨N, hNo, hcN, hNP, hNs, hN⟩ := exists_isOpen_forall_convex_isPreconnected
    (P := P \ {c}) (hP.subset sdiff_subset).isClosed (fun h => h.2 rfl)
  have hlin : ∀ i : Fin 2, IsLinearMap ℝ fun v : EuclideanSpace ℝ (Fin 2) => v i :=
    fun i => ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have hline : Convex ℝ {v : EuclideanSpace ℝ (Fin 2) | v 0 = 0} := convex_hyperplane (hlin 0) 0
  let A : Set K := {y | y ∈ N ∧
    (Φ y).1 ∈ {v : EuclideanSpace ℝ (Fin 2) | v 0 = 0} ∩ {v | (Φ c).1 1 < v 1}}
  let B : Set K := {y | y ∈ N ∧
    (Φ y).1 ∈ {v : EuclideanSpace ℝ (Fin 2) | v 0 = 0} ∩ {v | v 1 < (Φ c).1 1}}
  have hsub : ∀ y ∈ N, (Φ y).1 0 = 0 → y ≠ c → y ∈ (𝓡∂ 2).boundary K \ P :=
    fun y hyN hy0 hyc => ⟨(mem_boundary_iff_chart Φ (hNs hyN)).2 hy0,
      fun hyP => Set.disjoint_left.1 hNP hyN ⟨hyP, hyc⟩⟩
  refine ⟨N, hNo, hcN, {A, B, {c} \ P}, Set.toFinite _, ?_, ?_⟩
  · rintro M (rfl | rfl | rfl)
    · refine ⟨hN _ (hline.inter (convex_halfSpace_gt (hlin 1) _)), ?_⟩
      rintro y ⟨hyN, hy0, hy⟩
      refine hsub y hyN hy0 fun hyc => ?_
      have h1 : (Φ c).1 1 < (Φ y).1 1 := hy
      rw [hyc] at h1
      exact lt_irrefl _ h1
    · refine ⟨hN _ (hline.inter (convex_halfSpace_lt (hlin 1) _)), ?_⟩
      rintro y ⟨hyN, hy0, hy⟩
      refine hsub y hyN hy0 fun hyc => ?_
      have h1 : (Φ y).1 1 < (Φ c).1 1 := hy
      rw [hyc] at h1
      exact lt_irrefl _ h1
    · exact ⟨(subsingleton_singleton.anti sdiff_subset).isPreconnected,
        fun y hy => ⟨mem_singleton_iff.1 hy.1 ▸ hc, hy.2⟩⟩
  · rintro y ⟨hyN, hyb, hyP⟩
    by_cases hyc : y = c
    · exact ⟨{c} \ P, Or.inr (Or.inr rfl), hyc, hyP⟩
    · have hy0 : (Φ y).1 0 = 0 := (mem_boundary_iff_chart Φ (hNs hyN)).1 hyb
      have hne : (Φ y).1 1 ≠ (Φ c).1 1 := by
        intro h1
        refine hyc (Φ.injOn (hNs hyN) hcs (Subtype.ext ?_))
        ext i
        fin_cases i
        · simpa [hc0] using hy0
        · simpa using h1
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨B, Or.inr (Or.inl rfl), hyN, hy0, hlt⟩
      · exact ⟨A, Or.inl rfl, hyN, hy0, hgt⟩

omit [ChartedSpace (EuclideanHalfSpace 2) S] in
/-- **Finitely many components.**  Let `K` be a compact Hausdorff surface with boundary and `P`
a finite subset of `K`, and let `S` be the complement of `P` in `K`, through an open embedding
`f : S → K` with range `Pᶜ`.  Then `S` has only finitely many connected components. -/
theorem finite_range_connectedComponent [CompactSpace K] [T2Space K] {P : Set K}
    (hP : P.Finite) {f : S → K} (hf : IsOpenEmbedding f) (hr : range f = Pᶜ) :
    (range (connectedComponent : S → Set S)).Finite := by
  obtain ⟨T, hT, hTM, hTcov⟩ := exists_finite_isPreconnected_cover (C := (univ : Set K))
    (D := Pᶜ) isCompact_univ (subset_univ _)
    (fun c _ => exists_isOpen_inter_compl_subset_sUnion hP c)
  have key : (connectedComponentIn (univ : Set S) '' univ).Finite := by
    refine finite_image_connectedComponentIn (T := (fun M => f ⁻¹' M) '' T) (hT.image _) ?_ ?_
    · rintro _ ⟨M, hM, rfl⟩
      obtain ⟨hpre, hsub⟩ := hTM M hM
      refine ⟨?_, subset_univ _⟩
      rw [← hf.isInducing.isPreconnected_image, image_preimage_eq_of_subset (hr ▸ hsub)]
      exact hpre
    · intro x _
      obtain ⟨M, hM, hxM⟩ := hTcov (hr ▸ mem_range_self x : f x ∈ Pᶜ)
      exact ⟨f ⁻¹' M, ⟨M, hM, rfl⟩, hxM⟩
  rw [image_univ] at key
  have heq : (connectedComponent : S → Set S) = connectedComponentIn univ :=
    funext fun x => (connectedComponentIn_univ x).symm
  rw [heq]
  exact key

/-- **Finitely many boundary components.**  Let `K` be a compact Hausdorff surface with boundary
and `P` a finite subset of `K`, and let `S` be the complement of `P` in `K`, through an open
embedding `f : S → K` with range `Pᶜ`.  Then the boundary of `S` has only finitely many
connected components. -/
theorem finite_image_connectedComponentIn_boundary [CompactSpace K] [T2Space K] {P : Set K}
    (hP : P.Finite) {f : S → K} (hf : IsOpenEmbedding f) (hr : range f = Pᶜ) :
    (connectedComponentIn ((𝓡∂ 2).boundary S) '' (𝓡∂ 2).boundary S).Finite := by
  have hb : ∀ x : S, f x ∈ (𝓡∂ 2).boundary K ↔ x ∈ (𝓡∂ 2).boundary S := by
    intro x
    rw [← TopManifold.boundary_eq_modelBoundary, ← TopManifold.boundary_eq_modelBoundary]
    exact TopManifold.mem_boundary_iff_of_isOpenEmbedding hf x
  obtain ⟨T, hT, hTM, hTcov⟩ := exists_finite_isPreconnected_cover
    (C := (𝓡∂ 2).boundary K) (D := (𝓡∂ 2).boundary K \ P) isClosed_boundary.isCompact
    sdiff_subset (fun c hc => exists_isOpen_inter_boundary_diff_subset_sUnion hP hc)
  refine finite_image_connectedComponentIn (T := (fun M => f ⁻¹' M) '' T) (hT.image _) ?_ ?_
  · rintro _ ⟨M, hM, rfl⟩
    obtain ⟨hpre, hsub⟩ := hTM M hM
    have hMr : M ⊆ range f := fun z hz => hr ▸ (hsub hz).2
    refine ⟨?_, fun z hz => (hb z).1 (hsub hz).1⟩
    rw [← hf.isInducing.isPreconnected_image, image_preimage_eq_of_subset hMr]
    exact hpre
  · intro x hx
    have hfx : f x ∈ (𝓡∂ 2).boundary K \ P :=
      ⟨(hb x).2 hx, (hr ▸ mem_range_self x : f x ∈ Pᶜ)⟩
    obtain ⟨M, hM, hxM⟩ := hTcov hfx
    exact ⟨f ⁻¹' M, ⟨M, hM, rfl⟩, hxM⟩

end Surface
