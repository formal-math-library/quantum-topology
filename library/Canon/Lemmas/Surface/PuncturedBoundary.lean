/-
The boundary components of a compact surface minus finitely many points.
-/
import Canon.Lemmas.TopManifold.Boundary
import Mathlib.Topology.Connected.Clopen

/-!
# Boundary components of a punctured compact surface

Let `K` be a compact Hausdorff surface with boundary and `P` a finite subset of `K`, and let the
surface `S` be the complement of `P`, given by an open embedding of `S` into `K` with range the
complement of `P`.  This file shows that no boundary component of `S` is compact exactly when
every boundary component of `K` contains a point of `P`.

## Main results

* `Surface.isClosed_boundary`: the boundary of a surface charted over the closed half-plane is
  closed.
* `Surface.mem_boundary_iff_chart`: in a chart, the boundary points are those sent to the
  bounding line of the half-plane.
* `Surface.exists_isOpen_inter_boundary_isPreconnected`: near a boundary point that is not in
  the closed set `P`, the boundary is connected and misses `P`.
* `Surface.forall_not_isCompact_connectedComponentIn_boundary_iff`: the criterion.
-/

open Set Topology Metric

open scoped Manifold

namespace Surface

variable {S K : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [TopologicalSpace K] [ChartedSpace (EuclideanHalfSpace 2) K]

/-- In the domain of a chart of the atlas, the boundary points are the points that the chart
sends to the bounding line of the half-plane. -/
theorem mem_boundary_iff_chart (Φ : OpenPartialHomeomorph K (EuclideanHalfSpace 2)) {x : K}
    (hx : x ∈ Φ.source) : x ∈ (𝓡∂ 2).boundary K ↔ (Φ x).1 0 = 0 := by
  rw [← TopManifold.boundary_eq_modelBoundary]
  exact TopManifold.mem_boundary_iff_of_mem_source Φ hx

/-- The boundary of a surface charted over the closed half-plane is a closed subset. -/
theorem isClosed_boundary : IsClosed ((𝓡∂ 2).boundary K) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  set Φ := chartAt (EuclideanHalfSpace 2) x with hΦ
  have hxs : x ∈ Φ.source := mem_chart_source _ x
  have hc : ContinuousOn (fun y => (Φ y).1 0) Φ.source :=
    ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val).comp_continuousOn
      Φ.continuousOn
  have hopen : IsOpen (Φ.source ∩ (fun y => (Φ y).1 0) ⁻¹' {0}ᶜ) :=
    hc.isOpen_inter_preimage Φ.open_source isOpen_compl_singleton
  refine Filter.mem_of_superset (hopen.mem_nhds ⟨hxs, ?_⟩) ?_
  · exact fun h => hx ((mem_boundary_iff_chart Φ hxs).2 h)
  · rintro y ⟨hys, hy⟩ hyb
    exact hy ((mem_boundary_iff_chart Φ hys).1 hyb)

/-- Near a boundary point `c` outside a closed set `P` the boundary is an arc that misses `P`:
there is an open neighbourhood `N` of `c`, disjoint from `P`, whose boundary points form a
preconnected set. -/
theorem exists_isOpen_inter_boundary_isPreconnected {P : Set K} (hP : IsClosed P) {c : K}
    (hc : c ∈ (𝓡∂ 2).boundary K) (hcP : c ∉ P) :
    ∃ N : Set K, IsOpen N ∧ c ∈ N ∧ Disjoint N P ∧
      IsPreconnected (N ∩ (𝓡∂ 2).boundary K) := by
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
  have hNW : Φ.source ∩ Φ ⁻¹' U ⊆ Φ.source ∩ Pᶜ := by
    rintro y ⟨hys, hy⟩
    obtain ⟨w, hw, hwy⟩ := hball hy
    rwa [← Φ.injOn hw.1 hys hwy]
  have hc0 : (Φ c).1 0 = 0 := (mem_boundary_iff_chart Φ hcs).1 hc
  -- the part of the bounding line inside the ball
  set A : Set (EuclideanHalfSpace 2) := {z | z ∈ U ∧ z.1 0 = 0} with hA
  have hAtarget : A ⊆ Φ.target := by
    rintro z ⟨hz, -⟩
    obtain ⟨w, hw, rfl⟩ := hball hz
    exact Φ.map_source hw.1
  have hApre : IsPreconnected A := by
    have hind : IsInducing (Subtype.val : EuclideanHalfSpace 2 → EuclideanSpace ℝ (Fin 2)) :=
      IsInducing.subtypeVal
    rw [← hind.isPreconnected_image]
    have himg : Subtype.val '' A =
        ball (Φ c).1 ε ∩ {v : EuclideanSpace ℝ (Fin 2) | v 0 = 0} := by
      ext v
      constructor
      · rintro ⟨z, ⟨hz, hz0⟩, rfl⟩
        exact ⟨hz, hz0⟩
      · rintro ⟨hv, hv0⟩
        exact ⟨⟨v, (show v 0 = 0 from hv0).ge⟩, ⟨hv, hv0⟩, rfl⟩
    rw [himg]
    refine ((convex_ball _ _).inter ?_).isPreconnected
    intro v hv w hw a b _ _ _
    simp only [mem_ofPred_eq] at hv hw ⊢
    simp [hv, hw]
  refine ⟨Φ.source ∩ Φ ⁻¹' U, Φ.isOpen_inter_preimage hUo,
    ⟨hcs, mem_ball_self hε⟩, ?_, ?_⟩
  · exact Set.disjoint_left.2 fun y hy hyP => (hNW hy).2 hyP
  · have heq : Φ.source ∩ Φ ⁻¹' U ∩ (𝓡∂ 2).boundary K = Φ.symm '' A := by
      ext y
      constructor
      · rintro ⟨⟨hys, hy⟩, hyb⟩
        exact ⟨Φ y, ⟨hy, (mem_boundary_iff_chart Φ hys).1 hyb⟩, Φ.left_inv hys⟩
      · rintro ⟨z, hz, rfl⟩
        have hzt := hAtarget hz
        refine ⟨⟨Φ.map_target hzt, ?_⟩, ?_⟩
        · show Φ (Φ.symm z) ∈ U
          rw [Φ.right_inv hzt]
          exact hz.1
        · rw [mem_boundary_iff_chart Φ (Φ.map_target hzt), Φ.right_inv hzt]
          exact hz.2
    rw [heq]
    exact hApre.image _ (Φ.continuousOn_symm.mono hAtarget)

/-- **Punctures on the boundary circles.**  Let `K` be a compact Hausdorff surface with boundary
and `P` a finite subset of `K`, and let `S` be the complement of `P` in `K`, through an open
embedding `f : S → K` with range `Pᶜ`.  Then no boundary component of `S` is compact if and only
if every boundary component of `K` contains a point of `P`. -/
theorem forall_not_isCompact_connectedComponentIn_boundary_iff [CompactSpace K] [T2Space K]
    {P : Set K} (hP : P.Finite) {f : S → K} (hf : IsOpenEmbedding f) (hr : range f = Pᶜ) :
    (∀ x ∈ (𝓡∂ 2).boundary S, ¬ IsCompact (connectedComponentIn ((𝓡∂ 2).boundary S) x)) ↔
      ∀ y ∈ (𝓡∂ 2).boundary K,
        (connectedComponentIn ((𝓡∂ 2).boundary K) y ∩ P).Nonempty := by
  have hb : ∀ x : S, f x ∈ (𝓡∂ 2).boundary K ↔ x ∈ (𝓡∂ 2).boundary S := by
    intro x
    rw [← TopManifold.boundary_eq_modelBoundary, ← TopManifold.boundary_eq_modelBoundary]
    exact TopManifold.mem_boundary_iff_of_isOpenEmbedding hf x
  have hPc : IsClosed P := hP.isClosed
  have hKc : IsClosed ((𝓡∂ 2).boundary K) := isClosed_boundary
  constructor
  · intro h y hy
    by_contra hne
    set B := connectedComponentIn ((𝓡∂ 2).boundary K) y with hB
    have hBP : B ⊆ Pᶜ := fun z hz hzP => hne ⟨z, hz, hzP⟩
    have hyB : y ∈ B := mem_connectedComponentIn hy
    obtain ⟨x, rfl⟩ : y ∈ range f := hr ▸ hBP hyB
    have hx : x ∈ (𝓡∂ 2).boundary S := (hb x).1 hy
    have hBsub : B ⊆ (𝓡∂ 2).boundary K := connectedComponentIn_subset _ _
    have himg : f '' (f ⁻¹' B) = B :=
      image_preimage_eq_of_subset (hr ▸ hBP)
    have hBcl : IsClosed B := by
      have : CompactSpace ↥((𝓡∂ 2).boundary K) := isCompact_iff_compactSpace.1 hKc.isCompact
      rw [hB, connectedComponentIn_eq_image hy]
      exact hKc.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
    have hC₀pre : IsPreconnected (f ⁻¹' B) := by
      rw [← hf.isInducing.isPreconnected_image, himg]
      exact isPreconnected_connectedComponentIn
    have hC₀sub : f ⁻¹' B ⊆ (𝓡∂ 2).boundary S := fun z hz => (hb z).1 (hBsub hz)
    have hsub : connectedComponentIn ((𝓡∂ 2).boundary S) x ⊆ f ⁻¹' B := by
      intro z hz
      have h1 : IsPreconnected (f '' connectedComponentIn ((𝓡∂ 2).boundary S) x) :=
        isPreconnected_connectedComponentIn.image _ hf.continuous.continuousOn
      have h2 : f '' connectedComponentIn ((𝓡∂ 2).boundary S) x ⊆ (𝓡∂ 2).boundary K := by
        rintro _ ⟨w, hw, rfl⟩
        exact (hb w).2 (connectedComponentIn_subset _ _ hw)
      exact h1.subset_connectedComponentIn (mem_image_of_mem f (mem_connectedComponentIn hx)) h2
        (mem_image_of_mem f hz)
    have heq : connectedComponentIn ((𝓡∂ 2).boundary S) x = f ⁻¹' B :=
      hsub.antisymm (hC₀pre.subset_connectedComponentIn hyB hC₀sub)
    refine h x hx ?_
    rw [heq, hf.isInducing.isCompact_iff, himg]
    exact hBcl.isCompact
  · intro h x hx hcomp
    set C := connectedComponentIn ((𝓡∂ 2).boundary S) x with hC
    have hxC : x ∈ C := mem_connectedComponentIn hx
    have hCsub : C ⊆ (𝓡∂ 2).boundary S := connectedComponentIn_subset _ _
    have hy : f x ∈ (𝓡∂ 2).boundary K := (hb x).2 hx
    set B := connectedComponentIn ((𝓡∂ 2).boundary K) (f x) with hB
    have hBsub : B ⊆ (𝓡∂ 2).boundary K := connectedComponentIn_subset _ _
    have hC'cl : IsClosed (f '' C) := (hcomp.image hf.continuous).isClosed
    have hC'P : Disjoint (f '' C) P := by
      rw [Set.disjoint_left]
      rintro _ ⟨w, -, rfl⟩ hwP
      exact (hr ▸ mem_range_self w : f w ∈ Pᶜ) hwP
    -- every point of `f '' C` has a neighbourhood whose boundary points lie in `f '' C`
    have hloc : ∀ c ∈ f '' C, ∃ N : Set K, IsOpen N ∧ c ∈ N ∧
        N ∩ (𝓡∂ 2).boundary K ⊆ f '' C := by
      rintro _ ⟨c₀, hc₀, rfl⟩
      have hcb : f c₀ ∈ (𝓡∂ 2).boundary K := (hb c₀).2 (hCsub hc₀)
      obtain ⟨N, hNo, hcN, hNP, hNpre⟩ := exists_isOpen_inter_boundary_isPreconnected hPc hcb
        (Set.disjoint_left.1 hC'P (mem_image_of_mem f hc₀))
      refine ⟨N, hNo, hcN, ?_⟩
      set M := N ∩ (𝓡∂ 2).boundary K with hM
      have hMr : M ⊆ range f := by
        intro z hz
        rw [hr]
        exact fun hzP => Set.disjoint_left.1 hNP hz.1 hzP
      have himg : f '' (f ⁻¹' M) = M := image_preimage_eq_of_subset hMr
      have hpre : IsPreconnected (f ⁻¹' M) := by
        rw [← hf.isInducing.isPreconnected_image, himg]
        exact hNpre
      have hsub : f ⁻¹' M ⊆ (𝓡∂ 2).boundary S := fun z hz => (hb z).1 hz.2
      have : f ⁻¹' M ⊆ C := by
        rw [hC, connectedComponentIn_eq hc₀]
        exact hpre.subset_connectedComponentIn ⟨hcN, hcb⟩ hsub
      rw [← himg]
      exact image_mono this
    choose! N hNo hcN hNsub using hloc
    have hBC : B ⊆ f '' C := by
      by_contra hnot
      obtain ⟨z, hzB, hzC⟩ := not_subset.1 hnot
      have hpre : IsPreconnected B := isPreconnected_connectedComponentIn
      have hcover : B ⊆ (⋃ c ∈ f '' C, N c) ∪ (f '' C)ᶜ := by
        intro w _
        by_cases hw : w ∈ f '' C
        · exact Or.inl (mem_biUnion hw (hcN w hw))
        · exact Or.inr hw
      obtain ⟨w, hwB, hwU, hwC⟩ := hpre _ _ (isOpen_biUnion fun c hc => hNo c hc)
        hC'cl.isOpen_compl hcover
        ⟨f x, mem_connectedComponentIn hy, mem_biUnion (mem_image_of_mem f hxC)
          (hcN _ (mem_image_of_mem f hxC))⟩ ⟨z, hzB, hzC⟩
      obtain ⟨c, hc, hwN⟩ := mem_iUnion₂.1 hwU
      exact hwC (hNsub c hc ⟨hwN, hBsub hwB⟩)
    obtain ⟨p, hpB, hpP⟩ := h (f x) hy
    exact Set.disjoint_left.1 hC'P (hBC hpB) hpP

end Surface
