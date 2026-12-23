/-
The union of two disjoint essential surfaces.
-/
import Canon.Lemmas.Manifold3.TwoSidedBasic
import Canon.Lemmas.SingularHomology.ParallelSlices
import Canon.Lemmas.Surface.BoundaryModels
import Canon.Lemmas.Topology.SumPartsHomeomorph
import Canon.Lemmas.TopManifold.OpenEmbedding
import Canon.Manifold3.EssentialSurface

/-!
# Unions of essential surfaces

Two disjoint compact two-sided essential surfaces of a 3-manifold form an essential surface: the
bicollars can be taken disjoint, and the boundary circle of a disc and an arc are connected, so the
two conditions of incompressibility concern one of the two surfaces at a time.

## Main results

* `Manifold3.IsTwoSided.union`, `Manifold3.IsLoopIncompressible.union`,
  `Manifold3.IsBoundaryIncompressible.union`: the parts of the definition.
* `Manifold3.IsEssentialSurface.union`: essential surfaces.
-/

open Set Topology

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] {S T : Set M}

/-- The union of two disjoint compact subsets is their disjoint union. -/
theorem exists_homeomorph_union [T2Space M] (hS : IsCompact S) (hT : IsCompact T)
    (hd : Disjoint S T) : ∃ e : ↥S ⊕ ↥T ≃ₜ ↥(S ∪ T),
      (∀ x, (e (Sum.inl x) : M) = x) ∧ ∀ x, (e (Sum.inr x) : M) = x := by
  have := isCompact_iff_compactSpace.1 hS
  have := isCompact_iff_compactSpace.1 hT
  refine ⟨Homeomorph.ofIsComplRange (continuous_inclusion subset_union_left)
    (continuous_inclusion subset_union_right) (inclusion_injective _) (inclusion_injective _) ?_,
    fun _ => rfl, fun _ => rfl⟩
  refine ⟨disjoint_left.2 ?_, codisjoint_iff_le_sup.2 ?_⟩
  · rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    have h : (y : M) = x := congrArg Subtype.val hy
    exact disjoint_left.1 hd x.2 (h ▸ y.2)
  · rintro ⟨x, hx | hx⟩ -
    · exact Or.inl ⟨⟨x, hx⟩, rfl⟩
    · exact Or.inr ⟨⟨x, hx⟩, rfl⟩

/-- The union of two disjoint compact two-sided subsets is two-sided. -/
theorem IsTwoSided.union [T2Space M] (h : IsTwoSided S) (h' : IsTwoSided T) (hS : IsCompact S)
    (hT : IsCompact T) (hd : Disjoint S T) : IsTwoSided (S ∪ T) := by
  obtain ⟨U, V, hU, hV, hSU, hTV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact hS hT hd
  obtain ⟨f, hf, hf0, hfn, -, hfU⟩ := IsTwoSidedRel.exists_subset_of_isOpen hS h hU hSU
  obtain ⟨g, hg, hg0, hgn, -, hgV⟩ := IsTwoSidedRel.exists_subset_of_isOpen hT h' hV hTV
  obtain ⟨e, he, he'⟩ := exists_homeomorph_union hS hT hd
  have := isCompact_iff_compactSpace.1 hS
  have := isCompact_iff_compactSpace.1 hT
  let E : ↥(S ∪ T) × Icc (-1 : ℝ) 1 ≃ₜ (↥S × Icc (-1 : ℝ) 1) ⊕ (↥T × Icc (-1 : ℝ) 1) :=
    (e.symm.prodCongr (Homeomorph.refl _)).trans Homeomorph.sumProdDistrib
  have hfg : IsClosedEmbedding (Sum.elim f g) :=
    (hf.continuous.sumElim hg.continuous).isClosedEmbedding
      (hf.injective.sumElim hg.injective fun a b hab => disjoint_left.1 hUV
        (hfU (mem_range_self a)) (hab ▸ hgV (mem_range_self b)))
  refine (isTwoSided_iff_of_isCompact (hS.union hT)).2
    ⟨Sum.elim f g ∘ E, hfg.isEmbedding.comp E.isEmbedding, fun x t ht => ?_, ?_⟩
  · obtain ⟨x | x, rfl⟩ := e.surjective x
    · simpa [E, he] using hf0 x t ht
    · simpa [E, he'] using hg0 x t ht
  · rw [nhdsSet_union, Filter.mem_sup, EquivLike.range_comp, Sum.elim_range]
    exact ⟨Filter.mem_of_superset hfn subset_union_left,
      Filter.mem_of_superset hgn subset_union_right⟩

/-- A connected subset of the union of two disjoint closed subsets lies in one of them. -/
theorem subset_or_subset_of_isClosed {A : Set M} (hA : IsPreconnected A) (hS : IsClosed S)
    (hT : IsClosed T) (hd : Disjoint S T) (h : A ⊆ S ∪ T) : A ⊆ S ∨ A ⊆ T :=
  isPreconnected_iff_subset_of_disjoint_closed.1 hA S T hS hT h (by
    rw [hd.inter_eq, inter_empty])

/-- The union of two disjoint closed subsets with the loop condition has the loop condition: the
boundary circle of a disc is connected, so it lies in one of them. -/
theorem IsLoopIncompressible.union (h : IsLoopIncompressible S) (h' : IsLoopIncompressible T)
    (hS : IsClosed S) (hT : IsClosed T) (hd : Disjoint S T) : IsLoopIncompressible (S ∪ T) := by
  have key {A B : Set M} (hA : IsLoopIncompressible A) (hAB : A ⊆ B)
      (d : Metric.closedBall (0 : ℂ) 1 → M) (hde : IsEmbedding d)
      (hdB : d ⁻¹' B = {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1})
      (hdA : d '' {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} ⊆ A) :
      Surface.BoundsDisk (X := ↥B)
        (Subtype.val ⁻¹' (d '' {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1})) := by
    obtain ⟨f, hf, hfd⟩ := hA d hde
      (subset_antisymm (fun z hz => hdB ▸ hAB hz) fun z hz => hdA ⟨z, hz, rfl⟩)
    refine ⟨inclusion hAB ∘ f, (IsEmbedding.inclusion _).comp hf, ?_⟩
    rw [image_comp, hfd]
    ext x
    refine ⟨?_, fun hx => ⟨⟨x, hdA hx⟩, hx, rfl⟩⟩
    rintro ⟨y, hy, rfl⟩
    exact hy
  intro d hde hdS
  have hcon : IsPreconnected {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} := by
    rw [← TopManifold.boundary_complexClosedBall]
    exact TopManifold.isConnected_boundary_complexClosedBall.isPreconnected
  rcases subset_or_subset_of_isClosed (hcon.image d hde.continuous.continuousOn) hS hT hd
    (hdS ▸ image_preimage_subset _ _) with hs | hs
  · exact key h subset_union_left d hde hdS hs
  · exact key h' subset_union_right d hde hdS hs

/-- The union of two disjoint closed subsets with the condition on arcs has that condition: an arc
is connected, so it lies in one of them. -/
theorem IsBoundaryIncompressible.union (h : IsBoundaryIncompressible S)
    (h' : IsBoundaryIncompressible T) (hS : IsClosed S) (hT : IsClosed T) (hd : Disjoint S T) :
    IsBoundaryIncompressible (S ∪ T) := by
  have key {A B : Set M} (hA : IsBoundaryIncompressible A) (hAB : A ⊆ B)
      (hi : IsOpenEmbedding (inclusion hAB)) (α : C(unitInterval, B)) (hα : IsEmbedding α)
      (h0 : α 0 ∈ TopManifold.boundary 2 B) (h1 : α 1 ∈ TopManifold.boundary 2 B)
      (hH : ∃ H : C(unitInterval × unitInterval, M), (∀ t, H (t, 0) = α t) ∧
        (∀ t, H (t, 1) ∈ TopManifold.boundary 3 M) ∧
        ∀ s, H (0, s) ∈ TopManifold.boundary 3 M ∧ H (1, s) ∈ TopManifold.boundary 3 M)
      (hαA : ∀ t, (α t : M) ∈ A) :
      ∃ H' : C(unitInterval × unitInterval, B), (∀ t, H' (t, 0) = α t) ∧
        (∀ t, H' (t, 1) ∈ TopManifold.boundary 2 B) ∧
        ∀ s, H' (0, s) ∈ TopManifold.boundary 2 B ∧ H' (1, s) ∈ TopManifold.boundary 2 B := by
    have hb (x : A) : inclusion hAB x ∈ TopManifold.boundary 2 B ↔ x ∈ TopManifold.boundary 2 A :=
      TopManifold.mem_boundary_iff_of_isOpenEmbedding hi x
    let β : C(unitInterval, A) := ⟨fun t => ⟨α t, hαA t⟩, by fun_prop⟩
    have hβ : IsEmbedding β := .of_comp β.continuous (continuous_inclusion hAB) hα
    obtain ⟨H, hH0, hH1, hHs⟩ := hA β hβ ((hb _).1 h0) ((hb _).1 h1) hH
    refine ⟨⟨fun p => inclusion hAB (H p), (continuous_inclusion hAB).comp H.continuous⟩,
      fun t => ?_, fun t => (hb _).2 (hH1 t), fun s => ⟨(hb _).2 (hHs s).1, (hb _).2 (hHs s).2⟩⟩
    exact congrArg (inclusion hAB) (hH0 t)
  have hi {A B C : Set M} (hAC : A ⊆ C) (hB : IsClosed B) (hAB : Disjoint A B) (hC : C ⊆ A ∪ B) :
      IsOpenEmbedding (inclusion hAC) := by
    refine ⟨IsEmbedding.inclusion _, ?_⟩
    convert hB.isOpen_compl.preimage (continuous_subtype_val (p := (· ∈ C)))
    ext x
    rw [range_inclusion]
    exact ⟨fun hx => disjoint_left.1 hAB hx, fun hx => (hC x.2).resolve_right hx⟩
  intro α hα h0 h1 hH
  have hr : range (fun t => (α t : M)) ⊆ S ∪ T := by
    rintro _ ⟨t, rfl⟩
    exact (α t).2
  rcases subset_or_subset_of_isClosed (isPreconnected_range (by fun_prop)) hS hT hd hr with hs | hs
  · exact key h subset_union_left (hi _ hT hd subset_rfl) α hα h0 h1 hH fun t => hs ⟨t, rfl⟩
  · exact key h' subset_union_right (hi _ hS hd.symm (union_comm S T).subset) α hα h0 h1 hH
      fun t => hs ⟨t, rfl⟩

/-- **The union of two disjoint compact two-sided essential surfaces is an essential surface.** -/
theorem IsEssentialSurface.union [T2Space M] (h : IsEssentialSurface S)
    (h' : IsEssentialSurface T) (h2 : IsTwoSided S) (h2' : IsTwoSided T) (hS : IsCompact S)
    (hT : IsCompact T) (hd : Disjoint S T) : IsEssentialSurface (S ∪ T) := by
  obtain ⟨hl, hb⟩ := h.2.2.1 h2
  obtain ⟨hl', hb'⟩ := h'.2.2.1 h2'
  exact ⟨TopManifold.IsProperSubmanifold.union h.1 h'.1 hd, h.2.1.mono subset_union_left,
    fun _ => ⟨hl.union hl' hS.isClosed hT.isClosed hd, hb.union hb' hS.isClosed hT.isClosed hd⟩,
    fun hn => absurd (h2.union h2' hS hT hd) hn, h.2.2.2.2⟩

end Manifold3
