import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.FlipRegion

/-!
# Boundary edges

All triangulations of a marked surface have the same open boundary edges: those are the components
of the boundary less the marked points.

## Main results

* `Canon.IdealTriangulation.exists_edge_inner_eq`
-/

noncomputable section

open scoped Manifold Topology
open Set

namespace Canon.IdealTriangulation

variable {S : MarkedSurface} (T : IdealTriangulation S)

/-- A connected set of unmarked boundary points lies in one edge of a triangulation. -/
lemma exists_inner_subset_of_isPreconnected {C : Set S.carrier} (hne : C.Nonempty)
    (hconn : IsPreconnected C) (ha : C ⊆ S.boundary) (ham : ∀ x ∈ C, x ∉ S.marked) :
    ∃ i, C ⊆ (T.edge i).inner ∧ (T.edge i).IsBoundary := by
  have hint : ∀ i, (T.edge i).IsInterior → Disjoint C (T.edge i).inner := fun i hi =>
    disjoint_left.2 fun x hx hx' =>
      (𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left (hi hx') (ha hx)
  -- closed pieces: the closed edges
  have hcov : C ⊆ ⋃ i, (T.edge i).inner := by
    intro x hx
    rcases T.cover x with h | ⟨i, hi⟩ | ⟨f, h⟩
    · exact absurd h (ham x hx)
    · exact mem_iUnion.2 ⟨i, hi⟩
    · exact absurd (ha hx) ((𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left
        (T.isInteriorPoint_of_mem_openFace h))
  obtain ⟨x, hx⟩ := hne
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov hx)
  refine ⟨i, ?_, (T.edge i).isInterior_or_isBoundary.resolve_left fun h =>
    disjoint_left.1 (hint i h) hx hi⟩
  have hclosed : ∀ j, IsClosed (T.edge j).image := fun j =>
    (isCompact_Icc.image_of_continuousOn (T.edge j).continuousOn).isClosed
  have himage : ∀ j, ∀ y ∈ (T.edge j).image, y ∉ S.marked → y ∈ (T.edge j).inner := by
    rintro j _ ⟨t, ht, rfl⟩ hy
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht'
    exacts [absurd (T.edge j).zero_mem hy, absurd (T.edge j).one_mem hy, ⟨t, ht', rfl⟩]
  have hinner : ∀ j, (T.edge j).inner ⊆ (T.edge j).image := fun j =>
    image_mono Ioo_subset_Icc_self
  intro y hy
  by_contra hne'
  obtain ⟨z, hz, hzi, hzo⟩ := isPreconnected_closed_iff.1 hconn (T.edge i).image
    (⋃ j : {j // j ≠ i}, (T.edge j).image) (hclosed i)
    (isClosed_iUnion_of_finite fun j => hclosed j)
    (fun z hz => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov hz)
      rcases eq_or_ne j i with rfl | hji
      exacts [.inl (hinner _ hj), .inr (mem_iUnion.2 ⟨⟨j, hji⟩, hinner _ hj⟩)])
    ⟨x, hx, hinner i hi⟩
    ⟨y, hy, by
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov hy)
      exact mem_iUnion.2 ⟨⟨j, fun e => hne' (e ▸ hj)⟩, hinner _ hj⟩⟩
  obtain ⟨⟨j, hj⟩, hzj⟩ := mem_iUnion.1 hzo
  exact (T.edge_disjoint hj).notMem_of_mem_left (himage j z hzj (ham z hz))
    (himage i z hzi (ham z hz))

/-- An arc in the boundary lies in one edge of a triangulation. -/
lemma exists_inner_subset_of_isBoundary {a : IdealArc S} (ha : a.IsBoundary) :
    ∃ i, a.inner ⊆ (T.edge i).inner ∧ (T.edge i).IsBoundary :=
  T.exists_inner_subset_of_isPreconnected a.inner_nonempty
    (isPreconnected_Ioo.image _ (a.continuousOn.mono Ioo_subset_Icc_self))
    (fun _ hx => ha hx) (forall_mem_image.2 a.notMem_marked)

/-- A boundary edge of a triangulation is a boundary edge of any other. -/
theorem exists_edge_inner_eq (T' : IdealTriangulation S) {j : Fin T'.numEdges}
    (hj : (T'.edge j).IsBoundary) : ∃ i, (T'.edge j).inner = (T.edge i).inner := by
  obtain ⟨i, hi, hib⟩ := T.exists_inner_subset_of_isBoundary hj
  obtain ⟨j', hj', -⟩ := T'.exists_inner_subset_of_isBoundary hib
  obtain rfl := T'.eq_of_inner_subset (hi.trans hj')
  exact ⟨i, hi.antisymm hj'⟩

end Canon.IdealTriangulation

end
