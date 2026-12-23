/-
The coordinates of the points of a triangulation.
-/
import Canon.Lemmas.Triangulation.Realization

/-!
# Points of a triangulation and their coordinates

A point of the realisation of a triangulation lies in the face spanned by the vertices at which its
coordinates do not vanish.

## Main results

* `TriangulationB.support_mem_faces`, `TriangulationB.mem_closedFace_support`: the face.
* `HQFT.StateSum.exists_extend_mem_stdRealization`: a point carried along an injective map of the
  vertices.
* `HQFT.StateSum.apply_eq_zero_of_sum_eq_one`: vertices away from the face.
-/

namespace TriangulationB

variable {M : Type*} [TopologicalSpace M] {T : TriangulationB M}

/-- The vertices with nonzero coordinates at a point of the realisation span a simplex. -/
theorem support_mem_faces (p : T.complex.stdRealization) :
    (Finset.univ.filter fun a => (p : Fin T.numVertices → ℝ) a ≠ 0) ∈ T.faces := by
  obtain ⟨s, hs, hp⟩ := Set.mem_iUnion₂.1 p.2
  refine T.down_closed s hs _ (fun a ha => ?_) ?_
  · exact AbstractSimplicialComplex.mem_of_mem_closedFace_of_ne_zero hp (Finset.mem_filter.1 ha).2
  · by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    have h1 := hp.1.2
    rw [Finset.sum_eq_zero fun a ha => not_not.1 (h ha)] at h1
    exact one_ne_zero h1.symm

/-- A point of the realisation lies in the face of its nonzero coordinates. -/
theorem mem_closedFace_support (p : T.complex.stdRealization) :
    (p : Fin T.numVertices → ℝ) ∈ AbstractSimplicialComplex.closedFace
      (Finset.univ.filter fun a => (p : Fin T.numVertices → ℝ) a ≠ 0) := by
  obtain ⟨s, -, hp⟩ := Set.mem_iUnion₂.1 p.2
  exact ⟨hp.1, fun a ha => by simpa using ha⟩

end TriangulationB

namespace HQFT.StateSum

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {T : TriangulationB M}
  {T' : TriangulationB N} {ι : Fin T.numVertices → Fin T'.numVertices}

/-- A point of the realisation carried along an injective map of the vertices. -/
theorem exists_extend_mem_stdRealization (hι : Function.Injective ι)
    (hmem : ∀ s ∈ T.complex.faces, s.image ι ∈ T'.complex.faces)
    (y : T.complex.stdRealization) :
    ∃ y' : T'.complex.stdRealization,
      (y' : Fin T'.numVertices → ℝ) = Function.extend ι (y : Fin T.numVertices → ℝ) 0 := by
  obtain ⟨s, hs, hys⟩ := Set.mem_iUnion₂.1 y.2
  set z : Fin T'.numVertices → ℝ := Function.extend ι (y : Fin T.numVertices → ℝ) 0 with hz
  have h0 : ∀ i, (∀ j, ι j ≠ i) → z i = 0 := fun i h =>
    Function.extend_apply' _ _ _ fun ⟨j, hj⟩ => h j hj
  have h1 : ∀ j, z (ι j) = (y : Fin T.numVertices → ℝ) j := fun j => hι.extend_apply _ _ j
  refine ⟨⟨z, AbstractSimplicialComplex.closedFace_subset_realization _ (hmem s hs)
    ⟨⟨fun i => ?_, ?_⟩, fun i hi => ?_⟩⟩, hz⟩
  · by_cases h : ∃ j, ι j = i
    · obtain ⟨j, rfl⟩ := h
      exact (h1 j).symm ▸ hys.1.1 j
    · exact (h0 i fun j hj => h ⟨j, hj⟩).ge
  · rw [← hys.1.2]
    refine (Finset.sum_of_injOn ι hι.injOn (fun _ _ => Finset.mem_univ _) (fun i _ hi => ?_)
      fun j _ => (h1 j).symm).symm
    exact h0 i fun j hj => hi ⟨j, Finset.mem_coe.2 (Finset.mem_univ j), hj⟩
  · by_cases h : ∃ j, ι j = i
    · obtain ⟨j, rfl⟩ := h
      rw [h1]
      exact hys.2 j fun hj => hi (Finset.mem_image_of_mem ι hj)
    · exact h0 i fun j hj => h ⟨j, hj⟩

/-- Where the coordinates add up to one on some vertices, they vanish elsewhere. -/
theorem apply_eq_zero_of_sum_eq_one {V : Type*} [TopologicalSpace V] {T : TriangulationB V}
    (y : T.complex.stdRealization) {ι : Type*} [Fintype ι] {κ : ι → Fin T.numVertices}
    (hκ : Function.Injective κ) (h : ∑ w, y.1 (κ w) = 1) {u : Fin T.numVertices}
    (hu : ∀ w, κ w ≠ u) : y.1 u = 0 := by
  obtain ⟨s, -, hys⟩ := Set.mem_iUnion₂.1 y.2
  have hle : ∑ i ∈ insert u (Finset.univ.image κ), y.1 i ≤ ∑ i, y.1 i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hys.1.1 i
  rw [Finset.sum_insert fun hm => by simp [hu] at hm,
    Finset.sum_image fun _ _ _ _ e => hκ e, h, hys.1.2] at hle
  exact le_antisymm (by linarith) (hys.1.1 u)

end HQFT.StateSum
