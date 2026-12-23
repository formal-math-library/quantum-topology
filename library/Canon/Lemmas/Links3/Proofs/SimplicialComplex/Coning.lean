import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.RingDisc
import Canon.Lemmas.LowDimensionalTopology.Tower.Carried.ConedGluing
import Canon.Published3.SimplicialComplex.Cone
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Boundary

/-!
# Cones given by their largest simplices

The proofs describe the cone over a polygon, and a three-dimensional complex with its boundary coned
off, by lists of triangles and of tetrahedra. With their nonempty subsets these are the simplices of
the official complexes. Officially the apex alone is always a simplex. This is a difference only for
a polygon without sides and for a complex without boundary.

## Main results

* `Published3.Links.Coning.mem_simplicialCone_iff_coneFan`: the cone over a polygon.
* `Published3.Links.Coning.mem_coneOff_iff_coneFamily`: a set of tetrahedra with the triangles of
  single tetrahedra coned off.
* `Published3.Links.Coning.mem_coneOff_iff_conedTets`: a triangulated 3-manifold with its boundary
  coned off.
-/

open Finset LowDimensionalTopology.Tower LowDimensionalTopology.Tower.Bundle Port Port.TriangleSurface

namespace Published3.Links.Coning

variable {V : Type*}

/-- A set of vertices lies in a cone when its vertices other than the apex lie in the base. -/
theorem subset_insertNone_iff {t : Finset (Option V)} {s : Finset V} :
    t ⊆ s.insertNone ↔ t.eraseNone ⊆ s := by
  refine ⟨fun h v hv => some_mem_insertNone.1 (h (mem_eraseNone.1 hv)), fun h => ?_⟩
  rintro (_ | v) hv
  exacts [none_mem_insertNone, some_mem_insertNone.2 (h (mem_eraseNone.2 hv))]

/-- If a family of simplices generates a complex, the simplices of the cone over this complex are
the apex and the nonempty subsets of the cones over the members of the family. -/
theorem mem_simplicialCone_iff {F : Set (Finset V)} {K : PreAbstractSimplicialComplex V}
    (hK : ∀ s, s ∈ K ↔ s.Nonempty ∧ ∃ σ ∈ F, s ⊆ σ) (t : Finset (Option V)) :
    t ∈ complexCone K ↔ t = {none} ∨ t.Nonempty ∧ ∃ σ ∈ F, t ⊆ σ.insertNone := by
  simp only [subset_insertNone_iff]
  constructor
  · rintro ⟨h0, h1 | h1⟩
    · refine Or.inl (eq_singleton_iff_nonempty_unique_mem.2 ⟨h0, ?_⟩)
      rintro (_ | v) hv
      exacts [rfl, absurd (mem_eraseNone.2 hv) (h1 ▸ notMem_empty v)]
    · exact Or.inr ⟨h0, ((hK _).1 h1).2⟩
  · rintro (rfl | ⟨h0, h1⟩)
    · exact ⟨singleton_nonempty _, Or.inl eraseNone_none⟩
    · exact ⟨h0, t.eraseNone.eq_empty_or_nonempty.imp id fun h2 => (hK _).2 ⟨h2, h1⟩⟩

/-- The triangles of the fan of a closed list are the cones over its edges. -/
theorem coneFan_eq_image [DecidableEq V] (l : List V) :
    coneFan l = insertNone '' closedEdges l := by
  have h : ∀ a b : V, insertNone {a, b} = {none, some a, some b} := fun a b => by
    ext (_ | v) <;> simp
  ext σ
  rw [mem_coneFan]
  constructor
  · rintro ⟨e, he, rfl⟩
    exact ⟨_, ⟨e, he, rfl⟩, h _ _⟩
  · rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩
    exact ⟨e, he, h _ _⟩

/-- **The cone over a polygon.** If the edges of a closed list generate the complex `K`, the
simplices of the official cone over `K` are the apex and the nonempty subsets of the triangles of
the fan of the list. -/
theorem mem_simplicialCone_iff_coneFan [DecidableEq V] {l : List V}
    {K : PreAbstractSimplicialComplex V}
    (hK : ∀ s, s ∈ K ↔ s.Nonempty ∧ ∃ σ ∈ closedEdges l, s ⊆ σ) (t : Finset (Option V)) :
    t ∈ complexCone K ↔ t = {none} ∨ t.Nonempty ∧ ∃ σ ∈ coneFan l, t ⊆ σ := by
  rw [mem_simplicialCone_iff hK, coneFan_eq_image, Set.exists_mem_image]

/-- **Coning off the boundary of a set of tetrahedra.** If the tetrahedra in `Q` generate the
complex `K`, and the triangles of single tetrahedra generate `L`, the simplices of `K` with `L`
coned off are the apex and the nonempty subsets of the members of the coned family. -/
theorem mem_coneOff_iff_coneFamily [DecidableEq V] {Q : Finset (Finset V)}
    {K L : PreAbstractSimplicialComplex V} (hK : ∀ s, s ∈ K ↔ s.Nonempty ∧ ∃ q ∈ Q, s ⊆ q)
    (hL : ∀ s, s ∈ L ↔ s.Nonempty ∧ ∃ F ∈ boundaryTriangles Q, s ⊆ F) (t : Finset (Option V)) :
    t ∈ coneOff K L ↔ t = {none} ∨ t.Nonempty ∧ ∃ σ ∈ coneFamily Q, t ⊆ σ := by
  have h1 : t ∈ K.map some ↔ t.Nonempty ∧ ∃ q ∈ Q, t ⊆ q.map .some := by
    constructor
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨h0, q, hq, hsq⟩ := (hK s).1 hs
      exact ⟨h0.image _, q, hq, (image_subset_image hsq).trans (map_eq_image .some q).superset⟩
    · rintro ⟨h0, q, hq, htq⟩
      have h2 : t.eraseNone.image some = t := by
        rw [image_some_eraseNone, erase_eq_of_notMem fun h => by simpa using htq h]
      refine ⟨t.eraseNone, (hK _).2 ⟨image_nonempty.1 (h2.symm ▸ h0), q, hq, fun v hv => ?_⟩, h2⟩
      simpa using htq (mem_eraseNone.1 hv)
  have h2 : t ∈ coneOff K L ↔ t ∈ K.map some ∨ t ∈ complexCone L := Iff.rfl
  rw [h2, h1, mem_simplicialCone_iff (F := boundaryTriangles Q) hL, or_left_comm, ← and_or_left]
  simp only [mem_coneFamily, or_and_right, exists_or, mem_coe]
  refine or_congr Iff.rfl (and_congr Iff.rfl (or_congr ?_ ?_))
  · exact ⟨fun ⟨q, hq, h⟩ => ⟨_, ⟨q, hq, rfl⟩, h⟩, fun ⟨_, ⟨q, hq, e⟩, h⟩ => ⟨q, hq, e ▸ h⟩⟩
  · exact ⟨fun ⟨q, hq, h⟩ => ⟨_, ⟨q, hq, rfl⟩, h⟩, fun ⟨_, ⟨q, hq, e⟩, h⟩ => ⟨q, hq, e ▸ h⟩⟩

/-- **Coning off the boundary of a 3-manifold.** For a finite complex `K` that triangulates a
3-manifold, the simplices of `K` with its boundary coned off are the apex and the nonempty subsets
of the coned tetrahedra. -/
theorem mem_coneOff_iff_conedTets {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] {K : Geometry.SimplicialComplex ℝ E}
    (hK : K.faces.Finite) (hX : IsPLManifoldSet 3 K.space) (t : Finset (Option E)) :
    t ∈ coneOff K.toPreAbstractSimplicialComplex (K.boundary 3).toPreAbstractSimplicialComplex ↔
      t = {none} ∨ t.Nonempty ∧ ∃ σ ∈ conedTets hK, t ⊆ σ := by
  refine mem_coneOff_iff_coneFamily (fun s => ⟨fun hs => ⟨K.nonempty_of_mem_faces hs,
    exists_topFace_superset hK hX hs⟩, fun ⟨h0, q, hq, hsq⟩ =>
      K.down_closed ((mem_topFaces hK).1 hq).1 hsq h0⟩) (fun s => ?_) t
  simp only [mem_boundaryTriangles, degree, card_eq_one, eq_singleton_iff_unique_mem, mem_filter,
    mem_topFaces]
  constructor
  · rintro ⟨hs, u, -, hsu, hu, w, hw, h⟩
    exact ⟨K.nonempty_of_mem_faces hs, u, ⟨hu, w, ⟨⟨hw.1, hw.2.2⟩, hw.2.1⟩,
      fun v hv => h v ⟨hv.1.1, hv.2, hv.1.2⟩⟩, hsu⟩
  · rintro ⟨h0, u, ⟨hu, w, hw, h⟩, hsu⟩
    exact ⟨K.down_closed hw.1.1 (hsu.trans hw.2) h0, u,
      K.down_closed hw.1.1 hw.2 (h0.mono hsu), hsu, hu, w, ⟨hw.1.1, hw.2, hw.1.2⟩,
      fun v hv => h v ⟨⟨hv.1, hv.2.2⟩, hv.2.1⟩⟩

end Published3.Links.Coning
