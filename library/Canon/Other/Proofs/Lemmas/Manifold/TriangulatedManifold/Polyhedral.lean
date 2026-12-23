import Canon.Other.Proofs.Lemmas.Manifold.PL.TopologicalChart
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedExterior.Tetrahedra
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.LinkChart
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.Vertex

/-!
# A triangulated three-manifold is polyhedral

The realisation of a triangulation of a topological three-manifold with boundary is a
piecewise-linear three-manifold with the same boundary, and its tetrahedra form a pseudo-manifold.

## Main results

* `Canon.Triangulation.isPLManifoldSet_geometricComplex`
* `Canon.Triangulation.mem_plBoundary_iff`
* `Canon.Triangulation.isPseudoManifold_tetraComplex`
-/

open Set

namespace Canon

/-- A finite complex whose space is a topological three-manifold with boundary is a
piecewise-linear three-manifold. -/
theorem isPLManifoldSet_of_isTopologicalManifoldWithBoundary {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {K : Geometry.SimplicialComplex ℝ E}
    (hK : K.faces.Finite) (hM : IsTopologicalManifoldWithBoundary 3 K.space) :
    IsPLManifoldSet 3 K.space := by
  classical
  exact isPLManifoldSet_of_links hK (fun s hs ↦ exists_topFace_superset_of_manifold hK hM hs)
    fun v hv ↦ isDisc_linkTriangles_or_isSphere hK hM hv

namespace Triangulation

variable {M : Type*} [TopologicalSpace M] (T : Triangulation M)

/-- The realisation of a triangulated three-manifold is a piecewise-linear three-manifold. -/
theorem isPLManifoldSet_geometricComplex (hM : IsTopologicalManifoldWithBoundary 3 M) :
    IsPLManifoldSet 3 T.geometricComplex.space :=
  isPLManifoldSet_of_isTopologicalManifoldWithBoundary T.finite_faces_geometricComplex
    (hM.of_homeomorph T.spaceHomeo.symm)

/-- The boundary of the realisation goes to the boundary of the manifold. -/
theorem mem_plBoundary_iff (hM : IsTopologicalManifoldWithBoundary 3 M)
    (x : T.geometricComplex.space) :
    x.1 ∈ plBoundary 3 T.geometricComplex.space ↔ T.spaceHomeo x ∈ manifoldBoundary 3 M := by
  rw [mem_plBoundary_iff_mem_manifoldBoundary (T.isPLManifoldSet_geometricComplex hM) x]
  exact OpenPartialHomeomorph.mem_manifoldBoundary_iff T.spaceHomeo.toOpenPartialHomeomorph
    (mem_univ x)

/-- The tetrahedra of a triangulated three-manifold form a pseudo-manifold. -/
theorem isPseudoManifold_tetraComplex (hM : IsTopologicalManifoldWithBoundary 3 M) :
    T.tetraComplex.IsPseudoManifold := by
  classical
  have hK := T.finite_faces_geometricComplex
  have hK3 : IsTopologicalManifoldWithBoundary 3 T.geometricComplex.space :=
    hM.of_homeomorph T.spaceHomeo.symm
  refine ⟨fun F hF ↦ ?_, fun e he d hd s hs t ht ↦ ?_⟩
  · obtain ⟨q, hq, hFq, hF3⟩ := (TetraComplex.mem_triangles _).1 hF
    rw [← T.degree_topFaces_map]
    exact card_filter_topFaces_le_two hK hK3 (T.map_mem_faces_geometricComplex.2
      (mem_faces_of_subset_tet hq hFq (Finset.card_pos.1 (by omega)))) (by simp [hF3])
  obtain ⟨q, hq, heq, he2⟩ := (TetraComplex.mem_edges _).1 he
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 he2
  have hpair : ({a, b} : Finset (Fin T.numVertices)).map unitVertex =
      {unitVertex a, unitVertex b} := by simp [Finset.map_insert]
  have hef : ({unitVertex a, unitVertex b} : Finset (Fin T.numVertices → ℝ)) ∈
      T.geometricComplex.faces := hpair ▸ T.map_mem_faces_geometricComplex.2
    (mem_faces_of_subset_tet hq heq (Finset.insert_nonempty a _))
  have hmem : ∀ u ∈ T.tetraComplex.tetsAt {a, b}, u.map unitVertex ∈ topFaces hK 3 ∧
      ({unitVertex a, unitVertex b} : Finset (Fin T.numVertices → ℝ)) ⊆ u.map unitVertex := by
    intro u hu
    obtain ⟨hu, hsub⟩ := Finset.mem_filter.1 hu
    rw [T.topFaces_geometricComplex, ← hpair]
    exact ⟨Finset.mem_image_of_mem _ hu, Finset.map_subset_map.2 hsub⟩
  have hwalk := reflTransGen_adjAround_edge hK hK3 (unitVertex.injective.ne hab) hef
    (hmem s hs).1 (hmem s hs).2 (hmem t ht).1 (hmem t ht).2
  -- read the walk on the numbered vertices
  suffices h : ∀ p, Relation.ReflTransGen (AdjAround T.geometricComplex 3
      {unitVertex a, unitVertex b}) (s.map unitVertex) p →
      ∀ u ∈ T.tetraComplex.tets, u.map unitVertex = p → d s = d u from
    h _ hwalk t (Finset.mem_filter.1 ht).1 rfl
  intro p hp
  induction hp with
  | refl => exact fun u _ hu ↦ by rw [Finset.map_injective _ hu]
  | @tail p q _ hpq ih =>
    obtain ⟨⟨hpf, hep, hpc⟩, ⟨-, heq', -⟩, hc⟩ := hpq
    rintro u hu rfl
    obtain ⟨r, hr, rfl⟩ := T.mem_faces_geometricComplex.1 hpf
    have hr' : r ∈ T.tetraComplex.tets := T.mem_tets.2 ⟨hr, by simpa using hpc⟩
    rw [ih r hr' rfl]
    rw [← hpair, Finset.map_subset_map] at hep heq'
    rw [← Finset.map_inter, Finset.card_map] at hc
    exact hd (r ∩ u) (Finset.mem_filter.2 ⟨(TetraComplex.mem_triangles _).2
      ⟨r, hr', Finset.inter_subset_left, hc⟩, Finset.subset_inter hep heq'⟩)
      r (Finset.mem_filter.2 ⟨hr', Finset.inter_subset_left⟩)
      u (Finset.mem_filter.2 ⟨hu, Finset.inter_subset_right⟩)

end Triangulation

end Canon
