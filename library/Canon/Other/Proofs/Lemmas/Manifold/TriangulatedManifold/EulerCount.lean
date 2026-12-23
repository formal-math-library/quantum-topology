import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.SingularManifold
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The numbers of simplices of a triangulated closed three-manifold

The link of every vertex is a sphere, of Euler characteristic two. Adding this up over the vertices
shows that there are as many edges as vertices and tetrahedra together; each triangle is on two
tetrahedra, so there are twice as many triangles as tetrahedra.

## Main results

* `Canon.Triangulation.card_edgeFaces_eq_add`
* `Canon.OrientedSingularManifold.card_simplex_one_eq`
* `Canon.OrientedSingularManifold.card_simplex_two_eq`
-/

namespace Canon

namespace Triangulation

open TriangleSurface Classical

variable {M : Type*} [TopologicalSpace M] (T : Triangulation M)
  (hM : IsTopologicalManifoldWithBoundary 3 M) (hb : manifoldBoundary 3 M = ∅)

/-- Double counting of the faces of one size at the vertices. -/
theorem sum_card_simplicesOfDim_at (k : ℕ) :
    ∑ v, ((T.simplicesOfDim k).filter (v ∈ ·)).card = (k + 1) * (T.simplicesOfDim k).card := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun s hs ↦ ?_, Finset.sum_const, smul_eq_mul, mul_comm]
  simpa using (Finset.mem_filter.1 hs).2.2

include hM hb

/-- The Euler characteristic of the link of a vertex, in the faces at the vertex. -/
theorem card_faces_at_vertex (v : Fin T.numVertices) :
    (((T.simplicesOfDim 1).filter (v ∈ ·)).card : ℤ) -
        ((T.simplicesOfDim 2).filter (v ∈ ·)).card +
        ((T.simplicesOfDim 3).filter (v ∈ ·)).card = 2 := by
  have hX := T.isPLManifoldSet_geometricComplex hM
  have hK := T.finite_faces_geometricComplex
  have hvK : ({unitVertex v} : Finset (Fin T.numVertices → ℝ)) ∈ T.geometricComplex.faces :=
    ⟨{v}, T.complex.singleton_mem v, Finset.map_singleton _ _⟩
  set L := linkTriangles hK (unitVertex v) with hL
  let φ : Finset (Fin T.numVertices) → Finset (Fin T.numVertices → ℝ) := fun s ↦
    (s.erase v).map unitVertex
  have hφ : ∀ k, Set.InjOn φ ↑((T.simplicesOfDim k).filter (v ∈ ·)) := fun k a ha b hb h ↦ by
    have := Finset.map_injective _ h
    rw [← Finset.insert_erase (Finset.mem_filter.1 ha).2, this,
      Finset.insert_erase (Finset.mem_filter.1 hb).2]
  have hdim : ∀ {k s}, s ∈ T.simplicesOfDim k ↔ s ∈ T.complex.faces ∧ s.card = k + 1 :=
    fun {k s} ↦ by simp [simplicesOfDim]
  have hmem : ∀ q, q ∈ L ↔ ∃ s ∈ (T.simplicesOfDim 3).filter (v ∈ ·), φ s = q := by
    intro q
    rw [hL, mem_linkTriangles]
    constructor
    · rintro ⟨hvq, hq, hqc⟩
      obtain ⟨s, hs, heq⟩ := T.mem_faces_geometricComplex.1 hq
      have hvs : v ∈ s := by
        have := (heq.symm ▸ Finset.mem_insert_self _ q : unitVertex v ∈ s.map unitVertex)
        simpa using this
      refine ⟨s, Finset.mem_filter.2 ⟨hdim.2 ⟨hs, ?_⟩, hvs⟩, ?_⟩
      · rw [← Finset.card_map unitVertex, heq, Finset.card_insert_of_notMem hvq, hqc]
      · rw [show φ s = (s.map unitVertex).erase (unitVertex v) by simp [φ, Finset.map_erase],
          heq, Finset.erase_insert hvq]
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨hs, hvs⟩ := Finset.mem_filter.1 hs
      obtain ⟨hsf, hsc⟩ := hdim.1 hs
      refine ⟨by simp [φ], ?_, ?_⟩
      · rw [← Finset.map_insert, Finset.insert_erase hvs]
        exact ⟨s, hsf, rfl⟩
      · simp only [φ, Finset.card_map, Finset.card_erase_of_mem hvs, hsc]
  have hcard : ∀ k, 1 ≤ k → k ≤ 3 →
      (L.biUnion (Finset.powersetCard k)).card = ((T.simplicesOfDim k).filter (v ∈ ·)).card := by
    intro k hk1 hk3
    rw [← Finset.card_image_of_injOn (hφ k)]
    congr 1
    ext q
    simp only [Finset.mem_biUnion, Finset.mem_powersetCard, Finset.mem_image]
    constructor
    · rintro ⟨t, ht, hqt, hqc⟩
      obtain ⟨s, hs, rfl⟩ := (hmem t).1 ht
      obtain ⟨hs, hvs⟩ := Finset.mem_filter.1 hs
      obtain ⟨u, hu, rfl⟩ := Finset.subset_map_iff.1 hqt
      have hvu : v ∉ u := fun h ↦ Finset.notMem_erase v s (hu h)
      refine ⟨insert v u, Finset.mem_filter.2 ⟨hdim.2 ⟨(T.complex.isRelLowerSet_faces
        (hdim.1 hs).1).2 (Finset.insert_subset hvs (hu.trans (Finset.erase_subset _ _)))
          (Finset.insert_nonempty _ _), ?_⟩, Finset.mem_insert_self _ _⟩, ?_⟩
      · rw [Finset.card_insert_of_notMem hvu, ← hqc, Finset.card_map]
      · simp only [φ, Finset.erase_insert hvu]
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨hu, hvu⟩ := Finset.mem_filter.1 hu
      obtain ⟨t, ht, hut⟩ := exists_tet_superset hX (hdim.1 hu).1
      exact ⟨φ t, (hmem _).2 ⟨t, Finset.mem_filter.2 ⟨ht, hut hvu⟩, rfl⟩,
        Finset.map_subset_map.2 (Finset.erase_subset_erase v hut),
        by simp only [φ, Finset.card_map, Finset.card_erase_of_mem hvu, (hdim.1 hu).2]; omega⟩
  rcases isDisc_linkTriangles_or_isSphere hK (hM.of_homeomorph T.spaceHomeo.symm) hvK with
    hD | ⟨hS, -, -, hχ⟩
  · exfalso
    obtain ⟨e, he⟩ := hD.boundary_nonempty
    obtain ⟨hee, hdeg⟩ := Finset.mem_filter.1 he
    have hev : unitVertex v ∉ e := fun h ↦ by
      obtain ⟨t, ht, hte⟩ := Finset.mem_biUnion.1 hee
      exact ((mem_linkTriangles hK).1 ht).1 ((Finset.mem_powersetCard.1 hte).1 h)
    obtain ⟨u, hu, hue⟩ : ∃ u ∈ (T.simplicesOfDim 2).filter (v ∈ ·), φ u = e := by
      have h2 := hcard 2 (by norm_num) (by norm_num)
      have hsub : ((T.simplicesOfDim 2).filter (v ∈ ·)).image φ ⊆
          L.biUnion (Finset.powersetCard 2) := fun q hq ↦ by
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hq
        obtain ⟨t, ht, hut⟩ := exists_tet_superset hX (hdim.1 (Finset.mem_filter.1 hu).1).1
        exact Finset.mem_biUnion.2 ⟨φ t, (hmem _).2 ⟨t, Finset.mem_filter.2
          ⟨ht, hut (Finset.mem_filter.1 hu).2⟩, rfl⟩, Finset.mem_powersetCard.2
          ⟨Finset.map_subset_map.2 (Finset.erase_subset_erase v hut),
            by simp only [φ, Finset.card_map,
              Finset.card_erase_of_mem (Finset.mem_filter.1 hu).2,
              (hdim.1 (Finset.mem_filter.1 hu).1).2]⟩⟩
      have := Finset.eq_of_subset_of_card_le hsub
        (by rw [Finset.card_image_of_injOn (hφ 2), h2])
      exact Finset.mem_image.1 (this ▸ hee)
    obtain ⟨hu, hvu⟩ := Finset.mem_filter.1 hu
    rw [degree_linkTriangles hK hev] at hdeg
    have hmap : insert (unitVertex v) e = u.map unitVertex := by
      rw [← hue, ← Finset.map_insert, Finset.insert_erase hvu]
    have h1 : ((topFaces hK 3).filter (u.map unitVertex ⊆ ·)).card = 1 := hmap ▸ hdeg
    rw [show ((topFaces hK 3).filter (u.map unitVertex ⊆ ·)).card = (T.tetraComplex.tetsAt u).card
      from T.degree_topFaces_map, T.card_tetsAt_eq_two hM hb (hdim.1 hu).1 (hdim.1 hu).2] at h1
    omega
  · rw [eulerChar] at hχ
    have h1 : (TriangleSurface.vertices L).card = (L.biUnion (Finset.powersetCard 1)).card := by
      rw [← Finset.card_image_of_injective _ (f := fun x ↦ ({x} : Finset _))
        Finset.singleton_injective]
      congr 1
      ext q
      simp only [TriangleSurface.vertices, Finset.mem_image, Finset.mem_biUnion, id_eq,
        Finset.mem_powersetCard, Finset.card_eq_one]
      constructor
      · rintro ⟨a, ⟨t, ht, hat⟩, rfl⟩
        exact ⟨t, ht, Finset.singleton_subset_iff.2 hat, a, rfl⟩
      · rintro ⟨t, ht, hqt, a, rfl⟩
        exact ⟨a, ⟨t, ht, Finset.singleton_subset_iff.1 hqt⟩, rfl⟩
    have h3 : L.card = ((T.simplicesOfDim 3).filter (v ∈ ·)).card := by
      rw [← Finset.card_image_of_injOn (hφ 3)]
      congr 1
      ext q
      rw [Finset.mem_image, hmem]
    rw [h1, hcard 1 le_rfl (by norm_num), h3,
      show (TriangleSurface.edges L).card = ((T.simplicesOfDim 2).filter (v ∈ ·)).card from
        hcard 2 (by norm_num) (by norm_num)] at hχ
    exact hχ

/-- Each triangle is on two tetrahedra, so there are twice as many triangles as tetrahedra. -/
theorem card_triangleFaces_eq :
    (T.simplicesOfDim 2).card = 2 * (T.simplicesOfDim 3).card := by
  have hdim : ∀ {k s}, s ∈ T.simplicesOfDim k ↔ s ∈ T.complex.faces ∧ s.card = k + 1 :=
    fun {k s} ↦ by simp [simplicesOfDim]
  have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (fun F t ↦ F ⊆ t) (s := T.simplicesOfDim 2) (t := T.simplicesOfDim 3)
  have htwo : ∀ F ∈ T.simplicesOfDim 2,
      ((T.simplicesOfDim 3).bipartiteAbove (fun F t ↦ F ⊆ t) F).card = 2 := fun F hF ↦
    T.card_tetsAt_eq_two hM hb (hdim.1 hF).1 (hdim.1 hF).2
  rw [Finset.sum_congr rfl htwo, Finset.sum_const, smul_eq_mul] at h
  rw [Finset.sum_congr rfl fun t ht ↦ show _ = 4 from ?_, Finset.sum_const, smul_eq_mul] at h
  · omega
  · have : (T.simplicesOfDim 2).bipartiteBelow (fun F t ↦ F ⊆ t) t = t.powersetCard 3 := by
      ext F
      simp only [Finset.bipartiteBelow, Finset.mem_filter, hdim, Finset.mem_powersetCard]
      exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨(T.complex.isRelLowerSet_faces (hdim.1 ht).1).2
        h.1 (Finset.card_pos.1 (by omega)), h.2⟩, h.1⟩⟩
    rw [this, Finset.card_powersetCard, (hdim.1 ht).2]
    rfl

/-- There are as many edges as vertices and tetrahedra together. -/
theorem card_edgeFaces_eq_add :
    (T.simplicesOfDim 1).card = (T.simplicesOfDim 0).card + (T.simplicesOfDim 3).card := by
  have h0 : (T.simplicesOfDim 0).card = T.numVertices := by
    refine Eq.trans ?_ (Finset.card_univ.trans (Fintype.card_fin T.numVertices))
    rw [← Finset.card_image_of_injective (Finset.univ : Finset (Fin T.numVertices))
      Finset.singleton_injective]
    congr 1
    ext s
    simp only [simplicesOfDim, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      zero_add, Finset.card_eq_one]
    exact ⟨fun ⟨_, a, ha⟩ ↦ ⟨a, ha.symm⟩, fun ⟨a, ha⟩ ↦ 
      ⟨ha ▸ T.complex.singleton_mem a, a, ha.symm⟩⟩
  have h := Finset.sum_congr rfl fun v (_ : v ∈ (Finset.univ : Finset (Fin T.numVertices))) ↦
    card_faces_at_vertex T hM hb v
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Nat.cast_sum,
    sum_card_simplicesOfDim_at, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h
  push_cast at h
  have := card_triangleFaces_eq T hM hb
  omega

end Triangulation

namespace OrientedSingularManifold

variable {n : ℕ} (S : OrientedSingularManifold (Fin n)) {M : Type*} [TopologicalSpace M]
  (h : geometricRealization S.toAbstractSimplicialComplex ≃ₜ M)

/-- The simplices of an ordered complex are its faces of that size. -/
theorem card_simplex_eq_simplicesOfDim (k : ℕ) :
    Fintype.card (S.Simplex k) =
      (Triangulation.simplicesOfDim ⟨n, S.toAbstractSimplicialComplex, h⟩ k).card := by
  classical
  rw [← Fintype.card_coe]
  refine Fintype.card_of_bijective (f := fun s : S.Simplex k ↦ (⟨s.vertices, Finset.mem_filter.2
    ⟨Finset.mem_univ _, s.2.2, s.card_vertices⟩⟩ : {x // x ∈ _})) ⟨fun a b e ↦
      OrderedSimplicialComplex.Simplex.eq_of_vertices_eq (congrArg Subtype.val e),
      fun ⟨s, hs⟩ ↦ ?_⟩
  obtain ⟨-, hsf, hsc⟩ := Finset.mem_filter.1 hs
  obtain ⟨t, ht⟩ := OrderedSimplicialComplex.exists_simplex
    (K := S.toOrderedSimplicialComplex) hsf hsc
  exact ⟨t, Subtype.ext ht⟩

variable (hM : IsTopologicalManifoldWithBoundary 3 M) (hb : manifoldBoundary 3 M = ∅)

include h hM hb

/-- A triangulated closed three-manifold has as many edges as vertices and tetrahedra together. -/
theorem card_simplex_one_eq :
    Fintype.card (S.Simplex 1) = Fintype.card (S.Simplex 0) + Fintype.card (S.Simplex 3) := by
  simp only [card_simplex_eq_simplicesOfDim S h]
  exact Triangulation.card_edgeFaces_eq_add _ hM hb

/-- A triangulated closed three-manifold has twice as many triangles as tetrahedra. -/
theorem card_simplex_two_eq : Fintype.card (S.Simplex 2) = 2 * Fintype.card (S.Simplex 3) := by
  simp only [card_simplex_eq_simplicesOfDim S h]
  exact Triangulation.card_triangleFaces_eq _ hM hb

end OrientedSingularManifold

end Canon
