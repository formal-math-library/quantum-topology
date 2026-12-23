import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.EdgeCycle
import Canon.Other.Proofs.Lemmas.Manifold.PL.EulerStar

/-!
# Counting the faces of a closed triangulated three-manifold

Each tetrahedron has four triangles, each triangle lies in two tetrahedra, and the Euler sums of
the stars of the vertices give that the edges outnumber the vertices by the number of tetrahedra.
So the cycle ranks of the graph of vertices and edges and of the graph of triangles and
tetrahedra are equal, one more than the number of tetrahedra.

## Main results

* `Canon.card_edges_eq_card_vertices_add_card_tetrahedra`
* `Canon.card_triangles_eq_two_mul_card_tetrahedra`
-/

open Set Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {K : Geometry.SimplicialComplex ℝ E}

/-- A closed triangulated three-manifold has twice as many triangles as tetrahedra. -/
theorem card_triangles_eq_two_mul_card_tetrahedra (hK : K.faces.Finite)
    (hM : IsClosedTopologicalManifold 3 K.space) :
    (topFaces hK 2).card = 2 * (topFaces hK 3).card := by
  have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (fun r t : Finset E ↦ r ⊆ t) (s := topFaces hK 2) (t := topFaces hK 3)
  rw [Finset.sum_congr rfl fun r hr ↦
    (show (Finset.bipartiteAbove _ (topFaces hK 3) r).card = 2 from
      card_filter_topFaces_eq_two hK hM ((mem_topFaces hK).1 hr).1 ((mem_topFaces hK).1 hr).2),
    Finset.sum_congr rfl (s₁ := topFaces hK 3) fun t ht ↦
      (show (Finset.bipartiteBelow _ (topFaces hK 2) t).card = 4 from by
        obtain ⟨htf, htc⟩ := (mem_topFaces hK).1 ht
        rw [show Finset.bipartiteBelow (fun r t : Finset E ↦ r ⊆ t) (topFaces hK 2) t =
          t.powersetCard 3 by
            ext r
            simp only [Finset.mem_bipartiteBelow, mem_topFaces, Finset.mem_powersetCard]
            exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨K.down_closed htf h.1
              (Finset.card_pos.1 (by omega)), h.2⟩, h.1⟩⟩, Finset.card_powersetCard, htc]
        rfl)] at h
  simp only [Finset.sum_const, smul_eq_mul] at h
  omega

/-- The edges of a closed triangulated three-manifold outnumber the vertices by the number of
tetrahedra: its Euler characteristic is zero. -/
theorem card_edges_eq_card_vertices_add_card_tetrahedra (hK : K.faces.Finite)
    (hM : IsClosedTopologicalManifold 3 K.space) :
    (topFaces hK 1).card = (topFaces hK 0).card + (topFaces hK 3).card := by
  classical
  obtain ⟨hX, hb⟩ := plBoundary_space_eq_empty hK hM
  set F := hK.toFinset
  set V := topFaces hK 0
  have hF : ∀ {t}, t ∈ F ↔ t ∈ K.faces := hK.mem_toFinset
  -- the Euler sum of each vertex star
  have hstar : ∀ s ∈ V, ∑ t ∈ F.filter (s ⊆ ·), (-1 : ℤ) ^ (t.card - 1) = -1 := by
    intro s hs
    obtain ⟨x, hx⟩ := openFace_nonempty (K.nonempty_of_mem_faces ((mem_topFaces hK).1 hs).1)
    obtain ⟨U, f, hf, hxU⟩ := hX x (openFace_subset_space ((mem_topFaces hK).1 hs).1 hx)
    rw [euler_star_eq hK hf ((mem_topFaces hK).1 hs).1 hx hxU, if_neg (hb x)]
    norm_num
  -- exchange the sums
  have hswap : ∑ t ∈ F, (t.card : ℤ) * (-1) ^ (t.card - 1) = -(V.card : ℤ) := by
    have : ∀ t ∈ F, (V.filter (· ⊆ t)).card = t.card := fun t ht ↦ by
      rw [show V.filter (· ⊆ t) = t.powersetCard 1 by
        ext r
        simp only [V, Finset.mem_filter, mem_topFaces, Finset.mem_powersetCard]
        exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨K.down_closed (hF.1 ht) h.1
          (Finset.card_pos.1 (by omega)), h.2⟩, h.1⟩⟩, Finset.card_powersetCard,
        Nat.choose_one_right]
    calc ∑ t ∈ F, (t.card : ℤ) * (-1) ^ (t.card - 1)
        = ∑ t ∈ F, ∑ _s ∈ V.filter (· ⊆ t), (-1 : ℤ) ^ (t.card - 1) := by
          refine Finset.sum_congr rfl fun t ht ↦ ?_
          rw [Finset.sum_const, this t ht, nsmul_eq_mul]
      _ = ∑ s ∈ V, ∑ t ∈ F.filter (s ⊆ ·), (-1 : ℤ) ^ (t.card - 1) := by
          simp only [Finset.sum_filter]
          exact Finset.sum_comm
      _ = -(V.card : ℤ) := by rw [Finset.sum_congr rfl hstar]; simp
  have hrange : ∀ t ∈ F, t.card ∈ Finset.Icc 1 4 := fun t ht ↦ by
    obtain ⟨q, hq, htq⟩ := exists_topFace_superset_of_manifold hK
      hM.isTopologicalManifoldWithBoundary (hF.1 ht)
    exact Finset.mem_Icc.2 ⟨(K.nonempty_of_mem_faces (hF.1 ht)).card_pos,
      (Finset.card_le_card htq).trans ((mem_topFaces hK).1 hq).2.le⟩
  rw [← Finset.sum_fiberwise_of_maps_to hrange, Finset.sum_congr rfl (fun k _ ↦
    Finset.sum_congr rfl fun t ht ↦ by rw [(Finset.mem_filter.1 ht).2])] at hswap
  have hk : F.filter (fun t ↦ t.card = 1) = V ∧ F.filter (fun t ↦ t.card = 2) = topFaces hK 1 ∧
      F.filter (fun t ↦ t.card = 3) = topFaces hK 2 ∧
      F.filter (fun t ↦ t.card = 4) = topFaces hK 3 := ⟨rfl, rfl, rfl, rfl⟩
  simp only [Finset.sum_const, nsmul_eq_mul,
    show Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) from rfl] at hswap
  simp [hk.1, hk.2.1, hk.2.2.1, hk.2.2.2] at hswap
  have := card_triangles_eq_two_mul_card_tetrahedra hK hM
  omega

omit [DecidableEq E] in
/-- A nonempty triangulated three-manifold has a tetrahedron. -/
theorem topFaces_three_nonempty (hK : K.faces.Finite)
    (hM : IsTopologicalManifoldWithBoundary 3 K.space) [Nonempty K.space] :
    (topFaces hK 3).Nonempty := by
  obtain ⟨x⟩ := ‹Nonempty K.space›
  obtain ⟨s, hs, -⟩ := exists_face_mem_openFace K x.2
  obtain ⟨t, ht, -⟩ := exists_topFace_superset_of_manifold hK hM hs
  exact ⟨t, ht⟩

end Canon
