import Canon.Other.Proofs.Lemmas.Manifold.OrderedComplex
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedExterior.Orientation
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.Polyhedral
import Canon.Other.Proofs.Manifold.Triangulation.Singular

/-!
# Triangulated closed three-manifolds as singular manifolds

In a triangulation of a three-manifold without boundary each triangle is on two tetrahedra and the
link of each edge is a circle, so the complex is a singular manifold. When the manifold is
orientable, the order of the vertex numbers and signs on the tetrahedra make it an oriented one.

## Main results

* `Canon.Triangulation.isSingularManifold`
* `Canon.Triangulation.exists_orientedSingularManifold`
-/

open Set

namespace Canon

namespace Triangulation

variable {M : Type*} [TopologicalSpace M] (T : Triangulation M)

/-- Each triangle of a triangulated three-manifold without boundary is on two tetrahedra. -/
theorem card_tetsAt_eq_two (hM : IsTopologicalManifoldWithBoundary 3 M)
    (hb : manifoldBoundary 3 M = ∅) {F : Finset (Fin T.numVertices)} (hF : F ∈ T.complex.faces)
    (hFc : F.card = 3) : (T.tetraComplex.tetsAt F).card = 2 := by
  classical
  have hX := T.isPLManifoldSet_geometricComplex hM
  have hFt := (mem_triangles_iff hX).2 ⟨hF, hFc⟩
  obtain ⟨t, ht, hsub⟩ := exists_tet_superset hX hF
  have h0 : 0 < (T.tetraComplex.tetsAt F).card :=
    Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨ht, hsub⟩⟩
  have h2 := (T.isPseudoManifold_tetraComplex hM).card_tetsAt_le F hFt
  by_contra hne
  obtain ⟨v, hv⟩ := Finset.card_pos.1 (show 0 < F.card by omega)
  have hmem : unitVertex v ∈ closedSimplex F := by
    rw [← convexHull_map_unitVertex]
    exact subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_map_of_mem _ hv))
  have hbd := closedSimplex_subset_plBoundary hX (F := F) ⟨hFt, by omega⟩ hmem
  have hb' := (T.mem_plBoundary_iff hM ⟨_, hbd.1⟩).1 hbd
  rw [hb] at hb'
  exact hb'

open scoped Classical in
/-- The tetrahedra at a triangle match the vertices of its link. -/
theorem ncard_linkVertices_eq_card_tetsAt {F : Finset (Fin T.numVertices)} (hFc : F.card = 3) :
    (SimplicialComplex.linkVertices T.complex F).ncard = (T.tetraComplex.tetsAt F).card := by
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun v _ ↦ insert v F) (fun v hv ↦ ?_) (fun v w hv hw h ↦ ?_) fun t ht ↦ ?_
  · exact Finset.mem_filter.2
      ⟨T.mem_tets.2 ⟨hv.2, by rw [Finset.card_insert_of_notMem hv.1, hFc]⟩,
        Finset.subset_insert v F⟩
  · exact (Finset.mem_insert.1 (h ▸ Finset.mem_insert_self v F : v ∈ insert w F)).resolve_right hv.1
  · obtain ⟨ht, hFt⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 ht)
    obtain ⟨htf, htc⟩ := T.mem_tets.1 ht
    obtain ⟨v, hv⟩ := Finset.card_eq_one.1
      (show (t \ F).card = 1 by rw [Finset.card_sdiff_of_subset hFt, htc, hFc])
    have heq : insert v F = t := by
      rw [Finset.insert_eq, ← hv, Finset.sdiff_union_of_subset hFt]
    exact ⟨v, ⟨(Finset.mem_sdiff.1 (hv ▸ Finset.mem_singleton_self v)).2, heq ▸ htf⟩, heq⟩

/-- The link of a triangle of a triangulated three-manifold without boundary is two points. -/
theorem ncard_linkVertices_triangle (hM : IsTopologicalManifoldWithBoundary 3 M)
    (hb : manifoldBoundary 3 M = ∅) {F : Finset (Fin T.numVertices)} (hF : F ∈ T.complex.faces)
    (hFc : F.card = 3) : (SimplicialComplex.linkVertices T.complex F).ncard = 2 := by
  classical
  rw [T.ncard_linkVertices_eq_card_tetsAt hFc, T.card_tetsAt_eq_two hM hb hF hFc]

/-- The complex of a triangulated three-manifold without boundary is a singular manifold. -/
theorem isSingularManifold (hM : IsTopologicalManifoldWithBoundary 3 M)
    (hb : manifoldBoundary 3 M = ∅) : SimplicialComplex.IsSingularManifold T.complex := by
  classical
  have hX := T.isPLManifoldSet_geometricComplex hM
  refine ⟨fun s hs ↦ card_le_four hX hs, fun e he hec ↦ ?_, fun e he hec v ↦ ?_,
    fun F hF hFc ↦ T.ncard_linkVertices_triangle hM hb hF hFc⟩
  · set G := SimplicialComplex.linkGraph T.complex e
    have hmem : ∀ {t u}, t ∈ T.tetraComplex.tetsAt e → u ∈ t → u ∉ e →
        u ∈ SimplicialComplex.linkVertices T.complex e := fun ht hut hue ↦ by
      obtain ⟨ht, het⟩ := Finset.mem_filter.1 ht
      exact ⟨hue, mem_faces_of_subset_tet ht (Finset.insert_subset hut het)
        (Finset.insert_nonempty _ _)⟩
    have hadj : ∀ {t} {u w : SimplicialComplex.linkVertices T.complex e},
        t ∈ T.tetraComplex.tetsAt e → u.1 ∈ t → w.1 ∈ t → G.Reachable u w :=
        fun {t u w} ht hu hw ↦ by
      obtain ⟨ht, het⟩ := Finset.mem_filter.1 ht
      rcases eq_or_ne u w with rfl | hne
      · exact SimpleGraph.Reachable.refl u
      · exact SimpleGraph.Adj.reachable ⟨hne, Or.inl (mem_faces_of_subset_tet ht
          (Finset.insert_subset hu (Finset.insert_subset hw het)) (Finset.insert_nonempty _ _))⟩
    have hex : ∀ v : SimplicialComplex.linkVertices T.complex e,
        ∃ t ∈ T.tetraComplex.tetsAt e, v.1 ∈ t := fun v ↦ by
      obtain ⟨t, ht, hsub⟩ := exists_tet_superset hX v.2.2
      exact ⟨t, Finset.mem_filter.2 ⟨ht, (Finset.subset_insert _ _).trans hsub⟩,
        hsub (Finset.mem_insert_self _ _)⟩
    have hne : Nonempty (SimplicialComplex.linkVertices T.complex e) := by
      obtain ⟨t, ht, het⟩ := exists_tet_superset hX he
      obtain ⟨u, hut, hue⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (show e.card < t.card by rw [hec, (T.mem_tets.1 ht).2]; norm_num)
      exact ⟨⟨u, hmem (Finset.mem_filter.2 ⟨ht, het⟩) hut hue⟩⟩
    refine SimpleGraph.connected_iff _ |>.2 ⟨fun v₀ v ↦ ?_, hne⟩
    let d : Finset (Fin T.numVertices) → ZMod 2 := fun t ↦
      if ∃ u : SimplicialComplex.linkVertices T.complex e, u.1 ∈ t ∧ G.Reachable v₀ u then 1 else 0
    obtain ⟨s, hs, hvs⟩ := hex v₀
    obtain ⟨t, ht, hvt⟩ := hex v
    have hd := (T.isPseudoManifold_tetraComplex hM).star_connected e
      ((mem_edges_iff hX).2 ⟨he, hec⟩) d (fun F hF s hs t ht ↦ ?_) s hs t ht
    · simp only [d, if_pos (show ∃ u : SimplicialComplex.linkVertices T.complex e,
        u.1 ∈ s ∧ G.Reachable v₀ u from ⟨v₀, hvs, .refl v₀⟩)] at hd
      split_ifs at hd with h
      · obtain ⟨u, hu, hr⟩ := h
        exact hr.trans (hadj ht hu hvt)
      · exact absurd hd one_ne_zero
    · obtain ⟨hF, heF⟩ := Finset.mem_filter.1 hF
      obtain ⟨u, huF, hue⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (show e.card < F.card by rw [hec, ((mem_triangles_iff hX).1 hF).2]; norm_num)
      have hiff : ∀ r ∈ T.tetraComplex.tetsAt F,
          d r = if ∃ h, G.Reachable v₀ ⟨u, h⟩ then 1 else 0 := fun r hr ↦ by
        obtain ⟨hr, hFr⟩ := Finset.mem_filter.1 hr
        have hr' : r ∈ T.tetraComplex.tetsAt e := Finset.mem_filter.2 ⟨hr, heF.trans hFr⟩
        refine if_congr ⟨fun ⟨w, hw, hreach⟩ ↦ ⟨hmem hr' (hFr huF) hue,
          hreach.trans (hadj hr' hw (hFr huF))⟩, fun ⟨h, hreach⟩ ↦ ⟨⟨u, h⟩, hFr huF, hreach⟩⟩
          rfl rfl
      rw [hiff s hs, hiff t ht]
  · have hcard : (insert v.1 e).card = 3 := by rw [Finset.card_insert_of_notMem v.2.1, hec]
    rw [← T.ncard_linkVertices_triangle hM hb v.2.2 hcard,
      ← Set.ncard_image_of_injective _ Subtype.val_injective]
    congr 1
    ext w
    constructor
    · rintro ⟨w, ⟨hne, hw⟩, rfl⟩
      refine ⟨fun h ↦ ?_, ?_⟩
      · rcases Finset.mem_insert.1 h with h | h
        · exact hne (Subtype.ext h.symm)
        · exact w.2.1 h
      · rcases hw with hw | hw
        · rwa [Finset.insert_comm]
        · exact hw
    · rintro ⟨hw, hf⟩
      rw [Finset.mem_insert, not_or] at hw
      refine ⟨⟨w, hw.2, (T.complex.isRelLowerSet_faces hf).2
        (Finset.insert_subset_insert w (Finset.subset_insert _ _)) (Finset.insert_nonempty _ _)⟩,
        ⟨fun h ↦ hw.1 (congrArg Subtype.val h).symm, Or.inr hf⟩, rfl⟩

/-- A triangulation of an orientable three-manifold without boundary carries the structure of an
oriented singular manifold on the numbered vertices. -/
theorem exists_orientedSingularManifold (hor : IsOrientableManifold 3 M)
    (hb : manifoldBoundary 3 M = ∅) :
    ∃ S : OrientedSingularManifold (Fin T.numVertices),
      S.toAbstractSimplicialComplex = T.complex := by
  classical
  have hM := hor.1
  have hX := T.isPLManifoldSet_geometricComplex hM
  obtain ⟨ε, hε⟩ := T.exists_isOrientation_of_injective hor continuous_id Function.injective_id
  let K : OrderedSimplicialComplex (Fin T.numVertices) :=
    { toAbstractSimplicialComplex := T.complex
      rel := fun v w ↦ v < w ∧ {v, w} ∈ T.complex.faces
      mem_of_rel := fun h ↦ h.2
      rel_irrefl := fun v h ↦ lt_irrefl v h.1
      rel_trans := fun hs u hu v _ w hw huv hvw ↦ ⟨huv.1.trans hvw.1,
        (T.complex.isRelLowerSet_faces hs).2
          (Finset.insert_subset hu (Finset.singleton_subset_iff.2 hw)) (Finset.insert_nonempty _ _)⟩
      rel_or_rel := fun hs v hv w hw hne ↦ hne.lt_or_gt.imp
        (fun h ↦ ⟨h, (T.complex.isRelLowerSet_faces hs).2
          (Finset.insert_subset hv (Finset.singleton_subset_iff.2 hw))
          (Finset.insert_nonempty _ _)⟩)
        fun h ↦ ⟨h, (T.complex.isRelLowerSet_faces hs).2
          (Finset.insert_subset hw (Finset.singleton_subset_iff.2 hv))
          (Finset.insert_nonempty _ _)⟩ }
  have hmono : ∀ t : K.Simplex 3, StrictMono t.1 := fun t _ _ h ↦ (t.2.1 _ _ h).1
  have hcount : ∀ i : Fin 4,
      ∑ k : Fin 3, (if i.succAbove k < i then (1 : ZMod 2) else 0) = ((i : ℕ) : ZMod 2) := by
    decide
  have hface : ∀ (t : K.Simplex 3) (i : Fin 4),
      TetraComplex.faceSign t.vertices (t.face i).vertices = ((i : ℕ) : ZMod 2) := by
    intro t i
    have hd : t.vertices \ (t.face i).vertices = {t.1 i} := by
      rw [OrderedSimplicialComplex.Simplex.vertices_face,
        Finset.sdiff_erase (show t.1 i ∈ t.vertices from
          Finset.mem_image_of_mem _ (Finset.mem_univ i)), Finset.sdiff_self]
      rfl
    rw [TetraComplex.faceSign, hd, Finset.sum_singleton, ← hcount i]
    refine (Finset.sum_image fun a _ b _ h ↦ (t.face i).injective h).trans ?_
    exact Finset.sum_congr rfl fun k _ ↦ if_congr (hmono t).lt_iff_lt rfl rfl
  let u : ZMod 2 → ℤˣ := fun a ↦ if a = 0 then 1 else -1
  have hu : ∀ (a b : ZMod 2) (i j : Fin 4),
      a + ((i : ℕ) : ZMod 2) + (b + ((j : ℕ) : ZMod 2)) = 1 →
        u b * (-1) ^ (j : ℕ) = -(u a * (-1) ^ (i : ℕ)) := by
    decide
  refine ⟨{ toOrderedSimplicialComplex := K, isSingularManifold := T.isSingularManifold hM hb,
            sign := fun t ↦ u (ε t.vertices), sign_coherent := fun t t' i j hne he ↦ ?_ }, rfl⟩
  refine hu _ _ i j ?_
  rw [← hface t i, ← hface t' j, ← he]
  have hmem : ∀ (r : K.Simplex 3) (l : Fin 4), r.face l = t.face i →
      r.vertices ∈ T.tetraComplex.tetsAt (t.face i).vertices := fun r l h ↦ by
    refine Finset.mem_filter.2 ⟨T.mem_tets.2 ⟨r.2.2, r.card_vertices⟩, ?_⟩
    rw [← h, OrderedSimplicialComplex.Simplex.vertices_face]
    exact Finset.erase_subset _ _
  refine hε _ ((mem_triangles_iff hX).2 ⟨(t.face i).2.2, (t.face i).card_vertices⟩)
    _ (hmem t i rfl) _ (hmem t' j he.symm) fun h ↦ hne ?_
  exact OrderedSimplicialComplex.Simplex.eq_of_vertices_eq h

end Triangulation

end Canon
