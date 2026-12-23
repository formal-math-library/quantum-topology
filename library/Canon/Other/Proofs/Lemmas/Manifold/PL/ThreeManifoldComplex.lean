import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Tetrahedra
import Canon.Other.Proofs.Lemmas.Manifold.PL.EulerStar
import Canon.Other.Proofs.Lemmas.Manifold.PL.LinkSurface

/-!
# The tetrahedra of a three-dimensional polyhedral manifold

The tetrahedra of a finite complex whose space is a three-manifold have the combinatorial local
structure of one: their simplices are all the faces, and a face lies on the boundary exactly when
it is inside a triangle of a single tetrahedron.
-/

open Set Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {K : Geometry.SimplicialComplex ℝ E} {U : Set E} {f : E → Fin 3 → ℝ}
  {s : Finset E} {x : E}

omit [DecidableEq E] in
/-- Every face of a three-manifold complex lies in a tetrahedron. -/
theorem exists_topFace_superset (hK : K.faces.Finite) (hX : IsPLManifoldSet 3 K.space)
    (hs : s ∈ K.faces) : ∃ q ∈ topFaces hK 3, s ⊆ q := by
  obtain ⟨x, hx⟩ := openFace_nonempty (K.nonempty_of_mem_faces hs)
  obtain ⟨U, f, hf, hxU⟩ := hX x (openFace_subset_space hs hx)
  obtain ⟨q, hq, hsq⟩ := exists_facet_superset hK hs
  exact ⟨q, (mem_topFaces hK).2 ⟨hq.1, card_facet hK hf hx hxU hq hsq⟩, hsq⟩

/-- The simplices of the tetrahedra of a three-manifold complex are all its faces. -/
theorem simplices_topFaces (hK : K.faces.Finite) (hX : IsPLManifoldSet 3 K.space) :
    TriangleSurface.simplices (topFaces hK 3) = hK.toFinset := by
  ext s
  rw [TriangleSurface.mem_simplices, hK.mem_toFinset]
  constructor
  · rintro ⟨hne, q, hq, hsq⟩
    exact K.down_closed ((mem_topFaces hK).1 hq).1 hsq hne
  · exact fun hs ↦ ⟨K.nonempty_of_mem_faces hs, exists_topFace_superset hK hX hs⟩

/-- A point with a chart is on the boundary exactly when its face is inside a triangle of a single
tetrahedron. -/
theorem mem_plBoundary_iff_isBoundaryFace (hK : K.faces.Finite) (hf : IsPLChartOn 3 K.space U f)
    (hs : s ∈ K.faces) (hxs : x ∈ openFace s) (hxU : x ∈ U) :
    x ∈ plBoundary 3 K.space ↔ TriangleSurface.IsBoundaryFace (topFaces hK 3) s := by
  rw [mem_plBoundary_iff_exists_face hK hf hs hxs hxU]
  constructor
  · rintro ⟨t, ht, hst, hc, w, hw, hwf, huniq⟩
    refine ⟨t, hc, hst, Finset.card_eq_one.2 ⟨insert w t, Finset.eq_singleton_iff_unique_mem.2
      ⟨Finset.mem_filter.2 ⟨(mem_topFaces hK).2
        ⟨hwf, by rw [Finset.card_insert_of_notMem hw, hc]⟩, Finset.subset_insert w t⟩,
        fun q hq ↦ ?_⟩⟩⟩
    obtain ⟨hq, htq⟩ := Finset.mem_filter.1 hq
    obtain ⟨u, hu, rfl⟩ := topFaces_eq_insert hK hq htq hc
    rw [huniq u hu ((mem_topFaces hK).1 hq).1]
  · rintro ⟨t, hc, hst, hd⟩
    obtain ⟨q, hq⟩ := Finset.card_eq_one.1 hd
    obtain ⟨hq', htq⟩ := Finset.mem_filter.1 (hq.symm ▸ Finset.mem_singleton_self q :
      q ∈ (topFaces hK 3).filter (t ⊆ ·))
    obtain ⟨w, hw, rfl⟩ := topFaces_eq_insert hK hq' htq hc
    refine ⟨t, K.down_closed ((mem_topFaces hK).1 hq').1 htq (Finset.card_pos.1 (by omega)), hst,
      hc, w, hw, ((mem_topFaces hK).1 hq').1, fun u hu huf ↦ ?_⟩
    have hmem : insert u t ∈ (topFaces hK 3).filter (t ⊆ ·) := Finset.mem_filter.2
      ⟨(mem_topFaces hK).2 ⟨huf, by rw [Finset.card_insert_of_notMem hu, hc]⟩,
        Finset.subset_insert _ _⟩
    rw [hq, Finset.mem_singleton] at hmem
    exact (Finset.mem_insert.1 (hmem ▸ Finset.mem_insert_self u t)).resolve_right hu

/-- The tetrahedra of a three-manifold complex form a three-manifold combinatorially. -/
theorem isThreeManifoldComplex_topFaces (hK : K.faces.Finite) (hX : IsPLManifoldSet 3 K.space) :
    TriangleSurface.IsThreeManifoldComplex (topFaces hK 3) := by
  classical
  have hchart : ∀ c ∈ K.faces, ∃ y, y ∈ openFace c ∧
      ∃ U f, IsPLChartOn 3 K.space U f ∧ y ∈ U := fun c hc ↦ by
    obtain ⟨y, hy⟩ := openFace_nonempty (K.nonempty_of_mem_faces hc)
    exact ⟨y, hy, hX y (openFace_subset_space hc hy)⟩
  refine ⟨fun q hq ↦ ((mem_topFaces hK).1 hq).2, fun u hu ↦ ?_,
    fun c hc _ q hq hcq q' hq' hcq' ↦ ?_,
    fun c hc _ hb ↦ ?_, fun c hc _ hb ↦ ?_⟩
  · by_cases hd : TriangleSurface.degree (topFaces hK 3) u = 0
    · omega
    obtain ⟨q, hq⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hd)
    obtain ⟨hq, huq⟩ := Finset.mem_filter.1 hq
    have huf := K.down_closed ((mem_topFaces hK).1 hq).1 huq (Finset.card_pos.1 (by omega))
    obtain ⟨y, hy, U, f, hf, hyU⟩ := hchart u huf
    exact (card_filter_topFaces hK hf huf hu hy hyU).2.1
  · have hcf := K.down_closed ((mem_topFaces hK).1 hq).1 hcq hc
    obtain ⟨y, hy, U, f, hf, hyU⟩ := hchart c hcf
    refine Relation.ReflTransGen.mono (fun a b hab ↦ ?_) _ _
      (reflTransGen_adjAround hK hf hcf hy hyU ((mem_topFaces hK).1 hq).1 hcq
        ((mem_topFaces hK).1 hq).2 ((mem_topFaces hK).1 hq').1 hcq' ((mem_topFaces hK).1 hq').2)
    obtain ⟨⟨ha, hca, hac⟩, ⟨hb, hcb, hbc⟩, hab⟩ := hab
    exact ⟨(mem_topFaces hK).2 ⟨ha, hac⟩, (mem_topFaces hK).2 ⟨hb, hbc⟩, a ∩ b, hab,
      Finset.subset_inter hca hcb, Finset.inter_subset_left, Finset.inter_subset_right⟩
  all_goals
    rw [simplices_topFaces hK hX, hK.mem_toFinset] at hc
    obtain ⟨y, hy, U, f, hf, hyU⟩ := hchart c hc
    have hsum := euler_star_eq hK hf hc hy hyU
    rw [← mem_plBoundary_iff_isBoundaryFace hK hf hc hy hyU] at hb
    have hcount : TriangleSurface.starCount (topFaces hK 3) c =
        -∑ t ∈ hK.toFinset.filter (c ⊆ ·), (-1 : ℤ) ^ (t.card - 1) := by
      rw [TriangleSurface.starCount, TriangleSurface.alternatingCount, simplices_topFaces hK hX,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      obtain ⟨k, hk⟩ : ∃ k, t.card = k + 1 := ⟨t.card - 1, by
        have := (K.nonempty_of_mem_faces
          (hK.mem_toFinset.1 (Finset.mem_filter.1 ht).1)).card_pos
        omega⟩
      simp [hk, pow_succ]
  · rw [hcount, hsum, if_pos hb, neg_zero]
  · rw [hcount, hsum, if_neg hb]
    norm_num

end Canon
