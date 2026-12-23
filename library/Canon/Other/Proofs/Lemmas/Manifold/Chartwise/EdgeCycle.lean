import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.CyclicOrder
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.Polyhedral

/-!
# Edge links of a closed triangulated three-manifold

In a closed triangulated three-manifold every triangle is in two tetrahedra, the tetrahedra round
an edge form one cycle, and in a connected manifold any two tetrahedra are joined through
triangles.

## Main results

* `Canon.card_filter_topFaces_eq_two`: two tetrahedra at every triangle;
* `Canon.exists_edgeCycle`: the cycle round an edge;
* `Canon.reflTransGen_adjAround_empty`: connectedness through triangles.
-/

open Set Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {K : Geometry.SimplicialComplex ℝ E}

omit [DecidableEq E] in
/-- A closed triangulated three-manifold is piecewise linear and has no boundary. -/
theorem plBoundary_space_eq_empty (hK : K.faces.Finite)
    (hM : IsClosedTopologicalManifold 3 K.space) :
    IsPLManifoldSet 3 K.space ∧ ∀ x, x ∉ plBoundary 3 K.space := by
  have hX := isPLManifoldSet_of_isTopologicalManifoldWithBoundary hK
    hM.isTopologicalManifoldWithBoundary
  refine ⟨hX, fun x hx ↦ ?_⟩
  have := (mem_plBoundary_iff_mem_manifoldBoundary hX ⟨x, hx.1⟩).1 hx
  rw [manifoldBoundary, hM.interior_eq_univ] at this
  exact this (mem_univ _)

/-- Every triangle of a closed triangulated three-manifold lies in exactly two tetrahedra. -/
theorem card_filter_topFaces_eq_two (hK : K.faces.Finite)
    (hM : IsClosedTopologicalManifold 3 K.space) {r : Finset E} (hr : r ∈ K.faces)
    (hc : r.card = 3) : ((topFaces hK 3).filter (r ⊆ ·)).card = 2 := by
  obtain ⟨hX, hb⟩ := plBoundary_space_eq_empty hK hM
  obtain ⟨x, hx⟩ := openFace_nonempty (K.nonempty_of_mem_faces hr)
  obtain ⟨U, f, hf, hxU⟩ := hX x (openFace_subset_space hr hx)
  obtain ⟨h1, h2, h3⟩ := card_filter_topFaces hK hf hr hc hx hxU
  have : ((topFaces hK 3).filter (r ⊆ ·)).card ≠ 1 := fun h ↦ hb x (h3.1 h)
  omega

/-- In a connected triangulated three-manifold any two tetrahedra are joined through
triangles. -/
theorem reflTransGen_adjAround_empty (hK : K.faces.Finite)
    (hM : IsTopologicalManifoldWithBoundary 3 K.space) [PreconnectedSpace K.space]
    {a b : Finset E} (ha : a ∈ topFaces hK 3) (hb : b ∈ topFaces hK 3) :
    Relation.ReflTransGen (AdjAround K 3 ∅) a b := by
  classical
  have hat : ∀ {t u : Finset E} {x : E}, t ∈ topFaces hK 3 → u ∈ topFaces hK 3 →
      x ∈ convexHull ℝ (t : Set E) → x ∈ convexHull ℝ (u : Set E) →
      Relation.ReflTransGen (AdjAround K 3 ∅) t u := by
    intro t u x ht hu hxt hxu
    have htf := ((mem_topFaces hK).1 ht).1
    obtain ⟨s, hs, hxs⟩ := exists_face_mem_openFace K (K.convexHull_subset_space htf hxt)
    obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hs
    refine Relation.ReflTransGen.mono (fun p q hpq ↦ ?_) _ _ (reflTransGen_adjAround_vertex hK
      (isManifoldVertex_of_manifold hK hM)
      (K.down_closed hs (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)) ht
      (face_subset_of_mem hs htf hxs hxt hv) hu
      (face_subset_of_mem hs ((mem_topFaces hK).1 hu).1 hxs hxu hv))
    obtain ⟨⟨hp, -, hpc⟩, ⟨hq, -, hqc⟩, hc⟩ := hpq
    exact ⟨⟨hp, Finset.empty_subset _, hpc⟩, ⟨hq, Finset.empty_subset _, hqc⟩, hc⟩
  let A : Set (Finset E) :=
    {t | t ∈ topFaces hK 3 ∧ Relation.ReflTransGen (AdjAround K 3 ∅) a t}
  let B : Set (Finset E) :=
    {t | t ∈ topFaces hK 3 ∧ ¬ Relation.ReflTransGen (AdjAround K 3 ∅) a t}
  let part : Set (Finset E) → Set K.space := fun S ↦
    Subtype.val ⁻¹' ⋃ t ∈ S, convexHull ℝ (t : Set E)
  have hclosed : ∀ S : Set (Finset E), S ⊆ {t | t ∈ topFaces hK 3} → IsClosed (part S) := fun S hS ↦
    ((Set.Finite.subset (topFaces hK 3).finite_toSet hS).isClosed_biUnion fun t _ ↦
      t.finite_toSet.isClosed_convexHull ℝ).preimage continuous_subtype_val
  have hcompl : part A = (part B)ᶜ := by
    ext ⟨x, hx⟩
    simp only [part, mem_preimage, mem_iUnion₂, mem_compl_iff, exists_prop]
    refine ⟨fun ⟨t, ⟨ht, hat'⟩, hxt⟩ ⟨u, ⟨hu, hau⟩, hxu⟩ ↦ hau (hat'.trans (hat ht hu hxt hxu)),
      fun h ↦ ?_⟩
    obtain ⟨s, hs, hxs⟩ := exists_face_mem_openFace K hx
    obtain ⟨t, ht, hst⟩ := exists_topFace_superset_of_manifold hK hM hs
    have hxt : x ∈ convexHull ℝ (t : Set E) :=
      convexHull_mono (Finset.coe_subset.2 hst) (openFace_subset_convexHull s hxs)
    exact ⟨t, ⟨ht, by_contra fun hn ↦ h ⟨t, ⟨ht, hn⟩, hxt⟩⟩, hxt⟩
  have hopen : IsOpen (part A) := hcompl ▸ (hclosed B fun t ht ↦ ht.1).isOpen_compl
  have hpoint : ∀ {t}, t ∈ topFaces hK 3 →
      ∃ x : K.space, x.1 ∈ convexHull ℝ (t : Set E) := by
    intro t ht
    have htf := ((mem_topFaces hK).1 ht).1
    obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces htf
    exact ⟨⟨v, K.convexHull_subset_space htf (subset_convexHull ℝ _ hv)⟩, subset_convexHull ℝ _ hv⟩
  obtain ⟨xa, hxa⟩ := hpoint ha
  obtain ⟨xb, hxb⟩ := hpoint hb
  have huniv := IsClopen.eq_univ (s := part A) ⟨hclosed A fun t ht ↦ ht.1, hopen⟩
    ⟨xa, mem_iUnion₂.2 ⟨a, ⟨ha, Relation.ReflTransGen.refl⟩, hxa⟩⟩
  by_contra hn
  have hxA : xb ∈ part A := huniv ▸ mem_univ _
  rw [hcompl] at hxA
  exact hxA (mem_iUnion₂.2 ⟨b, ⟨hb, hn⟩, hxb⟩)

open TriangleSurface in
/-- The tetrahedra round an edge of a closed triangulated three-manifold form one cycle. -/
theorem exists_edgeCycle (hK : K.faces.Finite) (hM : IsClosedTopologicalManifold 3 K.space)
    {v w : E} (hvw : v ≠ w) (he : {v, w} ∈ K.faces) :
    ∃ n, 3 ≤ n ∧ ∃ _ : NeZero n, ∃ c : Fin n → E, Function.Injective c ∧
      (∀ i, c i ≠ v ∧ c i ≠ w) ∧
      (∀ t, t ∈ topFaces hK 3 ∧ {v, w} ⊆ t ↔ ∃ i, t = {v, w, c i, c (i + 1)}) ∧
      ∀ u, u ≠ v → u ≠ w → ({v, w, u} ∈ K.faces ↔ ∃ i, c i = u) := by
  have hMb := hM.isTopologicalManifoldWithBoundary
  set e : Finset E := {v, w}
  have hec : e.card = 2 := Finset.card_pair hvw
  set T := (topFaces hK 3).filter (e ⊆ ·)
  set Z := T.image (· \ e)
  have hT : ∀ {t}, t ∈ T → t ∈ topFaces hK 3 ∧ e ⊆ t := fun ht ↦ Finset.mem_filter.1 ht
  have hZ : ∀ {z}, z ∈ Z → z.card = 2 ∧ Disjoint z e ∧ e ∪ z ∈ T := by
    intro z hz
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hz
    refine ⟨?_, Finset.sdiff_disjoint, by rwa [Finset.union_sdiff_of_subset (hT ht).2]⟩
    rw [Finset.card_sdiff_of_subset (hT ht).2, ((mem_topFaces hK).1 (hT ht).1).2, hec]
  have hmemZ : ∀ {t}, t ∈ T → t \ e ∈ Z := fun ht ↦ Finset.mem_image_of_mem _ ht
  -- triangles on the edge are the vertices of the graph
  have hvert : ∀ u, u ∈ vertices Z ↔ u ∉ e ∧ insert u e ∈ K.faces := by
    intro u
    rw [mem_vertices]
    constructor
    · rintro ⟨z, hz, huz⟩
      obtain ⟨-, hdis, hzT⟩ := hZ hz
      exact ⟨Finset.disjoint_left.1 hdis huz, K.down_closed ((mem_topFaces hK).1 (hT hzT).1).1
        (Finset.insert_subset (Finset.mem_union_right _ huz) Finset.subset_union_left)
        (Finset.insert_nonempty u e)⟩
    · rintro ⟨hue, huf⟩
      obtain ⟨t, ht, hut⟩ := exists_topFace_superset_of_manifold hK hMb huf
      exact ⟨t \ e, hmemZ (Finset.mem_filter.2 ⟨ht, (Finset.subset_insert u e).trans hut⟩),
        Finset.mem_sdiff.2 ⟨hut (Finset.mem_insert_self u e), hue⟩⟩
  have hdeg : ∀ u ∈ vertices Z, (Z.filter (u ∈ ·)).card = 2 := by
    intro u hu
    obtain ⟨hue, huf⟩ := (hvert u).1 hu
    rw [← card_filter_topFaces_eq_two hK hM huf (by rw [Finset.card_insert_of_notMem hue, hec]),
      show (topFaces hK 3).filter (insert u e ⊆ ·) = T.filter (u ∈ ·) by
        ext t
        simp [T, Finset.insert_subset_iff, and_comm, and_left_comm]]
    refine Finset.card_bij' (fun z _ ↦ e ∪ z) (fun t _ ↦ t \ e) ?_ ?_ ?_ ?_
    · intro z hz
      obtain ⟨hz, huz⟩ := Finset.mem_filter.1 hz
      exact Finset.mem_filter.2 ⟨(hZ hz).2.2, Finset.mem_union_right _ huz⟩
    · intro t ht
      obtain ⟨ht, hut⟩ := Finset.mem_filter.1 ht
      exact Finset.mem_filter.2 ⟨hmemZ ht, Finset.mem_sdiff.2 ⟨hut, hue⟩⟩
    · exact fun z hz ↦ Finset.union_sdiff_cancel_left (hZ (Finset.mem_filter.1 hz).1).2.1.symm
    · exact fun t ht ↦ Finset.union_sdiff_of_subset (hT (Finset.mem_filter.1 ht).1).2
  obtain ⟨t₀, ht₀, het₀⟩ := exists_topFace_superset_of_manifold hK hMb he
  have ht₀' : t₀ ∈ T := Finset.mem_filter.2 ⟨ht₀, het₀⟩
  have hconn : ∀ a ∈ vertices Z, ∀ b ∈ vertices Z, Relation.ReflTransGen (EdgeLinked Z) a b := by
    intro a ha b hb
    obtain ⟨za, hza, haza⟩ := mem_vertices.1 ha
    obtain ⟨zb, hzb, hbzb⟩ := mem_vertices.1 hb
    have hwalk := reflTransGen_adjAround_edge hK hMb hvw he (hT (hZ hza).2.2).1
      (hT (hZ hza).2.2).2 (hT (hZ hzb).2.2).1 (hT (hZ hzb).2.2).2
    suffices h : ∀ t, Relation.ReflTransGen (AdjAround K 3 e) (e ∪ za) t → t ∈ T →
        ∀ x ∈ t \ e, Relation.ReflTransGen (EdgeLinked Z) a x from
      h _ hwalk (hZ hzb).2.2 b
        (Finset.mem_sdiff.2
          ⟨Finset.mem_union_right _ hbzb, Finset.disjoint_left.1 (hZ hzb).2.1 hbzb⟩)
    intro t h
    induction h with
    | refl =>
      intro ht x hx
      rw [Finset.union_sdiff_cancel_left (hZ hza).2.1.symm] at hx
      exact .single ⟨za, hza, haza, hx⟩
    | @tail p q _ hpq ih =>
      intro hq x hx
      obtain ⟨⟨hp, hep, hpc⟩, ⟨-, heq', -⟩, hc⟩ := hpq
      have hp' : p ∈ T := Finset.mem_filter.2 ⟨(mem_topFaces hK).2 ⟨hp, hpc⟩, hep⟩
      obtain ⟨y, hy⟩ := Finset.card_pos.1 (show 0 < ((p ∩ q) \ e).card by
        rw [Finset.card_sdiff_of_subset (Finset.subset_inter hep heq'), hc, hec]; norm_num)
      obtain ⟨hy, hye⟩ := Finset.mem_sdiff.1 hy
      obtain ⟨hyp, hyq⟩ := Finset.mem_inter.1 hy
      exact (ih hp' y (Finset.mem_sdiff.2 ⟨hyp, hye⟩)).tail
        ⟨q \ e, hmemZ hq, Finset.mem_sdiff.2 ⟨hyq, hye⟩, hx⟩
  obtain ⟨n, hn, hne, c, hcinj, hcZ, hcv⟩ :=
    exists_cyclic_order ⟨_, hmemZ ht₀'⟩ (fun z hz ↦ (hZ hz).1) hdeg hconn
  have hform : ∀ i, e ∪ {c i, c (i + 1)} = {v, w, c i, c (i + 1)} := fun i ↦ by
    ext x
    simp only [e, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  refine ⟨n, hn, hne, c, hcinj, fun i ↦ ?_, fun t ↦ ⟨fun ⟨ht, het⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩,
    fun u huv huw ↦ ?_⟩
  · simpa [e, not_or] using ((hvert _).1 ((hcv _).2 ⟨i, rfl⟩)).1
  · obtain ⟨i, hi⟩ := (hcZ _).1 (hmemZ (Finset.mem_filter.2 ⟨ht, het⟩))
    exact ⟨i, by rw [← hform, ← hi, Finset.union_sdiff_of_subset het]⟩
  · rw [hi, ← hform]
    exact hT (hZ ((hcZ _).2 ⟨i, rfl⟩)).2.2
  · have huvw : ({v, w, u} : Finset E) = insert u e := by
      ext x
      simp only [e, Finset.mem_insert, Finset.mem_singleton]
      tauto
    rw [huvw, ← hcv, hvert]
    simp [e, huv, huw]

end Canon
