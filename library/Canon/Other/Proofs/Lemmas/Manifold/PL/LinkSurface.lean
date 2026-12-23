import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Basic
import Canon.Other.Proofs.Lemmas.Manifold.PL.StarConnected

/-!
# Triangle surfaces in a polyhedral manifold

The triangles of a two-dimensional polyhedral manifold, and the triangles opposite a vertex in a
three-dimensional one, form surfaces in the combinatorial sense, with boundary where the manifold
has boundary.
-/

open Set Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {K : Geometry.SimplicialComplex ℝ E} {n : ℕ} [NeZero n] {U : Set E}
  {f : E → Fin n → ℝ} {x v : E} {s r : Finset E}

/-- The faces of a finite complex with one vertex more than the dimension `n`. -/
noncomputable def topFaces (hK : K.faces.Finite) (n : ℕ) : Finset (Finset E) :=
  hK.toFinset.filter fun t ↦ t.card = n + 1

omit [FiniteDimensional ℝ E] [DecidableEq E] [NeZero n] in
/-- Membership among the largest faces. -/
theorem mem_topFaces (hK : K.faces.Finite) {t : Finset E} :
    t ∈ topFaces hK n ↔ t ∈ K.faces ∧ t.card = n + 1 := by
  simp [topFaces]

omit [FiniteDimensional ℝ E] [NeZero n] in
/-- A largest face containing a face on `n` vertices adds one vertex to it. -/
theorem topFaces_eq_insert (hK : K.faces.Finite) {t : Finset E} (ht : t ∈ topFaces hK n)
    (hrt : r ⊆ t) (hcard : r.card = n) : ∃ w, w ∉ r ∧ t = insert w r := by
  obtain ⟨w, hw⟩ := Finset.card_eq_one.1 (show (t \ r).card = 1 by
    rw [Finset.card_sdiff_of_subset hrt, ((mem_topFaces hK).1 ht).2, hcard]; omega)
  refine ⟨w, fun h ↦ ?_, ?_⟩
  · exact (Finset.mem_sdiff.1 (hw.symm ▸ Finset.mem_singleton_self w)).2 h
  · rw [← Finset.union_sdiff_of_subset hrt, hw, Finset.union_comm, ← Finset.insert_eq]

/-- At a point with a chart a face on `n` vertices lies in one largest face, the point of it being
on the boundary, or in two, and then it is not. -/
theorem card_filter_topFaces (hK : K.faces.Finite) (hf : IsPLChartOn n K.space U f)
    (hr : r ∈ K.faces) (hcard : r.card = n) (hxr : x ∈ openFace r) (hxU : x ∈ U) :
    1 ≤ ((topFaces hK n).filter (r ⊆ ·)).card ∧ ((topFaces hK n).filter (r ⊆ ·)).card ≤ 2 ∧
      (((topFaces hK n).filter (r ⊆ ·)).card = 1 ↔ x ∈ plBoundary n K.space) := by
  have hmem : ∀ w ∉ r, insert w r ∈ K.faces → insert w r ∈ (topFaces hK n).filter (r ⊆ ·) :=
    fun w hw hwf ↦ Finset.mem_filter.2 ⟨(mem_topFaces hK).2
      ⟨hwf, by rw [Finset.card_insert_of_notMem hw, hcard]⟩, Finset.subset_insert w r⟩
  rcases exists_one_or_two_cofaces hK hf hxr hxU hr subset_rfl hcard with
    ⟨w, hw, hwf, hu⟩ | ⟨w₁, w₂, h₁, h₂, hne, hf₁, hf₂, hu⟩
  · have heq : (topFaces hK n).filter (r ⊆ ·) = {insert w r} := by
      refine Finset.eq_singleton_iff_unique_mem.2 ⟨hmem w hw hwf, fun t ht ↦ ?_⟩
      obtain ⟨ht, hrt⟩ := Finset.mem_filter.1 ht
      obtain ⟨v, hv, rfl⟩ := topFaces_eq_insert hK ht hrt hcard
      rw [hu v hv ((mem_topFaces hK).1 ht).1]
    rw [heq, Finset.card_singleton,
      mem_plBoundary_iff_exists_face hK hf hr hxr hxU]
    exact ⟨le_rfl, one_le_two, iff_of_true rfl ⟨r, hr, subset_rfl, hcard, w, hw, hwf, hu⟩⟩
  · have hne' : insert w₁ r ≠ insert w₂ r := fun he ↦ by
      have := he ▸ Finset.mem_insert_self w₁ r
      simp [hne, h₁] at this
    have heq : (topFaces hK n).filter (r ⊆ ·) = {insert w₁ r, insert w₂ r} := by
      refine Finset.Subset.antisymm (fun t ht ↦ ?_) ?_
      · obtain ⟨ht, hrt⟩ := Finset.mem_filter.1 ht
        obtain ⟨v, hv, rfl⟩ := topFaces_eq_insert hK ht hrt hcard
        rcases hu v hv ((mem_topFaces hK).1 ht).1 with rfl | rfl <;> simp
      · exact Finset.insert_subset_iff.2
          ⟨hmem w₁ h₁ hf₁, Finset.singleton_subset_iff.2 (hmem w₂ h₂ hf₂)⟩
    rw [heq, Finset.card_pair hne', hf.mem_plBoundary_iff ⟨openFace_subset_space hr hxr, hxU⟩]
    exact ⟨one_le_two, le_rfl, iff_of_false (by omega)
      (pos_and_eq_of_two_cofaces hf hr hcard hxr hxU h₁ h₂ hne hf₁ hf₂).1.ne'⟩

/-- The triangles opposite a vertex in a three-dimensional complex. -/
noncomputable def linkTriangles (hK : K.faces.Finite) (v : E) : Finset (Finset E) :=
  ((topFaces hK 3).filter (v ∈ ·)).image (·.erase v)

omit [FiniteDimensional ℝ E] in
/-- A set avoiding the vertex is a link triangle when with the vertex it is a tetrahedron. -/
theorem mem_linkTriangles (hK : K.faces.Finite) {q : Finset E} :
    q ∈ linkTriangles hK v ↔ v ∉ q ∧ insert v q ∈ K.faces ∧ q.card = 3 := by
  simp only [linkTriangles, Finset.mem_image, Finset.mem_filter, mem_topFaces]
  constructor
  · rintro ⟨t, ⟨⟨ht, htc⟩, hvt⟩, rfl⟩
    refine ⟨Finset.notMem_erase v t, by rwa [Finset.insert_erase hvt], ?_⟩
    rw [Finset.card_erase_of_mem hvt, htc]
  · rintro ⟨hv, hq, hqc⟩
    exact ⟨insert v q, ⟨⟨hq, by rw [Finset.card_insert_of_notMem hv, hqc]⟩,
      Finset.mem_insert_self v q⟩, Finset.erase_insert hv⟩

omit [FiniteDimensional ℝ E] in
/-- The degree of a link edge is the number of tetrahedra on it and the vertex. -/
theorem degree_linkTriangles (hK : K.faces.Finite) {e : Finset E} (hv : v ∉ e) :
    TriangleSurface.degree (linkTriangles hK v) e =
      ((topFaces hK 3).filter (insert v e ⊆ ·)).card := by
  rw [TriangleSurface.degree]
  refine Finset.card_bij' (fun q _ ↦ insert v q) (fun t _ ↦ t.erase v) ?_ ?_ ?_ ?_
  · intro q hq
    obtain ⟨hq, heq⟩ := Finset.mem_filter.1 hq
    obtain ⟨hvq, hqf, hqc⟩ := (mem_linkTriangles hK).1 hq
    exact Finset.mem_filter.2 ⟨(mem_topFaces hK).2
      ⟨hqf, by rw [Finset.card_insert_of_notMem hvq, hqc]⟩, Finset.insert_subset_insert v heq⟩
  · intro t ht
    obtain ⟨ht, hsub⟩ := Finset.mem_filter.1 ht
    obtain ⟨htf, htc⟩ := (mem_topFaces hK).1 ht
    have hvt := hsub (Finset.mem_insert_self v e)
    refine Finset.mem_filter.2 ⟨(mem_linkTriangles hK).2 ⟨Finset.notMem_erase v t,
      by rwa [Finset.insert_erase hvt], by rw [Finset.card_erase_of_mem hvt, htc]⟩, fun a ha ↦ ?_⟩
    exact Finset.mem_erase.2 ⟨fun h ↦ hv (h ▸ ha), hsub (Finset.mem_insert_of_mem ha)⟩
  · intro q hq
    exact Finset.erase_insert ((mem_linkTriangles hK).1 (Finset.mem_filter.1 hq).1).1
  · intro t ht
    exact Finset.insert_erase ((Finset.mem_filter.1 ht).2 (Finset.mem_insert_self v e))

omit [FiniteDimensional ℝ E] in
/-- Adjacent tetrahedra at a vertex give link triangles that share an edge. -/
theorem adj_linkTriangles (hK : K.faces.Finite) (hvs : v ∈ s) {a b : Finset E}
    (hab : AdjAround K 3 s a b) {P : Finset E → Prop}
    (hP : ∀ e, s.erase v ⊆ e → P e) :
    TriangleSurface.Adj (linkTriangles hK v) P (a.erase v) (b.erase v) := by
  obtain ⟨⟨ha, hsa, hac⟩, ⟨hb, hsb, hbc⟩, hc⟩ := hab
  have hmem : ∀ t, t ∈ K.faces → s ⊆ t → t.card = 3 + 1 → t.erase v ∈ linkTriangles hK v :=
    fun t ht hst htc ↦ (mem_linkTriangles hK).2 ⟨Finset.notMem_erase v t,
      by rwa [Finset.insert_erase (hst hvs)], by rw [Finset.card_erase_of_mem (hst hvs), htc]⟩
  have hv : v ∈ a ∩ b := Finset.mem_inter.2 ⟨hsa hvs, hsb hvs⟩
  refine ⟨hmem a ha hsa hac, hmem b hb hsb hbc, (a ∩ b).erase v, ?_,
    hP _ (Finset.erase_subset_erase v (Finset.subset_inter hsa hsb)),
    Finset.erase_subset_erase v Finset.inter_subset_left,
    Finset.erase_subset_erase v Finset.inter_subset_right⟩
  exact Finset.mem_biUnion.2 ⟨_, hmem a ha hsa hac, Finset.mem_powersetCard.2
    ⟨Finset.erase_subset_erase v Finset.inter_subset_left,
      by rw [Finset.card_erase_of_mem hv, hc]⟩⟩

section Link

variable {f : E → Fin 3 → ℝ}

/-- At a vertex with a chart the link is a connected surface. -/
theorem isSurface_linkTriangles (hK : K.faces.Finite) (hf : IsPLChartOn 3 K.space U f)
    (hv : {v} ∈ K.faces) (hvU : v ∈ U) :
    TriangleSurface.IsSurface (linkTriangles hK v) ∧
      TriangleSurface.IsConnected (linkTriangles hK v) := by
  have hvo : v ∈ openFace ({v} : Finset E) := by rw [openFace_singleton]; rfl
  have hpath : ∀ s ∈ K.faces, v ∈ s → ∀ (P : Finset E → Prop), (∀ e, s.erase v ⊆ e → P e) →
      ∀ q ∈ linkTriangles hK v, s.erase v ⊆ q → ∀ q' ∈ linkTriangles hK v, s.erase v ⊆ q' →
        Relation.ReflTransGen (TriangleSurface.Adj (linkTriangles hK v) P) q q' := by
    intro s hs hvs P hP q hq hsq q' hq' hsq'
    obtain ⟨y, hys, hyU⟩ := exists_mem_openFace_inter
      (subset_convexHull ℝ (s : Set E) hvs) hf.isOpen hvU
    obtain ⟨hvq, hqf, hqc⟩ := (mem_linkTriangles hK).1 hq
    obtain ⟨hvq', hqf', hqc'⟩ := (mem_linkTriangles hK).1 hq'
    have hsub : ∀ q, s.erase v ⊆ q → s ⊆ insert v q := fun q h ↦ by
      rw [← Finset.insert_erase hvs]
      exact Finset.insert_subset_insert v h
    have := Relation.ReflTransGen.lift (r := AdjAround K 3 s)
      (p := TriangleSurface.Adj (linkTriangles hK v) P) (·.erase v)
      (fun a b hab ↦ adj_linkTriangles hK hvs hab hP) _ _
      (reflTransGen_adjAround hK hf hs hys hyU hqf (hsub q hsq)
        (by rw [Finset.card_insert_of_notMem hvq, hqc]) hqf' (hsub q' hsq')
        (by rw [Finset.card_insert_of_notMem hvq', hqc']))
    simpa [Function.onFun, Finset.erase_insert hvq, Finset.erase_insert hvq'] using this
  refine ⟨⟨fun q hq ↦ ((mem_linkTriangles hK).1 hq).2.2, fun e he ↦ ?_, fun u q hq huq q' hq' huq' ↦
    ?_⟩, ?_, fun q hq q' hq' ↦ hpath {v} hv (Finset.mem_singleton_self v) _ (fun _ _ ↦ trivial)
      q hq (by simp) q' hq' (by simp)⟩
  · obtain ⟨q, hq, he'⟩ := Finset.mem_biUnion.1 he
    obtain ⟨heq, hec⟩ := Finset.mem_powersetCard.1 he'
    obtain ⟨hvq, hqf, -⟩ := (mem_linkTriangles hK).1 hq
    have hve : v ∉ e := fun h ↦ hvq (heq h)
    have hr : insert v e ∈ K.faces :=
      K.down_closed hqf (Finset.insert_subset_insert v heq) (Finset.insert_nonempty v e)
    obtain ⟨y, hyr, hyU⟩ := exists_mem_openFace_inter
      (subset_convexHull ℝ _ (Finset.mem_insert_self v e)) hf.isOpen hvU
    rw [degree_linkTriangles hK hve]
    exact (card_filter_topFaces hK hf hr
      (by rw [Finset.card_insert_of_notMem hve, hec]) hyr hyU).2.1
  · obtain ⟨hvq, hqf, -⟩ := (mem_linkTriangles hK).1 hq
    have hsub : ({v, u} : Finset E).erase v ⊆ {u} := by
      intro a
      simp
    exact hpath {v, u} (K.down_closed hqf (Finset.insert_subset_insert v
      (Finset.singleton_subset_iff.2 huq)) (Finset.insert_nonempty v _))
      (Finset.mem_insert_self v _) (u ∈ ·)
      (fun e he ↦ he (Finset.mem_erase.2 ⟨fun h ↦ hvq (h ▸ huq), by simp⟩))
      q hq (hsub.trans (Finset.singleton_subset_iff.2 huq))
      q' hq' (hsub.trans (Finset.singleton_subset_iff.2 huq'))
  · obtain ⟨t, ht, hvt⟩ := exists_facet_superset hK hv
    refine ⟨t.erase v, (mem_linkTriangles hK).2 ⟨Finset.notMem_erase v t, ?_, ?_⟩⟩
    · rw [Finset.insert_erase (hvt (Finset.mem_singleton_self v))]
      exact ht.1
    · rw [Finset.card_erase_of_mem (hvt (Finset.mem_singleton_self v)),
        card_facet hK hf hvo hvU ht hvt]

/-- The link of a vertex with a chart has a boundary exactly when the vertex is on the boundary. -/
theorem boundary_linkTriangles_nonempty (hK : K.faces.Finite) (hf : IsPLChartOn 3 K.space U f)
    (hv : {v} ∈ K.faces) (hvU : v ∈ U) :
    (TriangleSurface.boundary (linkTriangles hK v)).Nonempty ↔ v ∈ plBoundary 3 K.space := by
  have hvo : v ∈ openFace ({v} : Finset E) := by rw [openFace_singleton]; rfl
  rw [mem_plBoundary_iff_exists_face hK hf hv hvo hvU]
  constructor
  · rintro ⟨e, he⟩
    obtain ⟨he, hdeg⟩ := Finset.mem_filter.1 he
    obtain ⟨q, hq, he'⟩ := Finset.mem_biUnion.1 he
    obtain ⟨heq, hec⟩ := Finset.mem_powersetCard.1 he'
    obtain ⟨hvq, hqf, -⟩ := (mem_linkTriangles hK).1 hq
    have hve : v ∉ e := fun h ↦ hvq (heq h)
    rw [degree_linkTriangles hK hve, Finset.card_eq_one] at hdeg
    obtain ⟨t, ht⟩ := hdeg
    obtain ⟨ht', hsub⟩ := Finset.mem_filter.1 (ht.symm ▸ Finset.mem_singleton_self t :
      t ∈ (topFaces hK 3).filter (insert v e ⊆ ·))
    have hc : (insert v e).card = 3 := by rw [Finset.card_insert_of_notMem hve, hec]
    obtain ⟨w, hw, rfl⟩ := topFaces_eq_insert hK ht' hsub hc
    refine ⟨insert v e, K.down_closed hqf (Finset.insert_subset_insert v heq)
      (Finset.insert_nonempty v e), by simp, hc, w, hw, ((mem_topFaces hK).1 ht').1,
      fun u hu huf ↦ ?_⟩
    have hmem : insert u (insert v e) ∈ (topFaces hK 3).filter (insert v e ⊆ ·) :=
      Finset.mem_filter.2 ⟨(mem_topFaces hK).2 ⟨huf, by rw [Finset.card_insert_of_notMem hu, hc]⟩,
        Finset.subset_insert _ _⟩
    rw [ht, Finset.mem_singleton] at hmem
    exact ((Finset.mem_insert.1 (hmem ▸ Finset.mem_insert_self u _)).resolve_right hu)
  · rintro ⟨r, hr, hvr, hrc, w, hw, hwf, huniq⟩
    rw [Finset.singleton_subset_iff] at hvr
    have hdeg : TriangleSurface.degree (linkTriangles hK v) (r.erase v) = 1 := by
      rw [degree_linkTriangles hK (Finset.notMem_erase v r), Finset.insert_erase hvr,
        Finset.card_eq_one]
      refine ⟨insert w r, Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_filter.2
        ⟨(mem_topFaces hK).2 ⟨hwf, by rw [Finset.card_insert_of_notMem hw, hrc]⟩,
          Finset.subset_insert w r⟩, fun t ht ↦ ?_⟩⟩
      obtain ⟨ht, hrt⟩ := Finset.mem_filter.1 ht
      obtain ⟨u, hu, rfl⟩ := topFaces_eq_insert hK ht hrt hrc
      rw [huniq u hu ((mem_topFaces hK).1 ht).1]
    refine ⟨r.erase v, Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨(insert w r).erase v,
      (mem_linkTriangles hK).2 ⟨Finset.notMem_erase _ _,
        by rwa [Finset.insert_erase (Finset.mem_insert_of_mem hvr)], ?_⟩,
      Finset.mem_powersetCard.2 ⟨Finset.erase_subset_erase v (Finset.subset_insert w r), ?_⟩⟩,
      hdeg⟩⟩
    · rw [Finset.card_erase_of_mem (Finset.mem_insert_of_mem hvr),
        Finset.card_insert_of_notMem hw, hrc]
    · rw [Finset.card_erase_of_mem hvr, hrc]

end Link

/-- The triangles of a two-dimensional polyhedral manifold form a surface. -/
theorem isSurface_topFaces (hK : K.faces.Finite) (hX : IsPLManifoldSet 2 K.space) :
    TriangleSurface.IsSurface (topFaces hK 2) := by
  refine ⟨fun t ht ↦ ((mem_topFaces hK).1 ht).2, fun e he ↦ ?_, fun v a ha hva b hb hvb ↦ ?_⟩
  · obtain ⟨t, ht, he'⟩ := Finset.mem_biUnion.1 he
    obtain ⟨het, hec⟩ := Finset.mem_powersetCard.1 he'
    have hef : e ∈ K.faces :=
      K.down_closed ((mem_topFaces hK).1 ht).1 het (Finset.card_pos.1 (by omega))
    obtain ⟨y, hy⟩ := openFace_nonempty (Finset.card_pos.1 (by omega : 0 < e.card))
    obtain ⟨U, f, hf, hyU⟩ := hX y (openFace_subset_space hef hy)
    exact (card_filter_topFaces hK hf hef hec hy hyU).2.1
  · obtain ⟨ha', hac⟩ := (mem_topFaces hK).1 ha
    obtain ⟨hb', hbc⟩ := (mem_topFaces hK).1 hb
    have hv : {v} ∈ K.faces :=
      K.down_closed ha' (Finset.singleton_subset_iff.2 hva) (Finset.singleton_nonempty v)
    have hvo : v ∈ openFace ({v} : Finset E) := by rw [openFace_singleton]; rfl
    obtain ⟨U, f, hf, hvU⟩ := hX v (openFace_subset_space hv hvo)
    refine Relation.ReflTransGen.mono (fun p q hpq ↦ ?_) _ _
      (reflTransGen_adjAround hK hf hv hvo hvU ha' (Finset.singleton_subset_iff.2 hva) hac
        hb' (Finset.singleton_subset_iff.2 hvb) hbc)
    obtain ⟨⟨hp, hvp, hpc⟩, ⟨hq, hvq, hqc⟩, hc⟩ := hpq
    exact ⟨(mem_topFaces hK).2 ⟨hp, hpc⟩, (mem_topFaces hK).2 ⟨hq, hqc⟩, p ∩ q,
      Finset.mem_biUnion.2 ⟨p, (mem_topFaces hK).2 ⟨hp, hpc⟩,
        Finset.mem_powersetCard.2 ⟨Finset.inter_subset_left, hc⟩⟩,
      Finset.mem_inter.2 ⟨hvp (Finset.mem_singleton_self v), hvq (Finset.mem_singleton_self v)⟩,
      Finset.inter_subset_left, Finset.inter_subset_right⟩

end Canon
