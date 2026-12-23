import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Components
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Regions
import Canon.Other.Proofs.Lemmas.Manifold.PL.CellUnion
import Canon.Other.Proofs.Lemmas.Manifold.PL.DiscBall

/-!
# A side of a circle in a closed surface of the boundary

A connected closed surface in the boundary of a polyhedral 3-manifold is the union of two parts
which meet in a connected graph without Euler characteristic, each dense there from its side. Then
each part has Euler characteristic at most one, and is a disc when it has one.
-/

open Set Topology Geometry

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : SimplicialComplex ℝ E}
  {A D : Set E}

/-- The count of the faces of a union of cells without triangles is that of its vertices less that
of its edges. -/
theorem cellEulerSum_eq_card_sub (hK : K.faces.Finite) {V G : Finset (Finset E)}
    (hV : ∀ s, s ∈ V ↔ s ∈ K.faces ∧ convexHull ℝ (s : Set E) ⊆ A ∧ s.card = 1)
    (hG : ∀ s, s ∈ G ↔ s ∈ K.faces ∧ convexHull ℝ (s : Set E) ⊆ A ∧ s.card = 2)
    (hA : ∀ s ∈ K.faces, convexHull ℝ (s : Set E) ⊆ A → s.card ≤ 2) :
    cellEulerSum hK A = V.card - G.card := by
  classical
  have hdis : Disjoint V G := Finset.disjoint_left.2 fun s h h' ↦ by
    have := ((hV s).1 h).2.2
    have := ((hG s).1 h').2.2
    omega
  have hset : hK.toFinset.filter (fun s : Finset E ↦ convexHull ℝ (s : Set E) ⊆ A) = V ∪ G := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_union, hV, hG, Set.Finite.mem_toFinset]
    refine ⟨fun h ↦ ?_, fun h ↦ h.elim (fun h ↦ ⟨h.1, h.2.1⟩) fun h ↦ ⟨h.1, h.2.1⟩⟩
    have := hA s h.1 h.2
    have := (K.nonempty_of_mem_faces h.1).card_pos
    rcases (by omega : s.card = 1 ∨ s.card = 2) with h' | h'
    · exact .inl ⟨h.1, h.2, h'⟩
    · exact .inr ⟨h.1, h.2, h'⟩
  have h1 : ∑ s ∈ V, (-1 : ℤ) ^ (s.card - 1) = ∑ _s ∈ V, (1 : ℤ) :=
    Finset.sum_congr rfl fun s hs ↦ by rw [((hV s).1 hs).2.2]; rfl
  have h2 : ∑ s ∈ G, (-1 : ℤ) ^ (s.card - 1) = ∑ _s ∈ G, (-1 : ℤ) :=
    Finset.sum_congr rfl fun s hs ↦ by rw [((hG s).1 hs).2.2]; rfl
  rw [cellEulerSum, hset, Finset.sum_union hdis, h1, h2]
  simp [sub_eq_add_neg]

variable [FiniteDimensional ℝ E]

open TriangleSurface in
/-- A part of a closed surface in the boundary, cut off along a connected graph of Euler
characteristic zero which is dense from both sides, has Euler characteristic at most one and is a
disc if it has one. -/
theorem cappedSide_spec (hK : K.faces.Finite) (hX : IsPLManifoldSet 3 K.space)
    (hA : IsCellUnion K A) (hD : IsCellUnion K D) (hC : A ∪ D ⊆ plBoundary 3 K.space)
    (hCo : ∃ U, IsOpen U ∧ A ∪ D = U ∩ plBoundary 3 K.space) (hconn : IsPreconnected (A ∪ D))
    (hR : _root_.IsConnected (A ∩ D)) (hR0 : cellEulerSum hK (A ∩ D) = 0)
    (hno : ∀ t ∈ K.faces, t.card = 3 → ¬ convexHull ℝ (t : Set E) ⊆ A ∩ D)
    (hAcl : A ∩ D ⊆ closure (A \ D)) (hDcl : A ∩ D ⊆ closure (D \ A)) :
    cellEulerSum hK A ≤ 1 ∧
      (cellEulerSum hK A = 1 → ∃ j, IsPiecewiseAffineBijOn j (plBall 2) A) := by
  classical
  obtain ⟨hS₀, hS₀b⟩ := isSurface_boundaryTriangles (isThreeManifoldComplex_topFaces hK hX)
    (hasVertexLinks_topFaces hK hX)
  set S := (boundaryTriangles (topFaces hK 3)).filter
    fun t : Finset E ↦ convexHull ℝ (t : Set E) ⊆ A ∪ D with hSdef
  set T := S.filter fun t : Finset E ↦ convexHull ℝ (t : Set E) ⊆ A with hTdef
  have hCcell : IsCellUnion K (A ∪ D) := hA.union hD
  have hSK : ∀ t ∈ S, t ∈ K.faces ∧ t.card = 3 := fun t ht ↦
    let h := (mem_boundaryTriangles_topFaces hK).1 (Finset.mem_filter.1 ht).1
    ⟨h.1, h.2.1⟩
  have hTS : T ⊆ S := Finset.filter_subset _ _
  have hTA : ∀ t ∈ T, convexHull ℝ (t : Set E) ⊆ A := fun t ht ↦ (Finset.mem_filter.1 ht).2
  -- the triangles in the surface form a closed surface
  have hsat : IsSaturated (boundaryTriangles (topFaces hK 3)) S := by
    refine ⟨Finset.filter_subset _ _, fun t ht v hvt hv ↦ Finset.mem_filter.2 ⟨ht, ?_⟩⟩
    obtain ⟨u, hu, hvu⟩ := mem_vertices.1 hv
    have hvC : v ∈ A ∪ D := (Finset.mem_filter.1 hu).2 (subset_convexHull ℝ _ hvu)
    obtain ⟨U, hU, hUeq⟩ := hCo
    intro z hz
    by_contra hn
    have hsub := convexHull_subset_plBoundary hK hX ht
    obtain ⟨w, hw, hwU, hwn⟩ := (convex_convexHull ℝ _).isPreconnected U (A ∪ D)ᶜ hU
      (hCcell.isCompact hK).isClosed.isOpen_compl
      (fun w _ ↦ (em (w ∈ A ∪ D)).imp (fun h ↦ (hUeq.subset h).1) id)
      ⟨v, subset_convexHull ℝ _ hvt, (hUeq.subset hvC).1⟩ ⟨z, hz, hn⟩
    exact hwn (hUeq.superset ⟨hwU, hsub hw⟩)
  have hS : IsSurface S := hsat.isSurface hS₀
  have hSb : boundary S = ∅ := Finset.eq_empty_of_forall_notMem fun e he ↦ by
    simpa [hS₀b] using ((hsat.mem_boundary_iff).1 he).1
  have hdeg : ∀ e ∈ edges S, degree S e = 2 := fun e he ↦
    degree_eq_two hS.degree_le (Finset.mem_sdiff.2 ⟨he, by simp [hSb]⟩)
  have hside : ∀ t ∈ S, t ∈ T ∨ convexHull ℝ (t : Set E) ⊆ D := by
    intro t ht
    obtain ⟨y, hy⟩ := openFace_nonempty (K.nonempty_of_mem_faces (hSK t ht).1)
    rcases (Finset.mem_filter.1 ht).2 (openFace_subset_convexHull t hy) with h | h
    · exact .inl (Finset.mem_filter.2 ⟨ht, hA.convexHull_subset t (hSK t ht).1 ⟨y, hy, h⟩⟩)
    · exact .inr (hD.convexHull_subset t (hSK t ht).1 ⟨y, hy, h⟩)
  have hboth : ∀ t ∈ T, ¬ convexHull ℝ (t : Set E) ⊆ D := fun t ht h ↦
    hno t (hSK t (hTS ht)).1 (hSK t (hTS ht)).2 (subset_inter (hTA t ht) h)
  -- the triangles cover the two parts
  have hTc : IsClosed (⋃ t ∈ T, convexHull ℝ (t : Set E)) :=
    isClosed_biUnion_finset fun t _ ↦ t.finite_toSet.isClosed_convexHull ℝ
  have hSDc : IsClosed (⋃ t ∈ S \ T, convexHull ℝ (t : Set E)) :=
    isClosed_biUnion_finset fun t _ ↦ t.finite_toSet.isClosed_convexHull ℝ
  have hcover : ∀ y ∈ A ∪ D, ∃ t ∈ S, y ∈ convexHull ℝ (t : Set E) := by
    intro y hy
    obtain ⟨s, hs, hys⟩ := exists_face_mem_openFace K (hCcell.subset hy)
    obtain ⟨t, ht, hst⟩ := exists_boundaryTriangle_superset hK hX hs hys (hC hy)
    have hyt := convexHull_mono (Finset.coe_subset.2 hst) (openFace_subset_convexHull s hys)
    obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hs
    have hvC := hCcell.convexHull_subset s hs ⟨y, hys, hy⟩ (subset_convexHull ℝ _ hv)
    obtain ⟨U, hU, hUeq⟩ := hCo
    refine ⟨t, Finset.mem_filter.2 ⟨ht, fun z hz ↦ by_contra fun hn ↦ ?_⟩, hyt⟩
    obtain ⟨w, hw, hwU, hwn⟩ := (convex_convexHull ℝ _).isPreconnected U (A ∪ D)ᶜ hU
      (hCcell.isCompact hK).isClosed.isOpen_compl
      (fun w _ ↦ (em (w ∈ A ∪ D)).imp (fun h ↦ (hUeq.subset h).1) id)
      ⟨v, subset_convexHull ℝ _ (hst hv), (hUeq.subset hvC).1⟩ ⟨z, hz, hn⟩
    exact hwn (hUeq.superset ⟨hwU, convexHull_subset_plBoundary hK hX ht hw⟩)
  have hAcov : A ⊆ ⋃ t ∈ T, convexHull ℝ (t : Set E) := by
    have h : A \ D ⊆ ⋃ t ∈ T, convexHull ℝ (t : Set E) := fun y hy ↦ by
      obtain ⟨t, ht, hyt⟩ := hcover y (.inl hy.1)
      exact mem_iUnion₂.2 ⟨t, (hside t ht).resolve_right fun h ↦ hy.2 (h hyt), hyt⟩
    intro y hy
    by_cases hyD : y ∈ D
    · exact closure_minimal h hTc (hAcl ⟨hy, hyD⟩)
    · exact h ⟨hy, hyD⟩
  have hRcov : A ∩ D ⊆ ⋃ t ∈ S \ T, convexHull ℝ (t : Set E) := by
    refine fun y hy ↦ closure_minimal (fun z hz ↦ ?_) hSDc (hDcl hy)
    obtain ⟨t, ht, hzt⟩ := hcover z (.inr hz.1)
    exact mem_iUnion₂.2 ⟨t, Finset.mem_sdiff.2 ⟨ht, fun h ↦ hz.2 (hTA t h hzt)⟩, hzt⟩
  -- the graph
  set V := hK.toFinset.filter
    fun s : Finset E ↦ convexHull ℝ (s : Set E) ⊆ A ∩ D ∧ s.card = 1 with hVdef
  set G := hK.toFinset.filter
    fun s : Finset E ↦ convexHull ℝ (s : Set E) ⊆ A ∩ D ∧ s.card = 2 with hGdef
  have hVG : (V.card : ℤ) = G.card := by
    have := cellEulerSum_eq_card_sub (A := A ∩ D) hK (V := V) (G := G) (by simp [hVdef])
      (by simp [hGdef]) fun s hs hsR ↦ by
        by_contra! h
        obtain ⟨u, hu, hu3⟩ := Finset.exists_subset_card_eq (show 3 ≤ s.card by omega)
        exact hno u (K.down_closed hs hu (Finset.card_pos.1 (by omega))) hu3
          ((convexHull_mono (Finset.coe_subset.2 hu)).trans hsR)
    omega
  have hedgeG : ∀ e ∈ boundary T, e ∈ G := by
    intro e he
    obtain ⟨heT, hd⟩ := TriangleSurface.mem_boundary.1 he
    obtain ⟨hec, t, ht, het⟩ := mem_edges.1 heT
    have heK := K.down_closed (hSK t (hTS ht)).1 het (Finset.card_pos.1 (by omega))
    refine Finset.mem_filter.2 ⟨hK.mem_toFinset.2 heK, subset_inter
      ((convexHull_mono (Finset.coe_subset.2 het)).trans (hTA t ht)) ?_, hec⟩
    obtain ⟨u, hu, hu'⟩ : ∃ u ∈ S.filter (e ⊆ ·), u ∉ T.filter (e ⊆ ·) := by
      by_contra! h
      have h2 := Finset.card_le_card h
      have hd1 : (T.filter (e ⊆ ·)).card = 1 := hd
      have hd2 : (S.filter (e ⊆ ·)).card = 2 := hdeg e (edges_mono hTS heT)
      omega
    obtain ⟨hu, heu⟩ := Finset.mem_filter.1 hu
    exact (convexHull_mono (Finset.coe_subset.2 heu)).trans
      ((hside u hu).resolve_left fun h ↦ hu' (Finset.mem_filter.2 ⟨h, heu⟩))
  have hvertV : ∀ s ∈ V, ∃ v ∈ TriangleSurface.vertices (boundary T), s = {v} := by
    intro s hs
    obtain ⟨hs, hsR, hs1⟩ := Finset.mem_filter.1 hs
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hs1
    have hvR : v ∈ A ∩ D := hsR (subset_convexHull ℝ _ (by simp))
    have hvK := hK.mem_toFinset.1 hs
    have hvo : v ∈ openFace {v} := by rw [openFace_singleton]; rfl
    obtain ⟨a, ha, hva⟩ := mem_iUnion₂.1 (hAcov hvR.1)
    obtain ⟨b, hb, hvb⟩ := mem_iUnion₂.1 (hRcov hvR)
    obtain ⟨hbS, hbT⟩ := Finset.mem_sdiff.1 hb
    have hva' : v ∈ a := Finset.singleton_subset_iff.1
      (face_subset_of_mem hvK (hSK a (hTS ha)).1 hvo hva)
    have hvb' : v ∈ b := Finset.singleton_subset_iff.1
      (face_subset_of_mem hvK (hSK b hbS).1 hvo hvb)
    obtain ⟨x, y, ⟨hx, hy, e, he, hve, hex, hey⟩, hxT, hyT⟩ :
        ∃ x y, Adj S (v ∈ ·) x y ∧ x ∈ T ∧ y ∉ T := by
      by_contra! h
      refine hbT ?_
      have hpath := hS.star_connected v a (hTS ha) hva' b hbS hvb'
      clear hvb' hvb hbS hbT hb
      induction hpath with
      | refl => exact ha
      | tail _ hxy ih => exact h _ _ hxy ih
    refine ⟨v, TriangleSurface.mem_vertices.2 ⟨e, TriangleSurface.mem_boundary.2
      ⟨mem_edges.2 ⟨(mem_edges.1 he).1, x, hxT, hex⟩, ?_⟩, hve⟩, rfl⟩
    refine le_antisymm ?_ (Finset.card_pos.2 ⟨x, Finset.mem_filter.2 ⟨hxT, hex⟩⟩)
    have hssub : T.filter (e ⊆ ·) ⊂ S.filter (e ⊆ ·) :=
      Finset.ssubset_iff_of_subset (Finset.filter_subset_filter _ hTS) |>.2
        ⟨y, Finset.mem_filter.2 ⟨hy, hey⟩, fun h ↦ hyT (Finset.mem_filter.1 h).1⟩
    have := Finset.card_lt_card hssub
    have hd2 : (S.filter (e ⊆ ·)).card = 2 := hdeg e he
    show (T.filter (e ⊆ ·)).card ≤ 1
    omega
  have h3 : ∀ t ∈ T, t.card = 3 := fun t ht ↦ (hSK t (hTS ht)).2
  have hd : ∀ e ∈ edges T, degree T e ≤ 2 := fun e he ↦
    (Finset.card_le_card (Finset.filter_subset_filter _ hTS)).trans
      (hS.degree_le e (edges_mono hTS he))
  obtain ⟨hle, htwo⟩ := card_vertices_boundary_le h3 hd
  have hVb : V.card ≤ (TriangleSurface.vertices (boundary T)).card :=
    (Finset.card_le_card fun s hs ↦ Finset.mem_image.2 (by
      obtain ⟨v, hv, rfl⟩ := hvertV s hs
      exact ⟨v, hv, rfl⟩)).trans
      (Finset.card_image_le (s := TriangleSurface.vertices (boundary T)))
  have hbG : (boundary T).card ≤ G.card := Finset.card_le_card hedgeG
  have htwo' := htwo (by omega)
  -- the part is a surface
  have hcut : ∀ v, ((cutEdges S fun t ↦ decide (t ∈ T)).filter (v ∈ ·)).card ≤ 2 := by
    intro v
    have hsub : (cutEdges S fun t ↦ decide (t ∈ T)).filter (v ∈ ·) ⊆
        (boundary T).filter (v ∈ ·) := by
      intro e he
      obtain ⟨he, hve⟩ := Finset.mem_filter.1 he
      obtain ⟨hei, x, hx, y, hy, hex, hey, hne⟩ := Finset.mem_filter.1 he
      wlog hxT : x ∈ T generalizing x y
      · refine this y hy x hx hey hex (Ne.symm hne) ?_
        by_contra hyT
        simp [hxT, hyT] at hne
      have hyT : y ∉ T := fun h ↦ by simp [hxT, h] at hne
      refine Finset.mem_filter.2 ⟨TriangleSurface.mem_boundary.2
        ⟨mem_edges.2 ⟨(mem_edges.1 (Finset.mem_sdiff.1 hei).1).1, x, hxT, hex⟩, ?_⟩, hve⟩
      refine le_antisymm ?_ (Finset.card_pos.2 ⟨x, Finset.mem_filter.2 ⟨hxT, hex⟩⟩)
      have hssub : T.filter (e ⊆ ·) ⊂ S.filter (e ⊆ ·) :=
        Finset.ssubset_iff_of_subset (Finset.filter_subset_filter _ hTS) |>.2
          ⟨y, Finset.mem_filter.2 ⟨hy, hey⟩, fun h ↦ hyT (Finset.mem_filter.1 h).1⟩
      have := Finset.card_lt_card hssub
      have hd2 : (S.filter (e ⊆ ·)).card = 2 := hdeg e (Finset.mem_sdiff.1 hei).1
      show (T.filter (e ⊆ ·)).card ≤ 1
      omega
    refine (Finset.card_le_card hsub).trans ?_
    by_cases hv : v ∈ TriangleSurface.vertices (boundary T)
    · exact (htwo' v hv).le
    · refine le_of_eq_of_le (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2
        fun e he hve ↦ hv (TriangleSurface.mem_vertices.2 ⟨e, he, hve⟩))) (by omega)
  have hT : IsSurface T := by
    refine ⟨h3, hd, fun v s hs hvs t ht hvt ↦ ?_⟩
    have h := star_region hS (fun t ↦ decide (t ∈ T)) (v := v)
      (by have := hcut v; simp [hSb]; omega) (hTS hs) hvs (hTS ht) hvt (by simp [hs, ht])
    refine reflTransGen_adj_mono h fun u hu ↦ ?_
    simpa [hs] using (Finset.mem_filter.1 hu).2
  -- it is connected
  obtain ⟨r, hr⟩ := hR.nonempty
  obtain ⟨t₀, ht₀, hrt₀⟩ := mem_iUnion₂.1 (hAcov hr.1)
  have hcomp := hT.isSaturated_component t₀
  set T₁ := component T t₀
  have hclosed : ∀ B : Finset (Finset E), IsClosed (⋃ t ∈ B, convexHull ℝ (t : Set E)) := fun B ↦
    isClosed_biUnion_finset fun t _ ↦ t.finite_toSet.isClosed_convexHull ℝ
  have hsep : ∀ y, y ∈ (⋃ t ∈ T₁, convexHull ℝ (t : Set E)) →
      y ∉ ⋃ t ∈ T \ T₁, convexHull ℝ (t : Set E) := by
    intro y hy hy'
    obtain ⟨a, ha, hya⟩ := mem_iUnion₂.1 hy
    obtain ⟨b, hb, hyb⟩ := mem_iUnion₂.1 hy'
    obtain ⟨hbT, hb₁⟩ := Finset.mem_sdiff.1 hb
    have hab := K.inter_subset_convexHull (hSK a (hTS (hcomp.1 ha))).1 (hSK b (hTS hbT)).1
      ⟨hya, hyb⟩
    obtain ⟨v, hva, hvb⟩ : ((a : Set E) ∩ b).Nonempty := convexHull_nonempty_iff.1 ⟨y, hab⟩
    exact hb₁ (hcomp.2 b hbT v hvb (TriangleSurface.mem_vertices.2 ⟨a, ha, hva⟩))
  have hsplit : A ⊆ (⋃ t ∈ T₁, convexHull ℝ (t : Set E)) ∪
      ⋃ t ∈ T \ T₁, convexHull ℝ (t : Set E) := fun y hy ↦ by
    obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.1 (hAcov hy)
    by_cases h : t ∈ T₁
    · exact .inl (mem_iUnion₂.2 ⟨t, h, hyt⟩)
    · exact .inr (mem_iUnion₂.2 ⟨t, Finset.mem_sdiff.2 ⟨ht, h⟩, hyt⟩)
  have hr₁ : r ∈ ⋃ t ∈ T₁, convexHull ℝ (t : Set E) :=
    mem_iUnion₂.2 ⟨t₀, mem_component.2 ⟨ht₀, .refl⟩, hrt₀⟩
  have hR₁ : ∀ y ∈ A ∩ D, y ∉ ⋃ t ∈ T \ T₁, convexHull ℝ (t : Set E) := by
    intro y hy hy'
    obtain ⟨z, -, hz, hz'⟩ := isPreconnected_closed_iff.1 hR.isPreconnected _ _ (hclosed T₁)
      (hclosed (T \ T₁)) (fun z hz ↦ hsplit hz.1) ⟨r, hr, hr₁⟩ ⟨y, hy, hy'⟩
    exact hsep z hz hz'
  have hTT₁ : T ⊆ T₁ := by
    intro t ht
    by_contra hn
    obtain ⟨v, hv⟩ := Finset.card_pos.1 (show 0 < t.card by rw [h3 t ht]; norm_num)
    have hvt : v ∈ ⋃ t ∈ T \ T₁, convexHull ℝ (t : Set E) :=
      mem_iUnion₂.2 ⟨t, Finset.mem_sdiff.2 ⟨ht, hn⟩, subset_convexHull ℝ _ hv⟩
    obtain ⟨z, -, hz, hz'⟩ := isPreconnected_closed_iff.1 hconn _ _
      ((hclosed T₁).union ((hD.isCompact hK).isClosed)) (hclosed (T \ T₁))
      (fun z hz ↦ hz.elim (fun h ↦ (hsplit h).elim (fun h ↦ .inl (.inl h)) .inr)
        fun h ↦ .inl (.inr h))
      ⟨r, .inl hr.1, .inl hr₁⟩ ⟨v, .inl (hTA t ht (subset_convexHull ℝ _ hv)), hvt⟩
    rcases hz with hz | hz
    · exact hsep z hz hz'
    · obtain ⟨u, hu, hzu⟩ := mem_iUnion₂.1 hz'
      exact hR₁ z ⟨hTA u (Finset.mem_sdiff.1 hu).1 hzu, hz⟩ hz'
  have hTc' : IsConnected T := by
    rw [Finset.Subset.antisymm hTT₁ hcomp.1]
    exact isConnected_component ht₀
  have hbne : (boundary T).Nonempty := by
    obtain ⟨s, hs, hrs⟩ := exists_face_mem_openFace K (hA.subset hr.1)
    have hsR := (hA.inter hD).convexHull_subset s hs ⟨r, hrs, hr⟩
    obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hs
    have hvK := K.down_closed hs (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)
    obtain ⟨w, hw, -⟩ := hvertV {v} (Finset.mem_filter.2 ⟨hK.mem_toFinset.2 hvK,
      (convexHull_mono (by simpa using hv)).trans hsR, Finset.card_singleton v⟩)
    obtain ⟨e, he, -⟩ := TriangleSurface.mem_vertices.1 hw
    exact ⟨e, he⟩
  -- the count is the Euler characteristic
  have hsimp : simplices T = hK.toFinset.filter
      (fun s : Finset E ↦ convexHull ℝ (s : Set E) ⊆ A) := by
    ext s
    rw [mem_simplices, Finset.mem_filter, hK.mem_toFinset]
    refine ⟨fun ⟨hne, t, ht, hst⟩ ↦ ⟨K.down_closed (hSK t (hTS ht)).1 hst hne,
      (convexHull_mono (Finset.coe_subset.2 hst)).trans (hTA t ht)⟩, fun ⟨hs, hsA⟩ ↦ ?_⟩
    obtain ⟨y, hy⟩ := openFace_nonempty (K.nonempty_of_mem_faces hs)
    obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.1 (hAcov (hsA (openFace_subset_convexHull s hy)))
    exact ⟨K.nonempty_of_mem_faces hs, t, ht, face_subset_of_mem hs (hSK t (hTS ht)).1 hy hyt⟩
  have hsum : cellEulerSum hK A = eulerChar T := by
    rw [← neg_inj, ← alternatingCount_simplices_triangles h3, alternatingCount, hsimp, cellEulerSum,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    obtain ⟨k, hk⟩ : ∃ k, s.card = k + 1 := ⟨s.card - 1, by
      have := (K.nonempty_of_mem_faces (hK.mem_toFinset.1 (Finset.mem_filter.1 hs).1)).card_pos
      omega⟩
    simp [hk, pow_succ]
  have hle1 := eulerChar_le h3 hd hTc'
  rw [if_pos hbne] at hle1
  refine ⟨hsum ▸ hle1, fun h1 ↦ ?_⟩
  have hdisc : IsDisc T :=
    { toIsSurface := hT, connected := hTc', boundary_nonempty := hbne, eulerChar_eq := hsum ▸ h1 }
  obtain ⟨j, hj, -⟩ := hdisc.exists_bijOn_plBall (g := id)
    (fun t ht ↦ K.indep (hSK t (hTS ht)).1) fun s hs t ht ↦ by
      simp only [image_id, Finset.coe_inter]
      exact K.inter_subset_convexHull (hSK s (hTS hs)).1 (hSK t (hTS ht)).1
  refine ⟨j, ?_⟩
  have hA' : (⋃ t ∈ T, convexHull ℝ (id '' (t : Set E))) = A := by
    simp only [image_id]
    exact (iUnion₂_subset hTA).antisymm hAcov
  rwa [hA'] at hj

end Canon
