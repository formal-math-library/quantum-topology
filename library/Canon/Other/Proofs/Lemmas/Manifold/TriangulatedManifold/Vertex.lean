import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Cocycle
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.EdgeStar

/-!
# Vertex links of a triangulated three-manifold

The link of a vertex is a connected surface of triangles, as a punctured neighbourhood of the
vertex is connected, and every cocycle on it is a coboundary, as the punctured neighbourhood can
be taken simply connected. So it is a disc, or closed of Euler characteristic two. All this needs
only that the complex is a three-manifold near the vertex.

## Main definitions

* `Canon.IsManifoldVertex`: a vertex near which the complex is a three-manifold, as far as the
  links can tell.

## Main results

* `Canon.exists_potential_linkTriangles`
* `Canon.isDisc_linkTriangles_or_isSphere`
-/

open Set Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {K : Geometry.SimplicialComplex ℝ E} {v : E}

/-- Near the vertex `v` the complex is a three-manifold: the faces at `v` are in tetrahedra, at
most two at a triangle, the tetrahedra round an edge at `v` are joined, and `v` has arbitrarily
small neighbourhoods that stay simply connected without it. -/
structure IsManifoldVertex (hK : K.faces.Finite) (v : E) : Prop where
  exists_topFace_superset : ∀ ⦃s⦄, s ∈ K.faces → v ∈ s → ∃ q ∈ topFaces hK 3, s ⊆ q
  card_topFaces_le_two : ∀ ⦃r⦄, r ∈ K.faces → v ∈ r → r.card = 3 →
    ((topFaces hK 3).filter (r ⊆ ·)).card ≤ 2
  reflTransGen_edge : ∀ ⦃w⦄, v ≠ w → {v, w} ∈ K.faces → ∀ ⦃a⦄, a ∈ topFaces hK 3 → {v, w} ⊆ a →
    ∀ ⦃b⦄, b ∈ topFaces hK 3 → {v, w} ⊆ b → Relation.ReflTransGen (AdjAround K 3 {v, w}) a b
  exists_isSimplyConnected_diff : ∀ (x : K.space), (x : E) = v → ∀ U ∈ 𝓝 x,
    ∃ B, IsOpen B ∧ x ∈ B ∧ B ⊆ U ∧ IsSimplyConnected (B \ {x})

/-- A triangulated three-manifold is one near each of its vertices. -/
theorem isManifoldVertex_of_manifold (hK : K.faces.Finite)
    (hM : IsTopologicalManifoldWithBoundary 3 K.space) : IsManifoldVertex hK v where
  exists_topFace_superset _ hs _ := exists_topFace_superset_of_manifold hK hM hs
  card_topFaces_le_two _ hr _ hc := card_filter_topFaces_le_two hK hM hr hc
  reflTransGen_edge _ hvw he _ ha hva _ hb hvb :=
    reflTransGen_adjAround_edge hK hM hvw he ha hva hb hvb
  exists_isSimplyConnected_diff x _ _ hU := hM.exists_isOpen_isSimplyConnected_diff x hU

omit [FiniteDimensional ℝ E] in
/-- Tetrahedra around a common face with a further vertex are joined around the vertex. -/
theorem reflTransGen_adjAround_of_subset (hK : K.faces.Finite)
    (hM : IsManifoldVertex hK v) {s : Finset E} (hvs : v ∈ s)
    (hs : s ≠ {v}) {a b : Finset E} (ha : a ∈ topFaces hK 3) (hsa : s ⊆ a)
    (hb : b ∈ topFaces hK 3) (hsb : s ⊆ b) :
    Relation.ReflTransGen (AdjAround K 3 {v}) a b := by
  obtain ⟨u, hu, huv⟩ : ∃ u ∈ s, u ≠ v := by
    by_contra! h
    exact hs (Finset.eq_singleton_iff_unique_mem.2 ⟨hvs, h⟩)
  have hsub : ({v, u} : Finset E) ⊆ s := Finset.insert_subset hvs (Finset.singleton_subset_iff.2 hu)
  have he : ({v, u} : Finset E) ∈ K.faces := K.down_closed ((mem_topFaces hK).1 ha).1
    (hsub.trans hsa) (Finset.insert_nonempty v _)
  refine Relation.ReflTransGen.mono (fun p q hpq ↦ ?_) _ _
    (hM.reflTransGen_edge huv.symm he ha (hsub.trans hsa) hb (hsub.trans hsb))
  obtain ⟨⟨hp, hep, hpc⟩, ⟨hq, heq, hqc⟩, hc⟩ := hpq
  exact ⟨⟨hp, Finset.singleton_subset_iff.2 (hep (Finset.mem_insert_self v _)), hpc⟩,
    ⟨hq, Finset.singleton_subset_iff.2 (heq (Finset.mem_insert_self v _)), hqc⟩, hc⟩

omit [FiniteDimensional ℝ E] in
/-- Where the complex is a three-manifold near a vertex, the tetrahedra at it are joined through
triangles at the vertex. -/
theorem reflTransGen_adjAround_vertex (hK : K.faces.Finite)
    (hM : IsManifoldVertex hK v) (hv : {v} ∈ K.faces) {a b : Finset E}
    (ha : a ∈ topFaces hK 3) (hva : v ∈ a) (hb : b ∈ topFaces hK 3) (hvb : v ∈ b) :
    Relation.ReflTransGen (AdjAround K 3 {v}) a b := by
  classical
  by_contra hab
  have hvo : v ∈ openFace ({v} : Finset E) := by rw [openFace_singleton]; rfl
  obtain ⟨V, hV, hvV, hVstar⟩ := exists_star_nhds hK hv hvo
  obtain ⟨B, hB, hvB, hBV, hsc⟩ := hM.exists_isSimplyConnected_diff
    (⟨v, openFace_subset_space hv hvo⟩ : K.space) rfl _
    ((hV.preimage continuous_subtype_val).mem_nhds hvV)
  set X := B \ {(⟨v, openFace_subset_space hv hvo⟩ : K.space)}
  have : SimplyConnectedSpace X := hsc
  let P : X → Prop := fun p ↦ ∀ t ∈ topFaces hK 3, (p.1.1 : E) ∈ convexHull ℝ (t : Set E) →
    v ∈ t → Relation.ReflTransGen (AdjAround K 3 {v}) a t
  have hstar : ∀ p : X, ∃ s ∈ K.faces, v ∈ s ∧ s ≠ {v} ∧ (p.1.1 : E) ∈ openFace s := fun p ↦ by
    obtain ⟨s, hs, hvs, hps⟩ := hVstar _ ⟨p.1.2, hBV p.2.1⟩
    refine ⟨s, hs, Finset.singleton_subset_iff.1 hvs, fun h ↦ p.2.2 ?_, hps⟩
    rw [h, openFace_singleton] at hps
    exact Subtype.ext hps
  have hiff : ∀ (p : X) s, s ∈ K.faces → v ∈ s → s ≠ {v} → (p.1.1 : E) ∈ openFace s →
      ∀ t ∈ topFaces hK 3, s ⊆ t → (P p ↔ Relation.ReflTransGen (AdjAround K 3 {v}) a t) := by
    refine fun p s hs hvs hsv hps t ht hst ↦ ⟨fun h ↦ h t ht
      (convexHull_mono (Finset.coe_subset.2 hst) (openFace_subset_convexHull s hps)) (hst hvs),
      fun h t' ht' hpt' _ ↦ h.trans ?_⟩
    exact reflTransGen_adjAround_of_subset hK hM hvs hsv ht hst ht'
      (face_subset_of_mem hs ((mem_topFaces hK).1 ht').1 hps hpt')
  have hlc : IsLocallyConstant P := by
    refine (IsLocallyConstant.iff_exists_open P).2 fun p ↦ ?_
    obtain ⟨s, hs, hvs, hsv, hps⟩ := hstar p
    obtain ⟨W, hW, hpW, hWs⟩ := exists_star_nhds hK hs hps
    refine ⟨{q : X | (q.1.1 : E) ∈ W},
      hW.preimage (continuous_subtype_val.comp continuous_subtype_val), hpW, fun q hq ↦ ?_⟩
    obtain ⟨s', hs', hss', hqs'⟩ := hWs _ ⟨q.1.2, hq⟩
    have hsv' : s' ≠ {v} := fun h ↦ hsv
      ((hss'.trans h.le).antisymm (Finset.singleton_subset_iff.2 hvs))
    obtain ⟨t, ht, hst⟩ := hM.exists_topFace_superset hs' (hss' hvs)
    exact propext ((hiff q s' hs' (hss' hvs) hsv' hqs' t ht hst).trans
      (hiff p s hs hvs hsv hps t ht (hss'.trans hst)).symm)
  have hnear : ∀ t ∈ topFaces hK 3, v ∈ t →
      ∃ p : X, (P p ↔ Relation.ReflTransGen (AdjAround K 3 {v}) a t) := by
    intro t ht hvt
    obtain ⟨O, hO, hOB⟩ := isOpen_induced_iff.1 hB
    have htf := ((mem_topFaces hK).1 ht).1
    have htv : t ≠ {v} := fun h ↦ by simpa [h] using ((mem_topFaces hK).1 ht).2
    obtain ⟨y, hyt, hyO⟩ := exists_mem_openFace_inter (subset_convexHull ℝ (t : Set E) hvt) hO
      (hOB.superset hvB)
    refine ⟨⟨⟨y, openFace_subset_space htf hyt⟩, hOB.subset
      (show (⟨y, openFace_subset_space htf hyt⟩ : K.space).1 ∈ O from hyO), fun h ↦ htv ?_⟩,
      hiff _ t htf hvt htv hyt t ht subset_rfl⟩
    exact face_eq_of_mem_openFace htf hv hyt (by
      rw [show y = v from congrArg Subtype.val (mem_singleton_iff.1 h)]
      exact hvo)
  obtain ⟨pa, hpa⟩ := hnear a ha hva
  obtain ⟨pb, hpb⟩ := hnear b hb hvb
  exact hab (hpb.1 (hlc.apply_eq_of_preconnectedSpace pb pa ▸ hpa.2 .refl))

omit [FiniteDimensional ℝ E] in
/-- The link of a vertex near which the complex is a three-manifold is a connected surface. -/
theorem isSurface_linkTriangles_of_manifold (hK : K.faces.Finite)
    (hM : IsManifoldVertex hK v) (hv : {v} ∈ K.faces) :
    TriangleSurface.IsSurface (linkTriangles hK v) ∧
      TriangleSurface.IsConnected (linkTriangles hK v) := by
  have htop : ∀ q ∈ linkTriangles hK v, insert v q ∈ topFaces hK 3 ∧ v ∉ q := fun q hq ↦ by
    obtain ⟨hvq, hqf, hqc⟩ := (mem_linkTriangles hK).1 hq
    exact ⟨(mem_topFaces hK).2 ⟨hqf, by rw [Finset.card_insert_of_notMem hvq, hqc]⟩, hvq⟩
  have hlift : ∀ (s : Finset E), v ∈ s → ∀ (P : Finset E → Prop), (∀ e, s.erase v ⊆ e → P e) →
      ∀ q ∈ linkTriangles hK v, ∀ q' ∈ linkTriangles hK v,
        Relation.ReflTransGen (AdjAround K 3 s) (insert v q) (insert v q') →
          Relation.ReflTransGen (TriangleSurface.Adj (linkTriangles hK v) P) q q' := by
    intro s hvs P hP q hq q' hq' h
    have := Relation.ReflTransGen.lift (r := AdjAround K 3 s)
      (p := TriangleSurface.Adj (linkTriangles hK v) P) (·.erase v)
      (fun a b hab ↦ adj_linkTriangles hK hvs hab hP) _ _ h
    simpa [Function.onFun, Finset.erase_insert (htop q hq).2, Finset.erase_insert (htop q' hq').2]
      using this
  refine ⟨⟨fun q hq ↦ ((mem_linkTriangles hK).1 hq).2.2, fun e he ↦ ?_,
    fun u q hq huq q' hq' huq' ↦ ?_⟩, ?_, fun q hq q' hq' ↦ ?_⟩
  · obtain ⟨q, hq, he'⟩ := Finset.mem_biUnion.1 he
    obtain ⟨heq, hec⟩ := Finset.mem_powersetCard.1 he'
    have hve : v ∉ e := fun h ↦ (htop q hq).2 (heq h)
    rw [degree_linkTriangles hK hve]
    exact hM.card_topFaces_le_two (K.down_closed ((mem_topFaces hK).1 (htop q hq).1).1
      (Finset.insert_subset_insert v heq) (Finset.insert_nonempty v e))
      (Finset.mem_insert_self v e) (by rw [Finset.card_insert_of_notMem hve, hec])
  · have huv : v ≠ u := fun h ↦ (htop q hq).2 (h ▸ huq)
    have hsub : ∀ {p}, u ∈ p → ({v, u} : Finset E) ⊆ insert v p := fun hp ↦
      Finset.insert_subset_insert v (Finset.singleton_subset_iff.2 hp)
    refine hlift {v, u} (Finset.mem_insert_self v _) _
      (fun e he ↦ he (Finset.mem_erase.2 ⟨huv.symm, by simp⟩)) q hq q' hq'
      (hM.reflTransGen_edge huv (K.down_closed ((mem_topFaces hK).1 (htop q hq).1).1
        (hsub huq) (Finset.insert_nonempty v _)) (htop q hq).1 (hsub huq) (htop q' hq').1
        (hsub huq'))
  · obtain ⟨t, ht, hvt⟩ := hM.exists_topFace_superset hv (Finset.mem_singleton_self v)
    obtain ⟨htf, htc⟩ := (mem_topFaces hK).1 ht
    have hvt' := hvt (Finset.mem_singleton_self v)
    refine ⟨t.erase v, (mem_linkTriangles hK).2 ⟨Finset.notMem_erase v t, ?_, ?_⟩⟩
    · rwa [Finset.insert_erase hvt']
    · rw [Finset.card_erase_of_mem hvt', htc]
  · exact hlift {v} (Finset.mem_singleton_self v) _ (fun _ _ ↦ trivial) q hq q' hq'
      (reflTransGen_adjAround_vertex hK hM hv (htop q hq).1 (Finset.mem_insert_self v q)
        (htop q' hq').1 (Finset.mem_insert_self v q'))

/-- On the link of a vertex near which the complex is a three-manifold every cocycle with values
in a commutative group is the difference of a function on the vertices. -/
theorem exists_potential_linkTriangles (hK : K.faces.Finite) (hM : IsManifoldVertex hK v)
    (hv : {v} ∈ K.faces) {G : Type*} [AddCommGroup G] (φ : E → E → G)
    (hφ : ∀ q ∈ linkTriangles hK v, ∀ a ∈ q, ∀ b ∈ q, ∀ d ∈ q, φ a b + φ b d = φ a d) :
    ∃ ψ : E → G, ∀ q ∈ linkTriangles hK v, ∀ a ∈ q, ∀ b ∈ q, φ a b = ψ b - ψ a := by
  classical
  -- the punctured neighbourhood
  have hvo : v ∈ openFace ({v} : Finset E) := by rw [openFace_singleton]; rfl
  have hvK := openFace_subset_space hv hvo
  obtain ⟨V, hV, hvV, hVstar⟩ := exists_star_nhds hK hv hvo
  obtain ⟨B, hB, hvB, hBV, hsc⟩ := hM.exists_isSimplyConnected_diff (⟨v, hvK⟩ : K.space) rfl _
    ((hV.preimage continuous_subtype_val).mem_nhds hvV)
  set X := B \ {(⟨v, hvK⟩ : K.space)}
  have : SimplyConnectedSpace X := hsc
  obtain ⟨O, hO, hOB⟩ := isOpen_induced_iff.1 hB
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO v (hOB.superset hvB)
  have hstar : ∀ p : X, ∃ s ∈ K.faces, v ∈ s ∧ (p.1.1 : E) ∈ openFace s ∧ ∃ u ∈ s, u ≠ v :=
    fun p ↦ by
      obtain ⟨s, hs, hvs, hps⟩ := hVstar _ ⟨p.1.2, hBV p.2.1⟩
      refine ⟨s, hs, Finset.singleton_subset_iff.1 hvs, hps, ?_⟩
      by_contra! h
      refine p.2.2 (Subtype.ext ?_)
      rw [Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.singleton_subset_iff.1 hvs, h⟩,
        openFace_singleton] at hps
      exact hps
  -- the other vertices with positive weight at a point
  let W : X → Set E := fun p ↦ {u | u ≠ v ∧ 0 < bary K u p.1.1}
  have hne : ∀ p, (W p).Nonempty := fun p ↦ by
    obtain ⟨s, hs, -, hps, u, hu, huv⟩ := hstar p
    exact ⟨u, huv, (bary_pos_iff hs hps u).2 hu⟩
  choose m hm using hne
  have hface : ∀ p a b d, a ∈ W p → b ∈ W p → d ∈ W p → φ a b + φ b d = φ a d := by
    intro p a b d ha hb hd
    obtain ⟨s, hs, hvs, hps, -⟩ := hstar p
    obtain ⟨t, ht, hst⟩ := hM.exists_topFace_superset hs hvs
    obtain ⟨htf, htc⟩ := (mem_topFaces hK).1 ht
    have hmem : ∀ u ∈ W p, u ∈ t.erase v := fun u hu ↦
      Finset.mem_erase.2 ⟨hu.1, hst ((bary_pos_iff hs hps u).1 hu.2)⟩
    exact hφ (t.erase v) ((mem_linkTriangles hK).2 ⟨Finset.notMem_erase v t,
      by rwa [Finset.insert_erase (hst hvs)], by rw [Finset.card_erase_of_mem (hst hvs), htc]⟩)
      a (hmem a ha) b (hmem b hb) d (hmem d hd)
  let U : X → Set X := fun z ↦ {p | m z ∈ W p}
  have hUo : ∀ z, IsOpen (U z) := fun z ↦ by
    simp only [U, W, mem_ofPred_eq, (hm z).1, ne_eq, not_false_eq_true, true_and]
    exact isOpen_lt continuous_const ((continuous_bary hK (m z)).comp continuous_subtype_val)
  have hφ0 : ∀ p a, a ∈ W p → φ a a = 0 := fun p a ha ↦ by simpa using hface p a a a ha ha ha
  have hφs : ∀ p a b, a ∈ W p → b ∈ W p → φ b a = -φ a b := fun p a b ha hb ↦
    eq_neg_of_add_eq_zero_right ((hface p a b a ha hb ha).trans (hφ0 p a ha))
  let τ : X → X → Multiplicative G := fun p q ↦ Multiplicative.ofAdd
    (if h : ∃ w, w ∈ W p ∧ w ∈ W q then φ (m p) h.choose + φ h.choose (m q) else 0)
  have hτeq : ∀ p q w, w ∈ W p → w ∈ W q →
      τ p q = Multiplicative.ofAdd (φ (m p) w + φ w (m q)) := fun p q w hp hq ↦ by
    have h : ∃ w, w ∈ W p ∧ w ∈ W q := ⟨w, hp, hq⟩
    simp only [τ, dif_pos h]
    congr 1
    rw [← hface p (m p) w h.choose (hm p) hp h.choose_spec.1,
      ← hface q w h.choose (m q) hq h.choose_spec.2 (hm q)]
    abel
  have hτ : ∀ z, ∀ p ∈ U z, ∀ q ∈ U z, ∀ r ∈ U z, τ p q * τ q r = τ p r := by
    intro z p hp q hq r hr
    rw [hτeq p q _ hp hq, hτeq q r _ hq hr, hτeq p r _ hp hr, ← ofAdd_add,
      hφs q (m z) (m q) hq (hm q)]
    congr 1
    abel
  obtain ⟨ψ, hψ⟩ := exists_potential_of_localCocycle hUo hm τ hτ
  -- points near the vertex
  have hin : ∀ y ∈ K.space, y ∈ Metric.ball v ε → y ≠ v → ∃ p : X, (p.1.1 : E) = y :=
    fun y hy hb hne ↦ ⟨⟨⟨y, hy⟩, hOB.subset (show (⟨y, hy⟩ : K.space).1 ∈ O from hball hb),
      fun hh ↦ hne (congrArg Subtype.val hh)⟩, rfl⟩
  have hpoint : ∀ u, u ≠ v → ({v, u} : Finset E) ∈ K.faces →
      ∃ p : X, (p.1.1 : E) ∈ openFace {v, u} ∧ (p.1.1 : E) ∈ Metric.ball v ε := by
    intro u hu he
    obtain ⟨y, hye, hyb⟩ := exists_mem_openFace_inter
      (subset_convexHull ℝ _ (Finset.mem_insert_self v {u})) (Metric.isOpen_ball (x := v))
      (Metric.mem_ball_self hε)
    obtain ⟨p, hp⟩ := hin y (openFace_subset_space he hye) hyb fun h ↦ by
      have := face_eq_of_mem_openFace he hv hye (h ▸ hvo)
      simpa [Finset.card_pair hu.symm] using congrArg Finset.card this
    exact ⟨p, hp ▸ hye, hp ▸ hyb⟩
  let ψ' : E → G := fun u ↦ if h : u ≠ v ∧ ({v, u} : Finset E) ∈ K.faces then
    Multiplicative.toAdd (ψ (hpoint u h.1 h.2).choose) else 0
  refine ⟨ψ', fun q hq u huq w hwq ↦ ?_⟩
  rcases eq_or_ne u w with rfl | huw
  · rw [sub_self]
    simpa using hφ q hq u huq u huq u huq
  obtain ⟨hvq, hqf, -⟩ := (mem_linkTriangles hK).1 hq
  have heq : ({u, w} : Finset E) ⊆ q := Finset.insert_subset huq (Finset.singleton_subset_iff.2 hwq)
  have huv : u ≠ v := fun h ↦ hvq (h ▸ huq)
  have hwv : w ≠ v := fun h ↦ hvq (h ▸ hwq)
  have hfu : ({v, u} : Finset E) ∈ K.faces := K.down_closed hqf
    (Finset.insert_subset_insert v (Finset.singleton_subset_iff.2 huq)) (Finset.insert_nonempty v _)
  have hfw : ({v, w} : Finset E) ∈ K.faces := K.down_closed hqf
    (Finset.insert_subset_insert v (Finset.singleton_subset_iff.2 hwq)) (Finset.insert_nonempty v _)
  have hf : ({v, u, w} : Finset E) ∈ K.faces := K.down_closed hqf
    (Finset.insert_subset_insert v heq) (Finset.insert_nonempty v _)
  obtain ⟨hpu, hpub⟩ := (hpoint u huv hfu).choose_spec
  obtain ⟨hpw, hpwb⟩ := (hpoint w hwv hfw).choose_spec
  set pu := (hpoint u huv hfu).choose
  set pw := (hpoint w hwv hfw).choose
  have hsubu : convexHull ℝ (({v, u} : Finset E) : Set E) ⊆
      convexHull ℝ (({v, u, w} : Finset E) : Set E) :=
    convexHull_mono (Finset.coe_subset.2 (by simp [Finset.insert_subset_iff]))
  have hsubw : convexHull ℝ (({v, w} : Finset E) : Set E) ⊆
      convexHull ℝ (({v, u, w} : Finset E) : Set E) :=
    convexHull_mono (Finset.coe_subset.2 (by simp [Finset.insert_subset_iff]))
  have hpu' := hsubu (openFace_subset_convexHull _ hpu)
  have hpw' := hsubw (openFace_subset_convexHull _ hpw)
  have hmu : m pu = u := by
    have := (bary_pos_iff hfu hpu _).1 (hm pu).2
    simpa [(hm pu).1] using this
  have hmw : m pw = w := by
    have := (bary_pos_iff hfw hpw _).1 (hm pw).2
    simpa [(hm pw).1] using this
  -- the segment between the two points
  have hbary : ∀ (r : X) (l : ℝ), 0 ≤ l → l ≤ 1 →
      (r.1.1 : E) = (1 - l) • pu.1.1 + l • pw.1.1 → ∀ d, bary K d r.1.1 =
        (1 - l) * bary K d pu.1.1 + l * bary K d pw.1.1 :=
    fun r l hl0 hl1 hr d ↦ hr ▸ bary_affine hf hpu' hpw' (by linarith) hl0 (by ring) d
  have hmemX : ∀ l ∈ Icc (0 : ℝ) 1, ∃ r : X, (r.1.1 : E) = (1 - l) • pu.1.1 + l • pw.1.1 := by
    intro l hl
    refine hin _ (K.convexHull_subset_space hf ((convex_convexHull ℝ _) hpu' hpw'
      (by linarith [hl.2]) hl.1 (by ring)))
      (convex_ball v ε hpub hpwb (by linarith [hl.2]) hl.1 (by ring)) fun h ↦ ?_
    have hd : ∀ d, d ≠ v → bary K d ((1 - l) • pu.1.1 + l • pw.1.1) = 0 := fun d hd ↦ by
      rw [h]
      exact (bary_spec hv (openFace_subset_convexHull _ hvo)).2.1 d (by simpa using hd)
    have e1 := hd u huv
    have e2 := hd w hwv
    rw [bary_affine hf hpu' hpw' (by linarith [hl.2]) hl.1 (by ring)] at e1 e2
    have a1 := (bary_pos_iff hfu hpu u).2 (by simp)
    have a2 := (bary_pos_iff hfw hpw w).2 (by simp)
    have b1 := (bary_spec hfw (openFace_subset_convexHull _ hpw)).1 u
    have b2 := (bary_spec hfu (openFace_subset_convexHull _ hpu)).1 w
    rcases hl.2.eq_or_lt with rfl | hl1
    · linarith
    · linarith [mul_pos (sub_pos.2 hl1) a1, mul_nonneg hl.1 b1]
  choose R hR using fun l : unitInterval ↦ hmemX l.1 l.2
  have hRc : Continuous R :=
    IsInducing.subtypeVal.continuous_iff.2 (IsInducing.subtypeVal.continuous_iff.2
      (by
        show Continuous fun l ↦ ((R l).1.1 : E)
        simp only [hR]
        fun_prop))
  have hR0 : R 0 = pu := Subtype.ext (Subtype.ext (by simp [hR]))
  have hR1 : R 1 = pw := Subtype.ext (Subtype.ext (by simp [hR]))
  let half : unitInterval := ⟨2⁻¹, by constructor <;> norm_num⟩
  let γ : Path (R 0) (R 1) := ⟨⟨R, hRc⟩, rfl, rfl⟩
  have hWpu : u ∈ W pu := ⟨huv, (bary_pos_iff hfu hpu u).2 (by simp)⟩
  have hWpw : w ∈ W pw := ⟨hwv, (bary_pos_iff hfw hpw w).2 (by simp)⟩
  have hposu : ∀ l : unitInterval, l.1 < 1 → u ∈ W (R l) := fun l hl ↦ by
    refine ⟨huv, ?_⟩
    rw [hbary (R l) l.1 l.2.1 l.2.2 (hR l) u]
    exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) hWpu.2)
      (mul_nonneg l.2.1 ((bary_spec hfw (openFace_subset_convexHull _ hpw)).1 u))
  have hposw : ∀ l : unitInterval, 0 < l.1 → w ∈ W (R l) := fun l hl ↦ by
    refine ⟨hwv, ?_⟩
    rw [hbary (R l) l.1 l.2.1 l.2.2 (hR l) w]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [l.2.2])
      ((bary_spec hfu (openFace_subset_convexHull _ hpu)).1 w)) (mul_pos hl hWpw.2)
  have h1 : ψ (R 0) * τ (R 0) (R half) = ψ (R half) := by
    refine hψ pu _ _ (γ.subpath 0 half) ?_
    rw [Path.range_subpath_of_le _ _ _ half.2.1]
    rintro _ ⟨l, hl, rfl⟩
    show m pu ∈ W (R l)
    rw [hmu]
    exact hposu l (lt_of_le_of_lt (show l.1 ≤ 2⁻¹ from hl.2) (by norm_num))
  have h3 : ψ (R half) * τ (R half) (R 1) = ψ (R 1) := by
    refine hψ pw _ _ (γ.subpath half 1) ?_
    rw [Path.range_subpath_of_le _ _ _ half.2.2]
    rintro _ ⟨l, hl, rfl⟩
    show m pw ∈ W (R l)
    rw [hmw]
    exact hposw l (lt_of_lt_of_le (by norm_num) (show (2⁻¹ : ℝ) ≤ l.1 from hl.1))
  have hhu := hposu half (by show (2⁻¹ : ℝ) < 1; norm_num)
  have hhw := hposw half (by show (0 : ℝ) < 2⁻¹; norm_num)
  rw [hR0, hτeq pu (R half) u hWpu hhu, hmu] at h1
  rw [hR1, hτeq (R half) pw w hhw hWpw, hmw] at h3
  rw [show ψ' u = Multiplicative.toAdd (ψ pu) from dif_pos ⟨huv, hfu⟩,
    show ψ' w = Multiplicative.toAdd (ψ pw) from dif_pos ⟨hwv, hfw⟩]
  have e1 := congrArg Multiplicative.toAdd h1
  have e3 := congrArg Multiplicative.toAdd h3
  simp only [toAdd_mul, toAdd_ofAdd, hφ0 pu u hWpu, hφ0 pw w hWpw, zero_add, add_zero] at e1 e3
  rw [← e3, ← e1, ← hface (R half) u (m (R half)) w hhu (hm _) hhw]
  abel

/-- On the link of a vertex near which the complex is a three-manifold every cocycle is a
coboundary. -/
theorem hasTrivialCocycles_linkTriangles (hK : K.faces.Finite)
    (hM : IsManifoldVertex hK v) (hv : {v} ∈ K.faces) :
    TriangleSurface.HasTrivialCocycles (linkTriangles hK v) := by
  classical
  intro c hc
  -- the values on pairs, and their sum round a triangle of the link
  let φ : E → E → ZMod 2 := fun p q ↦ if p = q then 0 else c {p, q}
  have h2 : ∀ r : ZMod 2, r + r = 0 := by decide
  have hφs : ∀ p q, φ p q = φ q p := fun p q ↦ by simp [φ, eq_comm, Finset.pair_comm]
  have hφ : ∀ q ∈ linkTriangles hK v, ∀ a ∈ q, ∀ b ∈ q, ∀ d ∈ q, φ a b + φ b d = φ a d := by
    intro q hq a ha b hb d hd
    rcases eq_or_ne a b with rfl | hab
    · simp [φ]
    rcases eq_or_ne b d with rfl | hbd
    · simp [φ]
    rcases eq_or_ne a d with rfl | had
    · rw [hφs b a, h2]
      simp [φ]
    have hcard := ((mem_linkTriangles hK).1 hq).2.2
    have hqeq : q = {a, b, d} := (Finset.eq_of_subset_of_card_le (by
      simp [Finset.insert_subset_iff, ha, hb, hd]) (by rw [hcard]; simp [hab, hbd, had])).symm
    have hpc : q.powersetCard 2 = q.image (q.erase ·) := by
      refine (Finset.eq_of_subset_of_card_le (fun e he ↦ ?_) ?_).symm
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 he
        exact Finset.mem_powersetCard.2
          ⟨Finset.erase_subset p q, by rw [Finset.card_erase_of_mem hp, hcard]⟩
      · rw [Finset.card_powersetCard, Finset.card_image_of_injOn, hcard]
        · decide
        · exact fun p hp r hr hpr ↦ (Finset.erase_inj q hp).1 hpr
    have hsum := hc q hq
    rw [hpc, Finset.sum_image fun p hp r hr hpr ↦ (Finset.erase_inj q hp).1 hpr, hqeq,
      Finset.sum_insert (by simp [hab, had]), Finset.sum_insert (by simp [hbd]),
      Finset.sum_singleton, show ({a, b, d} : Finset E).erase a = {b, d} by grind,
      show ({a, b, d} : Finset E).erase b = {a, d} by grind,
      show ({a, b, d} : Finset E).erase d = {a, b} by grind] at hsum
    simp only [φ, if_neg hab, if_neg hbd, if_neg had]
    linear_combination hsum - h2 (c {a, d})
  obtain ⟨ψ, hψ⟩ := exists_potential_linkTriangles hK hM hv φ hφ
  refine ⟨ψ, fun e he ↦ ?_⟩
  obtain ⟨q, hq, he'⟩ := Finset.mem_biUnion.1 he
  obtain ⟨heq, hec⟩ := Finset.mem_powersetCard.1 he'
  obtain ⟨u, w, huw, rfl⟩ := Finset.card_eq_two.1 hec
  have e : φ u w = c {u, w} := if_neg huw
  rw [Finset.sum_pair huw, ← e, hψ q hq u (heq (by simp)) w (heq (by simp))]
  linear_combination -h2 (ψ u)

/-- The link of a vertex of a triangulated three-manifold is a disc, or a closed surface of Euler
characteristic two. -/
theorem isDisc_linkTriangles_or_isSphere (hK : K.faces.Finite)
    (hM : IsTopologicalManifoldWithBoundary 3 K.space) (hv : {v} ∈ K.faces) :
    TriangleSurface.IsDisc (linkTriangles hK v) ∨
      (TriangleSurface.IsSurface (linkTriangles hK v) ∧
        TriangleSurface.IsConnected (linkTriangles hK v) ∧
        TriangleSurface.boundary (linkTriangles hK v) = ∅ ∧
        TriangleSurface.eulerChar (linkTriangles hK v) = 2) := by
  have hV := isManifoldVertex_of_manifold (v := v) hK hM
  obtain ⟨hS, hT⟩ := isSurface_linkTriangles_of_manifold hK hV hv
  rcases hS.isDisc_or_eulerChar_eq_two hT (hasTrivialCocycles_linkTriangles hK hV hv) with h | h
  · exact Or.inl h
  · exact Or.inr ⟨hS, hT, h⟩

end Canon
