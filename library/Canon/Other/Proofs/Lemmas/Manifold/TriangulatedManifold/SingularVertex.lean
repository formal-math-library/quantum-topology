import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.Smoothing.VertexCap

/-!
# Vertices of singular manifolds with manifold neighbourhoods

In a singular manifold the tetrahedra at an edge and at a triangle are as in a three-manifold. So
a vertex near which its realisation is a three-manifold has a sphere as link, whatever the links
of the other vertices are.

## Main results

* `Canon.exists_isOpen_isSimplyConnected_diff_of_isOpenEmbedding`: punctured neighbourhoods come
  from those of the manifold.
* `Canon.Triangulation.exists_bijOn_sphere_of_isSingularManifold`: the link is a sphere.
-/

open Set Metric Topology

namespace Canon

/-- A point with a neighbourhood embedded as an open set of a three-manifold has arbitrarily small
neighbourhoods that stay simply connected without it. -/
theorem exists_isOpen_isSimplyConnected_diff_of_isOpenEmbedding {X M : Type*}
    [TopologicalSpace X] [TopologicalSpace M] (hM : IsTopologicalManifoldWithBoundary 3 M)
    {W : Set X} (hW : IsOpen W) {x : X} (hx : x ∈ W) {g : W → M} (hg : IsOpenEmbedding g)
    {U : Set X} (hU : U ∈ 𝓝 x) :
    ∃ B, IsOpen B ∧ x ∈ B ∧ B ⊆ U ∧ IsSimplyConnected (B \ {x}) := by
  obtain ⟨B, hB, hxB, hBU, hsc⟩ := hM.exists_isOpen_isSimplyConnected_diff (g ⟨x, hx⟩)
    (hg.isOpenMap.image_mem_nhds (continuousAt_subtype_val.preimage_mem_nhds (x := ⟨x, hx⟩) hU))
  refine ⟨Subtype.val '' (g ⁻¹' B), hW.isOpenMap_subtype_val _ (hB.preimage hg.continuous),
    ⟨_, hxB, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨q, hq, e⟩ := hBU hp
    exact hg.injective e ▸ hq
  · have hdiff : Subtype.val '' (g ⁻¹' B) \ {x} = Subtype.val '' (g ⁻¹' B \ {⟨x, hx⟩}) := by
      rw [image_sdiff Subtype.val_injective, image_singleton]
    have himage : g '' (g ⁻¹' B \ {⟨x, hx⟩}) = B \ {g ⟨x, hx⟩} := by
      rw [image_sdiff hg.injective, image_singleton, image_preimage_eq_of_subset]
      exact fun p hp ↦ (image_subset_range g _) (hBU hp)
    have : SimplyConnectedSpace ↥(B \ {g ⟨x, hx⟩}) := hsc
    let φ₁ := hg.isEmbedding.homeomorphImage (g ⁻¹' B \ {⟨x, hx⟩})
    let φ₂ := (IsEmbedding.subtypeVal (p := (· ∈ W))).homeomorphImage (g ⁻¹' B \ {⟨x, hx⟩})
    rw [hdiff]
    exact ((φ₂.symm.trans φ₁).trans
      (Homeomorph.setCongr himage)).toHomotopyEquiv.simplyConnectedSpace

namespace Triangulation

open PLSmoothing TriangleSurface

variable {M : Type*} [TopologicalSpace M] (T : Triangulation M)

open scoped Classical in
/-- In a singular manifold two tetrahedra meet at each triangle. -/
theorem card_tetsAt_eq_two_of_isSingularManifold
    (hS : SimplicialComplex.IsSingularManifold T.complex) {F : Finset (Fin T.numVertices)}
    (hF : F ∈ T.complex.faces) (hFc : F.card = 3) : (T.tetraComplex.tetsAt F).card = 2 := by
  rw [← T.ncard_linkVertices_eq_card_tetsAt hFc, hS.triangle_link F hF hFc]

open scoped Classical in
/-- In a singular manifold the tetrahedra round an edge are joined through triangles on it. -/
theorem reflTransGen_adjAround_of_isSingularManifold
    (hS : SimplicialComplex.IsSingularManifold T.complex) {e a b : Finset (Fin T.numVertices)}
    (he : e ∈ T.complex.faces) (hec : e.card = 2) (ha : a ∈ T.tetraComplex.tets) (hea : e ⊆ a)
    (hb : b ∈ T.tetraComplex.tets) (heb : e ⊆ b) :
    Relation.ReflTransGen (AdjAround T.geometricComplex 3 (e.map unitVertex))
      (a.map unitVertex) (b.map unitVertex) := by
  have hstep : ∀ {s t} (u : Fin T.numVertices), u ∉ e → s ∈ T.tetraComplex.tets → e ⊆ s → u ∈ s →
      t ∈ T.tetraComplex.tets → e ⊆ t → u ∈ t →
      Relation.ReflTransGen (AdjAround T.geometricComplex 3 (e.map unitVertex))
        (s.map unitVertex) (t.map unitVertex) := by
    intro s t u hu hs hes hus ht het hut
    rcases eq_or_ne s t with rfl | hne
    · exact .refl
    obtain ⟨hsf, hsc⟩ := T.mem_tets.1 hs
    obtain ⟨htf, htc⟩ := T.mem_tets.1 ht
    have h3 : (insert u e).card ≤ (s ∩ t).card := Finset.card_le_card
      (Finset.insert_subset (Finset.mem_inter.2 ⟨hus, hut⟩) (Finset.subset_inter hes het))
    have h4 : (s ∩ t).card < 4 := by
      by_contra! h
      exact hne ((Finset.eq_of_subset_of_card_le Finset.inter_subset_left (hsc.trans_le h)).symm.trans
        (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (htc.trans_le h)))
    rw [Finset.card_insert_of_notMem hu, hec] at h3
    exact .single ⟨⟨T.map_mem_faces_geometricComplex.2 hsf, Finset.map_subset_map.2 hes,
        by rw [Finset.card_map, hsc]⟩, ⟨T.map_mem_faces_geometricComplex.2 htf,
        Finset.map_subset_map.2 het, by rw [Finset.card_map, htc]⟩,
      by rw [← Finset.map_inter, Finset.card_map]; omega⟩
  obtain ⟨u, hua, hue⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show e.card < a.card by rw [hec, (T.mem_tets.1 ha).2]; norm_num)
  obtain ⟨w, hwb, hwe⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show e.card < b.card by rw [hec, (T.mem_tets.1 hb).2]; norm_num)
  have hlink : ∀ {t} {u : Fin T.numVertices}, t ∈ T.tetraComplex.tets → e ⊆ t → u ∈ t → u ∉ e →
      u ∈ SimplicialComplex.linkVertices T.complex e := fun ht het hut hue ↦
    ⟨hue, mem_faces_of_subset_tet ht (Finset.insert_subset hut het) (Finset.insert_nonempty _ _)⟩
  obtain ⟨p⟩ := (hS.edge_link_connected e he hec).preconnected
    ⟨u, hlink ha hea hua hue⟩ ⟨w, hlink hb heb hwb hwe⟩
  suffices ∀ {x y : SimplicialComplex.linkVertices T.complex e},
      (SimplicialComplex.linkGraph T.complex e).Walk x y →
      ∀ {s t}, s ∈ T.tetraComplex.tets → e ⊆ s → x.1 ∈ s → t ∈ T.tetraComplex.tets → e ⊆ t →
        y.1 ∈ t → Relation.ReflTransGen (AdjAround T.geometricComplex 3 (e.map unitVertex))
          (s.map unitVertex) (t.map unitVertex) from this p ha hea hua hb heb hwb
  intro x y q
  induction q with
  | @nil x => exact fun hs hes hxs ht het hxt ↦ hstep x.1 x.2.1 hs hes hxs ht het hxt
  | @cons x z y hxz q ih =>
    intro s t hs hes hxs ht het hyt
    obtain ⟨hne, hf⟩ := (SimpleGraph.fromRel_adj _ _ _).1 hxz
    have hf' : insert x.1 (insert z.1 e) ∈ T.complex.faces := hf.elim id fun h ↦ by
      rwa [Finset.insert_comm]
    have hm : insert x.1 (insert z.1 e) ∈ T.tetraComplex.tets := T.mem_tets.2 ⟨hf', by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem z.2.1, hec]
      simpa [x.2.1] using fun h ↦ hne (Subtype.ext h)⟩
    have hem : e ⊆ insert x.1 (insert z.1 e) :=
      (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
    exact (hstep x.1 x.2.1 hs hes hxs hm hem (Finset.mem_insert_self _ _)).trans
      (ih hm hem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) ht het hyt)

open scoped Classical in
/-- A vertex of a singular manifold with arbitrarily small neighbourhoods that stay simply
connected without it is one near which the complex is a three-manifold. -/
theorem isManifoldVertex_of_isSingularManifold
    (hS : SimplicialComplex.IsSingularManifold T.complex) {v : Fin T.numVertices}
    (hsc : ∀ U ∈ 𝓝 (⟨Pi.single v 1, single_mem _ v⟩ : geometricRealization T.complex),
      ∃ B, IsOpen B ∧ ⟨Pi.single v 1, single_mem _ v⟩ ∈ B ∧ B ⊆ U ∧
        IsSimplyConnected (B \ {⟨Pi.single v 1, single_mem _ v⟩})) :
    IsManifoldVertex T.finite_faces_geometricComplex (unitVertex v) := by
  have hge : ∀ {s}, s ∈ T.complex.faces → 2 ≤ s.card → ∃ t ∈ T.tetraComplex.tets, s ⊆ t := by
    intro s hs h2
    obtain ⟨F, hF, hsF, hFc⟩ :
        ∃ F ∈ T.complex.faces, s ⊆ F ∧ 3 ≤ F.card := by
      rcases h2.eq_or_lt with h | h
      · obtain ⟨⟨u, hu⟩⟩ := (hS.edge_link_connected s hs h.symm).nonempty
        exact ⟨insert u s, hu.2, Finset.subset_insert _ _,
          by rw [Finset.card_insert_of_notMem hu.1]; omega⟩
      · exact ⟨s, hs, subset_rfl, h⟩
    rcases hFc.eq_or_lt with h | h
    · obtain ⟨t, ht⟩ := Finset.card_pos.1
        (show 0 < (T.tetraComplex.tetsAt F).card by
          rw [T.card_tetsAt_eq_two_of_isSingularManifold hS hF h.symm]; norm_num)
      exact ⟨t, (Finset.mem_filter.1 ht).1, hsF.trans (Finset.mem_filter.1 ht).2⟩
    · exact ⟨F, T.mem_tets.2 ⟨hF, le_antisymm (hS.card_le F hF) h⟩, hsF⟩
  have hedge : ∃ w, w ≠ v ∧ {v, w} ∈ T.complex.faces := by
    obtain ⟨B, -, -, hBU, hsc'⟩ := hsc _ ((isOpen_vertexStar (K := T.complex) (v := v)).mem_nhds
      (show 0 < (Pi.single v 1 : _ → ℝ) v by simp))
    have : SimplyConnectedSpace ↥(B \ {⟨Pi.single v 1, single_mem _ v⟩}) := hsc'
    obtain ⟨⟨y, hyB, hyv⟩⟩ := (inferInstance : Nonempty ↥(B \ {⟨Pi.single v 1, single_mem _ v⟩}))
    have hyv0 : 0 < y.1 v := hBU hyB
    obtain ⟨w, hwv, hw⟩ : ∃ w, w ≠ v ∧ 0 < y.1 w := by
      by_contra! h
      refine hyv (Subtype.ext (funext fun u ↦ ?_))
      have h0 : ∀ u, u ≠ v → y.1 u = 0 := fun u hu ↦ (h u hu).antisymm (nonneg_of_mem y.2 u)
      show y.1 u = (Pi.single v 1 : _ → ℝ) u
      rcases eq_or_ne u v with rfl | hu
      · rw [Pi.single_eq_same, ← sum_eq_one_of_mem y.2,
          Finset.sum_eq_single u (fun b _ hb ↦ h0 b hb) (by simp)]
      · rw [Pi.single_eq_of_ne hu, h0 u hu]
    exact ⟨w, hwv, (T.complex.isRelLowerSet_faces (positiveSupport_mem_faces y.2)).2
      (Finset.insert_subset (mem_positiveSupport.2 hyv0)
        (Finset.singleton_subset_iff.2 (mem_positiveSupport.2 hw))) (Finset.insert_nonempty _ _)⟩
  refine ⟨fun q hq hvq ↦ ?_, fun r hr _ hrc ↦ ?_, fun w hvw he a ha hea b hb heb ↦ ?_,
    fun x hx U hU ↦ ?_⟩
  · obtain ⟨s, hs, rfl⟩ := T.mem_faces_geometricComplex.1 hq
    rw [Finset.mem_map' unitVertex] at hvq
    obtain ⟨t, ht, hst⟩ : ∃ t ∈ T.tetraComplex.tets, s ⊆ t := by
      rcases (Nat.one_le_iff_ne_zero.2 (Finset.card_ne_zero_of_mem hvq)).eq_or_lt with h | h
      · obtain ⟨w, hwv, hw⟩ := hedge
        obtain ⟨t, ht, hsub⟩ := hge hw (by rw [Finset.card_pair hwv.symm])
        obtain ⟨u, rfl⟩ := Finset.card_eq_one.1 h.symm
        rw [Finset.mem_singleton] at hvq
        subst hvq
        exact ⟨t, ht, Finset.singleton_subset_iff.2 (hsub (Finset.mem_insert_self _ _))⟩
      · exact hge hs h
    exact ⟨t.map unitVertex, by rw [T.topFaces_geometricComplex]; exact Finset.mem_image_of_mem _ ht,
      Finset.map_subset_map.2 hst⟩
  · obtain ⟨F, hF, rfl⟩ := T.mem_faces_geometricComplex.1 hr
    rw [Finset.card_map] at hrc
    exact (T.degree_topFaces_map (s := F)).trans_le
      (T.card_tetsAt_eq_two_of_isSingularManifold hS hF hrc).le
  · obtain ⟨e, hef, hew⟩ := T.mem_faces_geometricComplex.1 he
    rw [T.topFaces_geometricComplex, Finset.mem_image] at ha hb
    obtain ⟨a, ha, rfl⟩ := ha
    obtain ⟨b, hb, rfl⟩ := hb
    rw [← hew] at hea heb ⊢
    refine T.reflTransGen_adjAround_of_isSingularManifold hS hef ?_ ha
      (Finset.map_subset_map.1 hea) hb (Finset.map_subset_map.1 heb)
    rw [← Finset.card_map unitVertex, hew, Finset.card_pair hvw]
  · let φ := Homeomorph.setCongr T.space_geometricComplex
    have hφx : φ x = ⟨Pi.single v 1, single_mem _ v⟩ := Subtype.ext hx
    obtain ⟨B, hB, hxB, hBU, hsc'⟩ := hsc (φ.symm ⁻¹' U)
      (hφx ▸ φ.symm.continuous.continuousAt.preimage_mem_nhds (by rwa [φ.symm_apply_apply]))
    refine ⟨φ ⁻¹' B, hB.preimage φ.continuous, show φ x ∈ B by rw [hφx]; exact hxB,
      fun y hy ↦ φ.symm_apply_apply y ▸ hBU hy, ?_⟩
    have : SimplyConnectedSpace ↥(B \ {⟨Pi.single v 1, single_mem _ v⟩}) := hsc'
    exact (φ.sets (s := φ ⁻¹' B \ {x}) (t := B \ {⟨Pi.single v 1, single_mem _ v⟩}) (by
      rw [preimage_sdiff, ← hφx, ← image_singleton,
        φ.preimage_image])).toHomotopyEquiv.simplyConnectedSpace

/-- In a singular manifold a vertex with arbitrarily small neighbourhoods that stay simply
connected without it has its link carried continuously and bijectively onto the unit sphere. -/
theorem exists_bijOn_sphere_of_isSingularManifold
    (hS : SimplicialComplex.IsSingularManifold T.complex) {v : Fin T.numVertices}
    (hsc : ∀ U ∈ 𝓝 (⟨Pi.single v 1, single_mem _ v⟩ : geometricRealization T.complex),
      ∃ B, IsOpen B ∧ ⟨Pi.single v 1, single_mem _ v⟩ ∈ B ∧ B ⊆ U ∧
        IsSimplyConnected (B \ {⟨Pi.single v 1, single_mem _ v⟩})) :
    ∃ θ : (Fin T.numVertices → ℝ) → EuclideanSpace ℝ (Fin 3),
      ContinuousOn θ (vertexLink T.complex v) ∧
        BijOn θ (vertexLink T.complex v) (sphere 0 1) := by
  classical
  exact T.exists_bijOn_sphere_of_isManifoldVertex (T.isManifoldVertex_of_isSingularManifold hS hsc)
    (T.boundary_linkTriangles_eq_empty
      (fun _ hF hFc ↦ T.card_tetsAt_eq_two_of_isSingularManifold hS hF hFc) v)

end Triangulation

end Canon
