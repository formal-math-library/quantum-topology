import Canon.Other.Proofs.Lemmas.Manifold.SurfaceGluing.EdgeCount
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceGluing.Walls
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.SideEnds
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.TriangleSymmetry
import Canon.Other.Proofs.Lemmas.Skein.Triangulation.CornerCycle

/-!
# Triangulations with all vertices on the boundary

Near a marked point the corners that meet in it are joined across edges. If a turning about a
marked point of the boundary came back to itself, its corners would fill a neighbourhood of the
point without any boundary edge, but there are boundary points next to it.

## Main results

* `Canon.IdealTriangulation.not_transGen_nextCorner`: when all marked points lie on the boundary,
  no corner comes back to itself on turning about its vertex.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold

namespace Canon.IdealTriangulation

variable {S : MarkedSurface} (T : IdealTriangulation S)

/-- The ends of two sides on one edge are matched crosswise. -/
lemma sideEnd_opposite {p q : Fin T.numFaces × Fin 3} (hne : p ≠ q)
    (h : T.side p.1 p.2 = T.side q.1 q.2) :
    T.sideEnd p.1 p.2 p.2 = T.sideEnd q.1 q.2 (q.2 + 1) ∧
      T.sideEnd p.1 p.2 (p.2 + 1) = T.sideEnd q.1 q.2 q.2 ∧
      T.sideEnd p.1 p.2 p.2 ≠ T.sideEnd p.1 p.2 (p.2 + 1) := by
  refine ⟨T.sideEnd_eq_of_side_eq hne h, (T.sideEnd_eq_of_side_eq hne.symm h.symm).symm,
    fun e => ?_⟩
  rw [T.sideEnd_succ] at e
  rcases T.sideEnd_eq_zero_or_one p.1 p.2 p.2 with h' | h' <;> rw [h'] at e <;> norm_num at e

/-- At a point of an edge near the corners of two sides along it, both corners are at the same
end of the edge. -/
lemma sideEnd_eq_of_face_eq {δ : ℝ} (hδ : T.IsSmallDepth δ) {f g : Fin T.numFaces}
    {k l n m : Fin 3} (hfg : T.side g l = T.side f k) {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) (hn : 1 - δ ≤ stdTriangleCoord n (sidePath k s))
    (hm : 1 - δ ≤ stdTriangleCoord m (sidePath l t))
    (he : T.face f (sidePath k s) = T.face g (sidePath l t)) :
    (n = k ∨ n = k + 1) ∧ (m = l ∨ m = l + 1) ∧ T.sideEnd f k n = T.sideEnd g l m := by
  obtain ⟨hnk, h₁⟩ := abs_sideParam_sub_sideEnd_lt hδ (f := f) (Ioo_subset_Icc_self hs) hn
  obtain ⟨hml, h₂⟩ := abs_sideParam_sub_sideEnd_lt hδ (f := g) (Ioo_subset_Icc_self ht) hm
  have hpar : T.sideParam g l t = T.sideParam f k s := by
    refine (T.edge (T.side f k)).injOn ((T.sideParam_bijOn_and_ends g l).1.mapsTo ht)
      ((T.sideParam_bijOn_and_ends f k).1.mapsTo hs) ?_
    rw [T.edge_sideParam f k (Ioo_subset_Icc_self hs), he, ← hfg,
      T.edge_sideParam g l (Ioo_subset_Icc_self ht)]
  rw [hpar] at h₂
  refine ⟨hnk, hml, ?_⟩
  rw [abs_lt] at h₁ h₂
  rcases T.sideEnd_eq_zero_or_one f k n with a | a <;>
    rcases T.sideEnd_eq_zero_or_one g l m with b | b <;> rw [a] at h₁ ⊢ <;> rw [b] at h₂ ⊢ <;>
    linarith

/-- Two corners whose small neighbourhoods share an unmarked point are equal or follow one another
about their vertex. -/
lemma nextCorner_or_eq_of_face_eq {δ : ℝ} (hδ : T.IsSmallDepth δ) {f g : Fin T.numFaces}
    {n m : Fin 3} {z y : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ stdTriangle) (hy : y ∈ stdTriangle)
    (hn : 1 - δ ≤ stdTriangleCoord n z) (hm : 1 - δ ≤ stdTriangleCoord m y)
    (he : T.face f z = T.face g y) (hu : T.face f z ∉ S.marked) :
    (f, n) = (g, m) ∨ T.gluing.NextCorner (f, n - 1) (g, m - 1) ∨
      T.gluing.NextCorner (g, m - 1) (f, n - 1) := by
  obtain ⟨hδ₀, hδ₁, -⟩ := id hδ
  rcases mem_stdTriangle_cases hz with hi | ⟨k, hk⟩ | ⟨j, rfl⟩
  · obtain ⟨rfl, rfl⟩ := T.eq_of_face_eq_interior hy hi he.symm
    exact .inl (by rw [eq_of_half_lt_stdTriangleCoord hy (show 1 / 2 < stdTriangleCoord n y by
      linarith) (show 1 / 2 < stdTriangleCoord m y by linarith)])
  swap
  · exact absurd (T.face_vertex_mem_marked f j) hu
  obtain ⟨l, hl, hfg⟩ := T.exists_side_of_face_mem_inner hy (he ▸ (T.face_side f k).mapsTo hk)
  by_cases hsame : (f, k) = (g, l)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hsame
    obtain rfl := (T.face_side f k).injOn hk hl he
    exact .inl (by rw [eq_of_half_lt_stdTriangleCoord hy (show 1 / 2 < stdTriangleCoord n z by
      linarith) (show 1 / 2 < stdTriangleCoord m z by linarith)])
  obtain ⟨e₀, e₁, e₂⟩ := T.sideEnd_opposite (p := (f, k)) (q := (g, l)) hsame hfg.symm
  dsimp only at e₀ e₁ e₂
  rw [← sidePath_image] at hk hl
  obtain ⟨s, hs, rfl⟩ := hk
  obtain ⟨t, ht, rfl⟩ := hl
  obtain ⟨hnk, hml, hend⟩ := T.sideEnd_eq_of_face_eq hδ hfg hs ht hn hm he
  rcases hnk with rfl | rfl <;> rcases hml with rfl | rfl
  · exact absurd (hend.trans e₁.symm) e₂
  · refine .inr (.inr ⟨?_, ?_⟩)
    · show T.side f (n - 1 + 1) = T.side g (l + 1 - 1)
      rw [sub_add_cancel, add_sub_cancel_right]
      exact hfg.symm
    · simpa using hsame
  · refine .inr (.inl ⟨?_, ?_⟩)
    · show T.side g (m - 1 + 1) = T.side f (k + 1 - 1)
      rw [sub_add_cancel, add_sub_cancel_right]
      exact hfg
    · simpa using Ne.symm hsame
  · exact absurd (e₀.trans hend.symm) e₂

/-- There are boundary points of the surface, other than the point, near each boundary point. -/
lemma exists_boundary_ne_mem_nhds {p : S.carrier} (hp : p ∈ S.boundary) {N : Set S.carrier}
    (hN : N ∈ 𝓝 p) : ∃ x ∈ N, x ∈ S.boundary ∧ x ≠ p := by
  set φ := extChartAt (𝓡∂ 2) p with hφ
  set q := φ p with hq
  have hran : range (𝓡∂ 2) = {u : EuclideanSpace ℝ (Fin 2) | 0 ≤ u 0} :=
    range_modelWithCornersEuclideanHalfSpace 2
  have hq0 : q 0 = 0 := by
    have : q ∈ frontier (range (𝓡∂ 2)) := hp
    rw [hran, frontier_halfSpace 2 0 0] at this
    exact this.symm
  let e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let line : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => q + t • e
  have hline0 : ∀ t, line t 0 = 0 := fun t => by simp [line, e, hq0]
  have hlt : Tendsto line (𝓝[>] 0) (𝓝[range (𝓡∂ 2)] q) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun t => ?_⟩
    · exact ((show Continuous line by fun_prop).tendsto' 0 q (by simp [line])).mono_left
        nhdsWithin_le_nhds
    · rw [hran]; exact (hline0 t).ge
  have h₂ : φ.symm ⁻¹' N ∈ 𝓝[range (𝓡∂ 2)] q := by
    have := (continuousAt_extChartAt_symm (I := 𝓡∂ 2) p).preimage_mem_nhds
      (show N ∈ 𝓝 (φ.symm q) by rwa [φ.left_inv (mem_extChartAt_source p)])
    exact mem_nhdsWithin_of_mem_nhds this
  obtain ⟨t, ⟨htN, htT⟩, ht⟩ := (((hlt.eventually h₂).and
    (hlt.eventually (extChartAt_target_mem_nhdsWithin p))).and eventually_mem_nhdsWithin).exists
  refine ⟨φ.symm (line t), htN, ?_, fun h => ?_⟩
  · have hs : φ.symm (line t) ∈ (chartAt (EuclideanHalfSpace 2) p).source := by
      rw [← extChartAt_source (𝓡∂ 2)]; exact φ.map_target htT
    rw [MarkedSurface.boundary, ModelWithCorners.boundary, Set.mem_ofPred_eq,
      (𝓡∂ 2).isBoundaryPoint_iff_of_mem_atlas (n := 1) one_ne_zero (chart_mem_atlas _ p) hs]
    show extChartAt (𝓡∂ 2) p (φ.symm (line t)) ∈ frontier φ.target
    rw [← hφ, φ.right_inv htT]
    refine ⟨subset_closure htT, fun h => ?_⟩
    have hmem : line t ∈ frontier (range (𝓡∂ 2)) := by
      rw [hran, frontier_halfSpace 2 0 0]
      exact (hline0 t).symm
    exact hmem.2 (interior_mono (extChartAt_target_subset_range p) h)
  · have he : line t = q := by rw [← φ.right_inv htT, h]
    exact (ne_of_gt (show (0 : ℝ) < t from ht)) (by
      simpa [line, e] using congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 1) he)

/-- No corner at a boundary point comes back to itself on turning about its vertex. -/
theorem not_transGen_nextCorner_of_mem_boundary {c : Fin T.numFaces × Fin 3}
    (hb : T.face c.1 (stdTriangleVertex (c.2 + 1)) ∈ S.boundary) :
    ¬Relation.TransGen T.gluing.NextCorner c c := by
  classical
  intro hc
  set G := T.gluing
  set p := T.face c.1 (stdTriangleVertex (c.2 + 1)) with hp
  have hpm : p ∈ S.marked := T.face_vertex_mem_marked _ _
  -- the vertices of the corners in the cycle
  let K : Set (Fin T.numFaces × Fin 3) :=
    {v | Relation.ReflTransGen G.NextCorner c (v.1, v.2 - 1)}
  have hKp : ∀ d, Relation.ReflTransGen G.NextCorner c d →
      T.face d.1 (stdTriangleVertex (d.2 + 1)) = p := fun d hd => by
    induction hd with
    | refl => rfl
    | tail _ h ih => rw [← ih]; exact (T.face_vertex_eq_of_nextCorner h).symm
  obtain ⟨δ, hδ⟩ := T.exists_isSmallDepth
  obtain ⟨hδ₀, hδ₁, -⟩ := id hδ
  obtain ⟨W, hW, hWN, hWc⟩ := MarkedSurface.exists_nhds_punctured_preconnected hb
    ((T.isOpen_cuspNhd δ p).mem_nhds (T.mem_cuspNhd hδ₀ hpm))
  have hWm : ∀ x ∈ W \ {p}, x ∉ S.marked := fun x hx h => hWN hx.1 (.inl ⟨h, hx.2⟩)
  let part : Set (Fin T.numFaces × Fin 3) → Set S.carrier := fun L =>
    ⋃ v ∈ L, T.face v.1 '' {z | z ∈ stdTriangle ∧ 1 - δ ≤ stdTriangleCoord v.2 z}
  have hclosed : ∀ L, IsClosed (part L) := fun L =>
    ((toFinite L).isCompact_biUnion fun v _ =>
      (isCompact_stdTriangle.inter_right (isClosed_le continuous_const
        (continuous_stdTriangleCoord v.2))).image_of_continuousOn
          ((T.face_continuousOn v.1).mono fun z hz => hz.1)).isClosed
  set A := part K with hA
  set B := part Kᶜ with hB
  have hcov : W \ {p} ⊆ A ∪ B := fun x hx => by
    obtain ⟨f, z, hz, rfl⟩ := (T.mem_marked_or_exists_face x).resolve_left (hWm x hx)
    obtain ⟨n, -, hn⟩ := exists_corner_of_mem_cuspNhd hz (hWN hx.1)
    by_cases h : (f, n) ∈ K
    · exact .inl (mem_biUnion h ⟨z, ⟨hz, hn.le⟩, rfl⟩)
    · exact .inr (mem_biUnion (show (f, n) ∈ Kᶜ from h) ⟨z, ⟨hz, hn.le⟩, rfl⟩)
  have hdisj : ∀ x ∈ W \ {p}, x ∈ A → x ∉ B := by
    intro x hx hxA hxB
    simp only [A, B, part, mem_iUnion, exists_prop] at hxA hxB
    obtain ⟨⟨f, n⟩, hv, z, ⟨hz, hn⟩, rfl⟩ := hxA
    obtain ⟨⟨g, m⟩, hv', y, ⟨hy, hm⟩, he⟩ := hxB
    rcases T.nextCorner_or_eq_of_face_eq hδ hz hy hn hm he.symm (hWm _ hx) with e | e | e
    · exact hv' (e ▸ hv)
    · exact hv' ((G.reflTransGen_iff_of_nextCorner hc e).1 hv)
    · exact hv' ((G.reflTransGen_iff_of_nextCorner hc e).2 hv)
  -- an inner point of the first corner's face near the point
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t =>
    (1 - t) • stdTriangleVertex (c.2 + 1) +
      t • (1 / 4 : ℝ) • (stdTriangleVertex 1 + stdTriangleVertex 2)
  have hγ : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ stdTriangleInterior := by
    have key : ∀ k : Fin 3, ∀ t ∈ Ioo (0 : ℝ) 1, (1 - t) • stdTriangleVertex k +
        t • (1 / 4 : ℝ) • (stdTriangleVertex 1 + stdTriangleVertex 2) ∈ stdTriangleInterior := by
      rintro k t ⟨t₀, t₁⟩
      refine ⟨?_, ?_, ?_⟩ <;> fin_cases k <;> simp [stdTriangleVertex] <;> nlinarith
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht using key _ t ht
  have hγ0 : Tendsto γ (𝓝[>] 0) (𝓝 (stdTriangleVertex (c.2 + 1))) :=
    ((show Continuous γ by fun_prop).tendsto' 0 _ (by simp [γ])).mono_left nhdsWithin_le_nhds
  have hγp : Tendsto (fun t => T.face c.1 (γ t)) (𝓝[>] (0 : ℝ)) (𝓝 p) :=
    (T.face_continuousOn c.1 _ (stdTriangleVertex_mem _)).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hγ0, hγ.mono fun t ht => stdTriangleInterior_subset ht⟩)
  have hγc : ∀ᶠ t in 𝓝[>] (0 : ℝ), 1 - δ ≤ stdTriangleCoord (c.2 + 1) (γ t) := by
    refine (((continuous_stdTriangleCoord (c.2 + 1)).tendsto _).comp hγ0).eventually
      (Ici_mem_nhds ?_)
    rw [stdTriangleCoord_vertex, if_pos rfl]
    linarith
  obtain ⟨t, ⟨htW, htI⟩, htc⟩ := (((hγp.eventually hW).and hγ).and hγc).exists
  have hcK : (c.1, c.2 + 1) ∈ K := by
    show Relation.ReflTransGen G.NextCorner c (c.1, c.2 + 1 - 1)
    rw [add_sub_cancel_right]
  have htA : T.face c.1 (γ t) ∈ (W \ {p}) ∩ A :=
    ⟨⟨htW, fun h => T.notMem_marked c.1 _ htI (h ▸ hpm)⟩,
      mem_biUnion hcK ⟨_, ⟨stdTriangleInterior_subset htI, htc⟩, rfl⟩⟩
  -- boundary points next to the point are in the other part
  obtain ⟨x, hxW, hxb, hxp⟩ := exists_boundary_ne_mem_nhds hb hW
  have hxA : x ∉ A := by
    intro h
    simp only [A, part, mem_iUnion, exists_prop] at h
    obtain ⟨⟨f, n⟩, hv, z, ⟨hz, hn⟩, rfl⟩ := h
    rcases mem_stdTriangle_cases hz with hi | ⟨k, hk⟩ | ⟨j, rfl⟩
    · exact Set.disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary (T.face_mem_interior f hi) hxb
    · have hside := (T.face_side f k).mapsTo hk
      have hbd : (T.edge (T.side f k)).IsBoundary :=
        (T.edge _).isInterior_or_isBoundary.resolve_left fun h =>
          Set.disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary (h hside) hxb
      obtain ⟨s, hs, rfl⟩ := (sidePath_image k).symm.subset hk
      obtain ⟨hnk, -⟩ := abs_sideParam_sub_sideEnd_lt hδ (f := f) (Ioo_subset_Icc_self hs) hn
      obtain ⟨i₁, i₂⟩ := G.isInteriorEdge_of_cycle hc hv
      have hb' : G.IsBoundaryEdge (T.side f k) := (T.gluing_isBoundaryEdge_iff _).2 hbd
      have key : ¬G.IsInteriorEdge (T.side f k) := fun hi => by
        rw [TriangleGluing.IsBoundaryEdge] at hb'
        rw [TriangleGluing.IsInteriorEdge, hb'] at hi
        simp at hi
      rcases hnk with rfl | rfl
      · exact key (by rw [sub_add_cancel] at i₂; exact i₂)
      · exact key (by rw [add_sub_cancel_right] at i₁; exact i₁)
    · exact hWm _ ⟨hxW, hxp⟩ (T.face_vertex_mem_marked f j)
  obtain ⟨w, hw, hwA, hwB⟩ := isPreconnected_closed_iff.1 hWc A B (hclosed _) (hclosed _) hcov
    ⟨_, htA⟩ ⟨x, ⟨hxW, hxp⟩, (hcov ⟨hxW, hxp⟩).resolve_left hxA⟩
  exact hdisj w hw hwA hwB

/-- When all marked points lie on the boundary, no corner comes back to itself on turning about its
vertex. -/
theorem not_transGen_nextCorner (hb : S.BoundaryMarked) (c : Fin T.numFaces × Fin 3) :
    ¬Relation.TransGen T.gluing.NextCorner c c :=
  T.not_transGen_nextCorner_of_mem_boundary (hb (T.face_vertex_mem_marked _ _))

end Canon.IdealTriangulation
