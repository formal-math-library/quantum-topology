import Canon.Other.Proofs.Lemmas.Manifold.SurfaceGluing.LiftExtension
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceGluing.EdgeCount
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.TriangleCount
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.FaceLift
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.TriangleInverse
import Canon.Other.Proofs.Lemmas.Skein.StateSumComposition

/-!
# The piece over a face

For a surface cut into ideal triangles along the edges of a triangulation, every face is lifted
to one piece, one piece for each face: the truncated triangle maps to the piece, its open sides
into the three edges of the piece.

## Main results

* `Canon.SurfaceGluing.exists_piece_over_face`: the piece and the lift of a face.
* `Canon.SurfaceGluing.mem_openFace_of_piece_over_face`: the interior of that piece lies over it.
-/

noncomputable section

open Set Filter Function
open scoped Manifold Topology

namespace Canon

/-- Every edge of a triangulation of an ideal triangle is a boundary edge. -/
theorem MarkedSurface.IsIdealTriangle.edge_isBoundary {S : MarkedSurface} (h : S.IsIdealTriangle)
    (T : IdealTriangulation S) (e : Fin T.numEdges) :
    (T.edge e).IsBoundary := by
  classical
  obtain ⟨hF, hinj⟩ := h.numFaces_eq_one_and_side_injective T
  have hsurj : ∀ i, ∃ n, T.side ⟨0, by omega⟩ n = i := fun i => by
    obtain ⟨⟨f, n⟩, hn⟩ := T.exists_side_eq i
    exact ⟨n, by rw [show (⟨0, by omega⟩ : Fin T.numFaces) = f from Fin.ext (by omega)]
                 exact hn⟩
  have hE : T.numEdges = 3 := by
    have := Fintype.card_of_bijective (f := T.side ⟨0, by omega⟩) ⟨hinj _, hsurj⟩
    simpa using this.symm
  have huniv : {i | (T.edge i).IsBoundary} = Set.univ :=
    Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
      (by simpa [hE] using h.three_le_ncard_boundary T)
  exact huniv.symm.subset (Set.mem_univ e)

namespace SurfaceGluing

variable {S : MarkedSurface} {G : SurfaceGluing S} {T : IdealTriangulation S}
  {Tp : ∀ k, IdealTriangulation (G.piece k)} {π : ∀ k, Fin (Tp k).numEdges → Fin T.numEdges}
  (htri : ∀ k, (G.piece k).IsIdealTriangle) (hG : G.IsCompatible T Tp π)
include htri hG

omit htri in
/-- A point of an edge of a piece lies over the edge of the surface. -/
lemma proj_mem_inner {k : Fin G.numPieces} {z : (G.piece k).punctured} {e : Fin (Tp k).numEdges}
    (hz : (z : (G.piece k).carrier) ∈ ((Tp k).edge e).inner) :
    (G.proj k z : S.carrier) ∈ (T.edge (π k e)).inner :=
  (hG.1 k e).subset ⟨z, hz, rfl⟩

omit hG in
/-- Every edge of a piece is a boundary edge. -/
lemma edge_isBoundary (k : Fin G.numPieces) (e : Fin (Tp k).numEdges) :
    ((Tp k).edge e).IsBoundary :=
  (htri k).edge_isBoundary (Tp k) e

/-- Every interior edge of the surface is cut. -/
lemma exists_cut {i : Fin T.numEdges} (hi : (T.edge i).IsInterior) :
    ∃ c, (G.cutArc c).inner = (T.edge i).inner := by
  obtain ⟨k, e, rfl⟩ := hG.2.1 i
  obtain ⟨x, hx⟩ := ((Tp k).edge e).inner_nonempty
  have hxm : x ∈ (G.piece k).punctured := by
    obtain ⟨t, ht, rfl⟩ := hx
    exact ((Tp k).edge e).notMem_marked t ht
  have hy := proj_mem_inner hG (z := ⟨x, hxm⟩) hx
  have hxb : (𝓡∂ 2).IsBoundaryPoint (⟨x, hxm⟩ : (G.piece k).punctured) :=
    (𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.2 (edge_isBoundary (Tp := Tp) htri k e hx)
  by_cases hoff : G.proj k ⟨x, hxm⟩ ∈ G.offCut
  · exact absurd ((𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1
      (isBoundaryPoint_proj hxb hoff)) fun hb =>
      (𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left (hi hy) hb
  · obtain ⟨c, hc⟩ := not_forall_not.1 hoff
    obtain ⟨j, hj⟩ := hG.2.2 c
    obtain rfl : j = π k e := by
      by_contra h
      exact (T.edge_disjoint h).notMem_of_mem_left (hj ▸ hc) hy
    exact ⟨c, hj⟩

omit htri in
/-- Off the edges is off the cuts. -/
lemma mem_offCut_of_notMem_skeleton {y : S.punctured} (h : (y : S.carrier) ∉ T.skeleton) :
    y ∈ G.offCut := fun c hc => h <| by
  obtain ⟨i, hi⟩ := hG.2.2 c
  exact Or.inr (mem_iUnion.2 ⟨i, hi ▸ hc⟩)

omit htri hG in
/-- A point of a piece is on an edge exactly if it lies over the edges, and is interior else. -/
lemma exists_edge_or_offCut (k : Fin G.numPieces) (z : (G.piece k).punctured) :
    (∃ e, (z : (G.piece k).carrier) ∈ ((Tp k).edge e).inner) ∨
      G.proj k z ∈ G.offCut ∧ ∃ f, (z : (G.piece k).carrier) ∈ (Tp k).openFace f := by
  rcases (Tp k).cover z.1 with h | h | ⟨f, hf⟩
  · exact absurd h z.2
  · exact Or.inl h
  · refine Or.inr ⟨fun c hc => ?_, f, hf⟩
    obtain ⟨v, hv, hvz⟩ := hf
    exact (𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left
      (hvz ▸ (Tp k).face_mem_interior f hv) ((G.fibre_cut _ ⟨c, hc⟩).2 ⟨k, z⟩ rfl)

/-- The open face of a piece lies off the edges. -/
lemma notMem_skeleton_of_openFace {k : Fin G.numPieces} {z : (G.piece k).punctured}
    {f : Fin (Tp k).numFaces} (hz : (z : (G.piece k).carrier) ∈ (Tp k).openFace f)
    (hoff : G.proj k z ∈ G.offCut) : (G.proj k z : S.carrier) ∉ T.skeleton := by
  rintro (hs | hs)
  · exact (G.proj k z).2 hs
  obtain ⟨i, hi⟩ := mem_iUnion.1 hs
  rcases (T.edge i).isInterior_or_isBoundary with hint | hb
  · obtain ⟨c, hc⟩ := exists_cut htri hG hint
    exact hoff c (hc ▸ hi)
  · obtain ⟨v, hv, hvz⟩ := hz
    have h := G.isInteriorPoint_proj (k := k) (x := z)
      ((𝓡∂ 2).isInteriorPoint_iff_isInteriorPoint_val.2 (hvz ▸ (Tp k).face_mem_interior f hv))
    exact (𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left
      ((𝓡∂ 2).isInteriorPoint_iff_isInteriorPoint_val.1 h) (hb hi)

/-- The open face of a piece lies over one open face. -/
lemma exists_face_over (k : Fin G.numPieces) : ∃ f, ∀ z : (G.piece k).punctured,
    (G.proj k z : S.carrier) ∉ T.skeleton → (G.proj k z : S.carrier) ∈ T.openFace f := by
  obtain ⟨hF, -⟩ := (htri k).numFaces_eq_one_and_side_injective (Tp k)
  set f₀ : Fin (Tp k).numFaces := ⟨0, by omega⟩
  set U : Set (G.piece k).punctured := Subtype.val ⁻¹' (Tp k).openFace f₀
  have hU : IsPreconnected U :=
    ((Tp k).isPreconnected_openFace f₀).preimage_of_isOpenMap Subtype.val_injective
      ((G.piece k).punctured.2.isOpenMap_subtype_val) fun x hx => by
        obtain ⟨v, hv, rfl⟩ := hx
        exact ⟨⟨_, (Tp k).notMem_marked f₀ v hv⟩, rfl⟩
  obtain ⟨x, hx⟩ := (Tp k).openFace_nonempty f₀
  have hxm : x ∈ (G.piece k).punctured := by
    obtain ⟨v, hv, rfl⟩ := hx
    exact (Tp k).notMem_marked f₀ v hv
  have hoff : ∀ z ∈ U, (G.proj k z : S.carrier) ∉ T.skeleton := fun z hz => by
    rcases exists_edge_or_offCut (Tp := Tp) k z with ⟨e, he⟩ | h
    · exact absurd hz (((Tp k).edge_face_disjoint e f₀).notMem_of_mem_left he)
    · exact notMem_skeleton_of_openFace htri hG hz h.1
  obtain ⟨f, hf⟩ := T.exists_subset_openFace
    (hU.image (fun z => (G.proj k z : S.carrier))
      (continuous_subtype_val.comp (G.proj_contMDiff k).continuous).continuousOn)
    (Nonempty.image _ ⟨⟨x, hxm⟩, hx⟩) (disjoint_left.2 fun _ ⟨z, hz, e⟩ =>
      e ▸ hoff z hz)
  refine ⟨f, fun z hz => ?_⟩
  rcases exists_edge_or_offCut (Tp := Tp) k z with ⟨e, he⟩ | ⟨-, f', hf'⟩
  · exact absurd (show (G.proj k z : S.carrier) ∈ T.skeleton from
      Or.inr (mem_iUnion.2 ⟨_, proj_mem_inner hG he⟩)) hz
  · rw [show f' = f₀ from Fin.ext (by omega)] at hf'
    exact hf ⟨z, hf', rfl⟩

/-- A face lifts to one piece, continuously up to its sides, and the three open sides go into the
three edges of the piece. -/
theorem exists_piece_over_face (f : Fin T.numFaces) :
    ∃ k, ∃ ψ : EuclideanSpace ℝ (Fin 2) → (G.piece k).punctured,
      ∃ E : Fin 3 → Fin (Tp k).numEdges, ContinuousOn ψ truncatedTriangle ∧
        (∀ z ∈ truncatedTriangle, (G.proj k (ψ z) : S.carrier) = T.face f z) ∧ Bijective E ∧
        ∀ m, π k (E m) = T.side f m ∧
          ∀ z ∈ stdTriangleSide m, (ψ z : (G.piece k).carrier) ∈ ((Tp k).edge (E m)).inner := by
  classical
  obtain ⟨x₀, hx₀⟩ := T.openFace_nonempty f
  have : Nonempty S.punctured := by
    obtain ⟨v, hv, rfl⟩ := hx₀
    exact ⟨⟨_, T.notMem_marked f v hv⟩⟩
  let φ : EuclideanSpace ℝ (Fin 2) → S.punctured := fun z =>
    if h : T.face f z ∈ S.punctured then ⟨_, h⟩ else Classical.arbitrary _
  have hφ : ∀ z ∈ truncatedTriangle, (φ z : S.carrier) = T.face f z := fun z hz => by
    have h : T.face f z ∈ S.punctured := fun h => hz.2 ((T.face_mem_marked_iff hz.1).1 h)
    simp [φ, h]
  have hφc : ContinuousOn φ truncatedTriangle := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    exact ((T.face_continuousOn f).mono fun z hz => hz.1).congr hφ
  have hskel : ∀ z ∈ stdTriangleInterior, (φ z : S.carrier) ∉ T.skeleton := fun z hz h =>
    (T.disjoint_openFace_skeleton f).notMem_of_mem_left
      ⟨z, hz, (hφ z (stdTriangleInterior_subset_truncatedTriangle hz)).symm⟩ h
  have hoff : ∀ z ∈ stdTriangleInterior, φ z ∈ G.offCut := fun z hz =>
    mem_offCut_of_notMem_skeleton hG (hskel z hz)
  have hIc : Convex ℝ stdTriangleInterior := interior_stdTriangle ▸ convex_stdTriangle.interior
  have hdense : truncatedTriangle ⊆ closure stdTriangleInterior :=
    fun z hz => stdTriangle_subset_closure_interior hz.1
  have hne : stdTriangleInterior.Nonempty := by
    obtain ⟨v, hv, -⟩ := hx₀
    exact ⟨v, hv⟩
  obtain ⟨k, ψ, hψc, hψ⟩ := G.exists_lift_extend stdTriangleInterior_subset_truncatedTriangle
    hdense hIc.isPreconnected hne (fun z _ U hU => by
      obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
      exact ⟨Metric.ball z ε, Metric.ball_mem_nhds z hε, hεU,
        ((convex_ball z ε).inter hIc).isPreconnected⟩) hφc hoff
  have hproj : ∀ z ∈ truncatedTriangle, (G.proj k (ψ z) : S.carrier) = T.face f z := fun z hz =>
    (congrArg Subtype.val (hψ z hz)).trans (hφ z hz)
  -- each side goes into one edge
  have hside : ∀ m, ∃ e, π k e = T.side f m ∧
      ∀ z ∈ stdTriangleSide m, (ψ z : (G.piece k).carrier) ∈ ((Tp k).edge e).inner := by
    intro m
    have hcut : ∀ z ∈ stdTriangleSide m, ∃ e, π k e = T.side f m ∧
        (ψ z : (G.piece k).carrier) ∈ ((Tp k).edge e).inner := fun z hz => by
      have hy : (G.proj k (ψ z) : S.carrier) ∈ (T.edge (T.side f m)).inner :=
        hproj z (stdTriangleSide_subset_truncatedTriangle m hz) ▸ (T.face_side f m).mapsTo hz
      rcases exists_edge_or_offCut (Tp := Tp) k (ψ z) with ⟨e, he⟩ | ⟨ho, g, hg⟩
      · refine ⟨e, ?_, he⟩
        by_contra h
        exact (T.edge_disjoint h).notMem_of_mem_left (proj_mem_inner hG he) hy
      · exact absurd (show (G.proj k (ψ z) : S.carrier) ∈ T.skeleton from
          Or.inr (mem_iUnion.2 ⟨_, hy⟩)) (notMem_skeleton_of_openFace htri hG hg ho)
    obtain ⟨a, ha⟩ : (stdTriangleSide m).Nonempty :=
      ⟨_, ⟨1 / 2, 1 / 2, one_half_pos, one_half_pos, by norm_num, rfl⟩⟩
    obtain ⟨e, he, hea⟩ := hcut a ha
    refine ⟨e, he, fun z hz => ?_⟩
    have hC : IsPreconnected ((fun z => (ψ z : (G.piece k).carrier)) '' stdTriangleSide m) :=
      (convex_openSegment _ _).isPreconnected.image _ (continuous_subtype_val.comp_continuousOn
        (hψc.mono (stdTriangleSide_subset_truncatedTriangle m)))
    by_contra hn
    obtain ⟨e', -, he'⟩ := hcut z hz
    -- the other edges are closed away from the marked points
    have hclosed : ∀ e, IsClosed (((Tp k).edge e).image) := fun e =>
      (isCompact_Icc.image_of_continuousOn ((Tp k).edge e).continuousOn).isClosed
    obtain ⟨w, hw, hw1, hw2⟩ := isPreconnected_closed_iff.1 hC _
      (⋃ j ∈ ({e}ᶜ : Set _), ((Tp k).edge j).image) (hclosed e)
      ((toFinite _).isClosed_biUnion fun j _ => hclosed j)
      (by
        rintro _ ⟨w, hw, rfl⟩
        obtain ⟨j, -, hj⟩ := hcut w hw
        obtain ⟨t, ht, htj⟩ := hj
        by_cases h : j = e
        · exact Or.inl ⟨t, Ioo_subset_Icc_self ht, h ▸ htj⟩
        · exact Or.inr (mem_biUnion h ⟨t, Ioo_subset_Icc_self ht, htj⟩))
      (by
        obtain ⟨t, ht, hte⟩ := hea
        exact ⟨_, mem_image_of_mem _ ha, t, Ioo_subset_Icc_self ht, hte⟩)
      (by
        obtain ⟨t, ht, hte⟩ := he'
        refine ⟨_, mem_image_of_mem _ hz, mem_biUnion (show e' ∈ ({e}ᶜ : Set _) from ?_)
          ⟨t, Ioo_subset_Icc_self ht, hte⟩⟩
        exact fun h => hn (h ▸ ⟨t, ht, hte⟩))
    obtain ⟨j, hje, hwj⟩ := mem_iUnion₂.1 hw2
    obtain ⟨u, -, hu⟩ := hw
    have hin : ∀ i, w ∈ ((Tp k).edge i).image → w ∈ ((Tp k).edge i).inner := by
      rintro i ⟨t, ht, htw⟩
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | h
      · exact absurd (htw ▸ ((Tp k).edge i).zero_mem) (hu ▸ (ψ u).2)
      · exact absurd (htw ▸ ((Tp k).edge i).one_mem) (hu ▸ (ψ u).2)
      · exact ⟨t, h, htw⟩
    exact ((Tp k).edge_disjoint hje).notMem_of_mem_left (hin j hwj) (hin e hw1)
  choose E hEπ hE using hside
  refine ⟨k, ψ, E, hψc, hproj, ?_, fun m => ⟨hEπ m, hE m⟩⟩
  -- every edge of the piece is reached
  obtain ⟨hF, hinj⟩ := (htri k).numFaces_eq_one_and_side_injective (Tp k)
  set f₀ : Fin (Tp k).numFaces := ⟨0, by omega⟩
  have hcard : Fintype.card (Fin 3) = Fintype.card (Fin (Tp k).numEdges) :=
    Fintype.card_of_bijective (f := (Tp k).side f₀) ⟨hinj _, fun i => by
      obtain ⟨⟨g, n⟩, hn⟩ := (Tp k).exists_side_eq i
      exact ⟨n, by rw [show f₀ = g from Fin.ext (by omega)]; exact hn⟩⟩
  refine (Fintype.bijective_iff_surjective_and_card E).2 ⟨fun e => ?_, hcard⟩
  obtain ⟨fk, hfk⟩ := exists_face_over htri hG k
  have hfk' : fk = f := by
    obtain ⟨v, hv⟩ := hne
    have hv' := stdTriangleInterior_subset_truncatedTriangle hv
    have h := hfk (ψ v) (by rw [hψ v hv']; exact hskel v hv)
    rw [hproj v hv'] at h
    obtain ⟨w, hw, hwv⟩ := h
    exact (T.eq_of_face_eq_interior (stdTriangleInterior_subset hw) hv hwv).1
  subst hfk'
  obtain ⟨x, hx⟩ := ((Tp k).edge e).inner_nonempty
  obtain ⟨⟨g, n⟩, hgn⟩ := (Tp k).exists_side_eq e
  obtain rfl : g = f₀ := Fin.ext (by omega)
  obtain ⟨a, ha, hax⟩ := ((Tp k).face_side f₀ n).surjOn (hgn.symm ▸ hx)
  have hxm : x ∈ (G.piece k).punctured := by
    obtain ⟨t, ht, rfl⟩ := hx
    exact ((Tp k).edge e).notMem_marked t ht
  have : (𝓝[stdTriangleInterior] a).NeBot := mem_closure_iff_nhdsWithin_neBot.1
    (stdTriangle_subset_closure_interior (stdTriangleSide_subset n ha))
  -- the points of the face over those of the piece
  set X : EuclideanSpace ℝ (Fin 2) → (G.piece k).punctured := fun v =>
    if h : (Tp k).face f₀ v ∈ (G.piece k).punctured then ⟨_, h⟩ else ⟨x, hxm⟩
  have hXval : ∀ v ∈ stdTriangleInterior, (X v : (G.piece k).carrier) = (Tp k).face f₀ v :=
    fun v hv => by
      have h : (Tp k).face f₀ v ∈ (G.piece k).punctured := (Tp k).notMem_marked f₀ v hv
      simp [X, h]
  have hXt : Tendsto X (𝓝[stdTriangleInterior] a) (𝓝 ⟨x, hxm⟩) := by
    rw [tendsto_subtype_rng]
    refine (((Tp k).face_continuousOn f₀ a (stdTriangleSide_subset n ha)).mono
      stdTriangleInterior_subset).tendsto.congr' ?_ |>.trans (by rw [hax])
    filter_upwards [self_mem_nhdsWithin] with v hv using (hXval v hv).symm
  have hXoff : ∀ v ∈ stdTriangleInterior, (G.proj k (X v) : S.carrier) ∉ T.skeleton :=
    fun v hv => by
      rcases exists_edge_or_offCut (Tp := Tp) k (X v) with ⟨j, hj⟩ | h
      · exact absurd ⟨v, hv, (hXval v hv).symm⟩
          (((Tp k).edge_face_disjoint j f₀).notMem_of_mem_left hj)
      · exact notMem_skeleton_of_openFace htri hG ⟨v, hv, (hXval v hv).symm⟩ h.1
  have hz : ∀ v ∈ stdTriangleInterior, ∃ z ∈ stdTriangleInterior, ψ z = X v := fun v hv => by
    obtain ⟨z, hz, hzv⟩ := hfk (X v) (hXoff v hv)
    have hz' := stdTriangleInterior_subset_truncatedTriangle hz
    exact ⟨z, hz, eq_of_proj_eq_same (Subtype.ext ((hproj z hz').trans hzv))
      (by rw [hψ z hz']; exact hoff z hz)⟩
  choose! Z hZ hZX using hz
  obtain ⟨zs, hzs, hcl⟩ := isCompact_stdTriangle.exists_mapClusterPt (u := Z)
    (f := 𝓝[stdTriangleInterior] a) (le_principal_iff.2 (mem_map.2 (by
      filter_upwards [self_mem_nhdsWithin] with v hv using stdTriangleInterior_subset (hZ v hv))))
  -- over the limit the face map takes the value of the edge point
  have hT : MapClusterPt (T.face fk zs) (𝓝[stdTriangleInterior] a) fun v => T.face fk (Z v) :=
    hcl.tendsto_comp' ((T.face_continuousOn fk zs hzs).tendsto.mono_left (inf_le_inf_left _
      (le_principal_iff.2 (mem_map.2 (by
        filter_upwards [self_mem_nhdsWithin] with v hv using
          stdTriangleInterior_subset (hZ v hv))))))
  have hlim : Tendsto (fun v => T.face fk (Z v)) (𝓝[stdTriangleInterior] a)
      (𝓝 (G.proj k ⟨x, hxm⟩ : S.carrier)) := by
    refine (((continuous_subtype_val.comp (G.proj_contMDiff k).continuous).tendsto _).comp
      hXt).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with v hv
    show (G.proj k (X v) : S.carrier) = _
    rw [← hZX v hv, hproj _ (stdTriangleInterior_subset_truncatedTriangle (hZ v hv))]
  have hface : T.face fk zs = (G.proj k ⟨x, hxm⟩ : S.carrier) :=
    eq_of_nhds_neBot (hT.clusterPt.mono hlim)
  have hzt : zs ∈ truncatedTriangle :=
    ⟨hzs, fun h => (G.proj k ⟨x, hxm⟩).2 (hface ▸ (T.face_mem_marked_iff hzs).2 h)⟩
  have hψz : ψ zs = ⟨x, hxm⟩ := by
    have h1 : MapClusterPt (ψ zs) (𝓝[stdTriangleInterior] a) fun v => ψ (Z v) :=
      hcl.tendsto_comp' ((hψc zs hzt).tendsto.mono_left (inf_le_inf_left _
        (le_principal_iff.2 (mem_map.2 (by
          filter_upwards [self_mem_nhdsWithin] with v hv using
            stdTriangleInterior_subset_truncatedTriangle (hZ v hv))))))
    refine eq_of_nhds_neBot (h1.clusterPt.mono (hXt.congr' ?_))
    filter_upwards [self_mem_nhdsWithin] with v hv using (hZX v hv).symm
  rcases mem_stdTriangle_cases hzs with h | ⟨m, hm⟩ | ⟨m, hm⟩
  · have h' := hskel zs h
    rw [← hψ zs hzt, hψz] at h'
    exact absurd (show (G.proj k ⟨x, hxm⟩ : S.carrier) ∈ T.skeleton from Or.inr (mem_iUnion.2
      ⟨_, proj_mem_inner hG (z := ⟨x, hxm⟩) hx⟩)) h'
  · refine ⟨m, ?_⟩
    by_contra hne'
    have := hE m zs hm
    rw [hψz] at this
    exact ((Tp k).edge_disjoint hne').notMem_of_mem_left this hx
  · exact absurd ⟨m, hm.symm⟩ hzt.2

/-- Over a face lies only the piece of the lift: off the edges it projects to that face. -/
theorem mem_openFace_of_piece_over_face {k : Fin G.numPieces} {f : Fin T.numFaces}
    {z₀ : (G.piece k).punctured} (hz₀ : (G.proj k z₀ : S.carrier) ∈ T.openFace f)
    (z : (G.piece k).punctured) (hz : (G.proj k z : S.carrier) ∉ T.skeleton) :
    (G.proj k z : S.carrier) ∈ T.openFace f := by
  obtain ⟨g, hg⟩ := exists_face_over htri hG k
  obtain rfl : g = f := by
    by_contra h
    exact (T.face_disjoint h).notMem_of_mem_left
      (hg z₀ ((T.disjoint_openFace_skeleton f).notMem_of_mem_left hz₀)) hz₀
  exact hg z hz

end SurfaceGluing

end Canon
