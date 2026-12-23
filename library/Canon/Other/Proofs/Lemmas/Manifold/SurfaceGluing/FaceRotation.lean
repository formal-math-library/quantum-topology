import Canon.Other.Proofs.Lemmas.Manifold.SurfaceGluing.FacePiece
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.GluingInvariance

/-!
# The pieces over the faces

When a surface is cut into ideal triangles along the edges of a triangulation, the pieces
correspond to the faces, and the sides of each piece keep the cyclic order of those of its face,
as the projections preserve orientation.

## Main results

* `Canon.SurfaceGluing.exists_pieces_over_faces`: the pieces, the lifts and the edges over sides.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.SurfaceGluing

variable {S : MarkedSurface} {G : SurfaceGluing S} {T : IdealTriangulation S}
  {Tp : ∀ k, IdealTriangulation (G.piece k)} {π : ∀ k, Fin (Tp k).numEdges → Fin T.numEdges}
  (htri : ∀ k, (G.piece k).IsIdealTriangle) (hG : G.IsCompatible T Tp π)
include htri hG

/-- A point of the open face of a piece, projected, lies off the edges. -/
lemma exists_proj_face {k : Fin G.numPieces} (f₀ : Fin (Tp k).numFaces)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : v ∈ stdTriangleInterior) :
    ∃ x : (G.piece k).punctured, (x : (G.piece k).carrier) = (Tp k).face f₀ v ∧
      (G.proj k x : S.carrier) ∉ T.skeleton := by
  refine ⟨⟨_, (Tp k).notMem_marked f₀ v hv⟩, rfl, ?_⟩
  rcases exists_edge_or_offCut (Tp := Tp) k ⟨_, (Tp k).notMem_marked f₀ v hv⟩ with ⟨e, he⟩ | h
  · exact absurd ⟨v, hv, rfl⟩ (((Tp k).edge_face_disjoint e f₀).notMem_of_mem_left he)
  · exact notMem_skeleton_of_openFace htri hG ⟨v, hv, rfl⟩ h.1

/-- The projection of a piece, read on its closed triangle, extends continuously to the vertices,
with marked values there. -/
lemma exists_extend_proj (k : Fin G.numPieces) (f₀ : Fin (Tp k).numFaces) :
    ∃ g : EuclideanSpace ℝ (Fin 2) → S.carrier, ContinuousOn g stdTriangle ∧
      (∀ z ∈ truncatedTriangle, ∀ x : (G.piece k).punctured,
        (x : (G.piece k).carrier) = (Tp k).face f₀ z → g z = G.proj k x) ∧
      ∀ n, g (stdTriangleVertex n) ∈ S.marked := by
  classical
  obtain ⟨v₀, hv₀⟩ : stdTriangleInterior.Nonempty :=
    ⟨EuclideanSpace.single (0 : Fin 2) (1 / 4) + EuclideanSpace.single (1 : Fin 2) (1 / 4), by
      norm_num [stdTriangleInterior]⟩
  obtain ⟨x₀, -, -⟩ := exists_proj_face htri hG f₀ hv₀
  let g₀ : EuclideanSpace ℝ (Fin 2) → S.carrier := fun z =>
    if h : (Tp k).face f₀ z ∈ (G.piece k).punctured then G.proj k ⟨_, h⟩ else G.proj k x₀
  have hpun : ∀ z ∈ truncatedTriangle, (Tp k).face f₀ z ∈ (G.piece k).punctured :=
    fun z hz h => hz.2 (((Tp k).face_mem_marked_iff hz.1).1 h)
  have hval : ∀ z ∈ truncatedTriangle, ∀ x : (G.piece k).punctured,
      (x : (G.piece k).carrier) = (Tp k).face f₀ z → g₀ z = G.proj k x := fun z hz x hx => by
    simp only [g₀, dif_pos (hpun z hz)]
    exact congrArg (fun y => (G.proj k y : S.carrier)) (Subtype.ext hx.symm)
  have hc : ContinuousOn g₀ truncatedTriangle := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hX : Continuous fun z : truncatedTriangle =>
        (⟨(Tp k).face f₀ z, hpun z z.2⟩ : (G.piece k).punctured) :=
      ((((Tp k).face_continuousOn f₀).mono fun z (hz : z ∈ truncatedTriangle) =>
        hz.1).domRestrict).subtype_mk fun z => hpun z z.2
    refine (continuous_subtype_val.comp ((G.proj_contMDiff k).continuous.comp hX)).congr
      fun z => ?_
    exact (hval z z.2 _ rfl).symm
  have hlimit : ∀ n, ∃ y ∈ S.marked,
      Tendsto g₀ (𝓝[stdTriangleInterior] stdTriangleVertex n) (𝓝 y) := by
    intro n
    set v := stdTriangleVertex n
    have hne : (𝓝[stdTriangleInterior] v).NeBot := mem_closure_iff_nhdsWithin_neBot.1
      (stdTriangle_subset_closure_interior (stdTriangleVertex_mem n))
    -- near the vertex the values are near the marked points
    have hnear : ∀ W : Set S.carrier, IsOpen W → (S.marked : Set S.carrier) ⊆ W →
        ∀ᶠ z in 𝓝[stdTriangleInterior] v, g₀ z ∈ W := by
      intro W hW hsub
      by_contra hnot
      obtain ⟨z, hzv, hz⟩ := exists_seq_forall_of_frequently
        ((not_eventually.1 hnot).and_eventually self_mem_nhdsWithin)
      have : TopologicalSpace.MetrizableSpace S.carrier :=
        Manifold.metrizableSpace (𝓡∂ 2) S.carrier
      obtain ⟨y, hyW, φ, hφ, hlim⟩ :=
        (hW.isClosed_compl.isCompact).tendsto_subseq (x := fun m => g₀ (z m)) fun m => (hz m).1
      have hy : y ∈ S.punctured := fun h => hyW (hsub h)
      have hzi : ∀ m, z (φ m) ∈ stdTriangleInterior := fun m => (hz _).2
      choose X hX hXs using fun m => exists_proj_face htri hG f₀ (hzi m)
      have hgX : ∀ m, g₀ (z (φ m)) = G.proj k (X m) := fun m =>
        hval _ (stdTriangleInterior_subset_truncatedTriangle (hzi m)) _ (hX m)
      have hXm : Tendsto (fun m => (X m : (G.piece k).carrier)) atTop
          (𝓝 ((Tp k).face f₀ v)) := by
        simp only [hX]
        exact (((Tp k).face_continuousOn f₀ v (stdTriangleVertex_mem n)).mono
          stdTriangleInterior_subset).tendsto.comp (hzv.comp hφ.tendsto_atTop)
      have hvm : (Tp k).face f₀ v ∈ (G.piece k).marked := (Tp k).face_vertex_mem_marked f₀ n
      have hlim' : Tendsto (fun m => G.proj k (X m)) atTop (𝓝 (⟨y, hy⟩ : S.punctured)) := by
        rw [tendsto_subtype_rng]
        exact hlim.congr hgX
      -- each tail is closed in the pieces and saturated, so its image is closed
      have htail : ∀ N, ∃ m, N ≤ m ∧ G.proj k (X m) = ⟨y, hy⟩ := by
        intro N
        set A : Set (Σ k, (G.piece k).punctured) := range fun m => ⟨k, X (m + N)⟩
        have hAc : IsClosed A := by
          rw [show A = Sigma.mk k '' range fun m => X (m + N) from range_comp (Sigma.mk k) _]
          refine Topology.IsClosedEmbedding.sigmaMk.isClosedMap _ ?_
          have hK : IsClosed (insert ((Tp k).face f₀ v)
              (range fun m => (X (m + N) : (G.piece k).carrier))) :=
            ((tendsto_add_atTop_iff_nat N).2 hXm).isCompact_insert_range.isClosed
          convert hK.preimage (continuous_subtype_val :
            Continuous (Subtype.val : (G.piece k).punctured → (G.piece k).carrier)) using 1
          ext x
          refine ⟨fun ⟨m, hm⟩ => Or.inr ⟨m, congrArg Subtype.val hm⟩, fun hx => ?_⟩
          rcases hx with hx | ⟨m, hm⟩
          · exact absurd (hx ▸ hvm) x.2
          · exact ⟨m, Subtype.ext hm⟩
        set q := fun w : (Σ k, (G.piece k).punctured) => G.proj w.1 w.2
        have hsat : q ⁻¹' (q '' A) = A := by
          refine Subset.antisymm ?_ (subset_preimage_image q A)
          rintro w ⟨_, ⟨m, rfl⟩, hw⟩
          exact ⟨m, G.eq_of_proj_eq (x := ⟨k, X (m + N)⟩) hw
            (mem_offCut_of_notMem_skeleton hG (hXs _))⟩
        have hqc : IsClosed (q '' A) := G.isQuotientMap.isClosed_preimage.1 (hsat.symm ▸ hAc)
        obtain ⟨_, ⟨m, rfl⟩, hm⟩ := hqc.mem_of_tendsto ((tendsto_add_atTop_iff_nat N).2 hlim')
          (Eventually.of_forall fun m => show G.proj k (X (m + N)) ∈ q '' A from
            mem_image_of_mem q (mem_range_self m))
        exact ⟨m + N, Nat.le_add_left N m, hm⟩
      -- but the points of one fibre cannot tend to the vertex
      obtain ⟨m₀, -, hm₀⟩ := htail 0
      have hconst : ∀ᶠ m in atTop, (X m : (G.piece k).carrier) ≠ X m₀ :=
        hXm.eventually ((isOpen_compl_singleton (x := (X m₀ : (G.piece k).carrier))).mem_nhds
          fun h => (X m₀).2 ((Set.mem_singleton_iff.1 h) ▸ hvm))
      obtain ⟨N, hN⟩ := eventually_atTop.1 hconst
      obtain ⟨m, hm, hme⟩ := htail N
      exact hN m hm (congrArg Subtype.val (eq_of_proj_eq_same (hme.trans hm₀.symm)
        (mem_offCut_of_notMem_skeleton hG (hXs m))))
    obtain ⟨U, hU, hdis⟩ := S.marked.finite_toSet.t2_separation
    have hall := hnear (⋃ p ∈ (S.marked : Set S.carrier), U p)
      (isOpen_biUnion fun p _ => (hU p).2) fun p hp => mem_biUnion hp (hU p).1
    obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhdsWithin_iff.1 hall
    have hIc : Convex ℝ stdTriangleInterior := interior_stdTriangle ▸ convex_stdTriangle.interior
    have hVO : Metric.ball v ε ∩ stdTriangleInterior ∈ 𝓝[stdTriangleInterior] v :=
      inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds v hε)) self_mem_nhdsWithin
    obtain ⟨w, hw⟩ := Filter.nonempty_of_mem hVO
    obtain ⟨p, hp, hwp⟩ := mem_iUnion₂.1 (hεsub hw)
    have himg : g₀ '' (Metric.ball v ε ∩ stdTriangleInterior) ⊆ U p := by
      refine ((((convex_ball v ε).inter hIc).isPreconnected).image g₀ (hc.mono fun z hz =>
        stdTriangleInterior_subset_truncatedTriangle hz.2)).subset_left_of_subset_union (hU p).2
        (v := ⋃ p' ∈ (S.marked : Set S.carrier) \ {p}, U p')
        (isOpen_biUnion fun p' _ => (hU p').2)
        (disjoint_iUnion₂_right.2 fun p' hp' => hdis hp hp'.1 (Ne.symm hp'.2)) ?_
        ⟨g₀ w, mem_image_of_mem _ hw, hwp⟩
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨p', hp', hup⟩ := mem_iUnion₂.1 (hεsub hu)
      by_cases h : p' = p
      · exact Or.inl (h ▸ hup)
      · exact Or.inr (mem_biUnion ⟨hp', h⟩ hup)
    refine ⟨p, hp, tendsto_nhds.2 fun W hW hpW => ?_⟩
    filter_upwards [hnear (W ∪ ⋃ p' ∈ (S.marked : Set S.carrier) \ {p}, U p')
      (hW.union (isOpen_biUnion fun p' _ => (hU p').2)) (fun p' hp' => by
        by_cases h : p' = p
        · exact Or.inl (h ▸ hpW)
        · exact Or.inr (mem_biUnion ⟨hp', h⟩ (hU p').1)), hVO] with z hz hzV
    rcases hz with hz | hz
    · exact hz
    · obtain ⟨p', hp', hzp⟩ := mem_iUnion₂.1 hz
      exact absurd hzp (disjoint_left.1 (hdis hp hp'.1 (Ne.symm hp'.2))
        (himg (mem_image_of_mem _ hzV)))
  have htrunc : ∀ z ∈ truncatedTriangle, Tendsto g₀ (𝓝[stdTriangleInterior] z) (𝓝 (g₀ z)) :=
    fun z hz => (hc z hz).mono stdTriangleInterior_subset_truncatedTriangle
  refine ⟨extendFrom stdTriangleInterior g₀, continuousOn_extendFrom
    stdTriangle_subset_closure_interior fun z hz => ?_, fun z hz x hx => ?_, fun n => ?_⟩
  · by_cases h : z ∈ range stdTriangleVertex
    · obtain ⟨n, rfl⟩ := h
      obtain ⟨y, -, hy⟩ := hlimit n
      exact ⟨y, hy⟩
    · exact ⟨_, htrunc z ⟨hz, h⟩⟩
  · rw [extendFrom_eq (stdTriangle_subset_closure_interior hz.1) (htrunc z hz)]
    exact hval z hz x hx
  · obtain ⟨y, hy, hty⟩ := hlimit n
    rwa [extendFrom_eq (stdTriangle_subset_closure_interior (stdTriangleVertex_mem n)) hty]

/-- The pieces correspond to the faces; the truncated triangle of a face lifts to its piece, its
sides into the edges of the piece, in their cyclic order. -/
theorem exists_pieces_over_faces :
    ∃ (K : Fin T.numFaces ≃ Fin G.numPieces)
      (ψ : ∀ f, EuclideanSpace ℝ (Fin 2) → (G.piece (K f)).punctured)
      (E : ∀ f, Fin 3 ≃ Fin (Tp (K f)).numEdges), ∀ f,
        ContinuousOn (ψ f) truncatedTriangle ∧
        (∀ z ∈ truncatedTriangle, (G.proj (K f) (ψ f z) : S.carrier) = T.face f z) ∧
        (∀ m, π (K f) (E f m) = T.side f m ∧ ∀ z ∈ stdTriangleSide m,
          (ψ f z : (G.piece (K f)).carrier) ∈ ((Tp (K f)).edge (E f m)).inner) ∧
        ∀ f₀, ∃ d, ∀ m, E f m = (Tp (K f)).side f₀ (m + d) := by
  classical
  choose K ψ E hψc hψ hEb hE using exists_piece_over_face htri hG
  obtain ⟨v₀, hv₀⟩ : stdTriangleInterior.Nonempty :=
    ⟨EuclideanSpace.single (0 : Fin 2) (1 / 4) + EuclideanSpace.single (1 : Fin 2) (1 / 4), by
      norm_num [stdTriangleInterior]⟩
  have hv₀' := stdTriangleInterior_subset_truncatedTriangle hv₀
  have hface : ∀ f, (G.proj (K f) (ψ f v₀) : S.carrier) ∈ T.openFace f :=
    fun f => ⟨v₀, hv₀, (hψ f v₀ hv₀').symm⟩
  have hK : Bijective K := by
    refine ⟨fun f f' h => ?_, fun k => ?_⟩
    · by_contra hne
      obtain ⟨g, hg⟩ := exists_face_over htri hG (K f)
      have h1 := hg _ ((T.disjoint_openFace_skeleton f).notMem_of_mem_left (hface f))
      obtain ⟨z', hz'⟩ : ∃ z' : (G.piece (K f)).punctured,
          (G.proj (K f) z' : S.carrier) ∈ T.openFace f' := by
        rw [h]
        exact ⟨_, hface f'⟩
      have h2 := hg _ ((T.disjoint_openFace_skeleton f').notMem_of_mem_left hz')
      have e₁ : g = f := by
        by_contra hg'
        exact (T.face_disjoint hg').notMem_of_mem_left h1 (hface f)
      have e₂ : g = f' := by
        by_contra hg'
        exact (T.face_disjoint hg').notMem_of_mem_left h2 hz'
      exact hne (e₁.symm.trans e₂)
    · obtain ⟨g, hg⟩ := exists_face_over htri hG k
      have hF := ((htri k).numFaces_eq_one_and_side_injective (Tp k)).1
      obtain ⟨x, -, hx⟩ := exists_proj_face htri hG (⟨0, by omega⟩ : Fin (Tp k).numFaces) hv₀
      obtain ⟨z, hz, hzx⟩ := hg x hx
      exact ⟨g, congrArg Sigma.fst (G.eq_of_proj_eq (x := ⟨K g, ψ g z⟩) (y := ⟨k, x⟩)
        (Subtype.ext ((hψ g z (stdTriangleInterior_subset_truncatedTriangle hz)).trans hzx))
        (mem_offCut_of_notMem_skeleton hG (by
          rw [hψ g z (stdTriangleInterior_subset_truncatedTriangle hz), hzx]
          exact hx)))⟩
  refine ⟨.ofBijective K hK, fun f => ψ f, fun f => .ofBijective (E f) (hEb f),
    fun f => ⟨hψc f, hψ f, hE f, fun (f₀ : Fin (Tp (K f)).numFaces) => ?_⟩⟩
  show ∃ d, ∀ m, E f m = (Tp (K f)).side f₀ (m + d)
  obtain ⟨g, hgc, hgval, hgv⟩ := exists_extend_proj htri hG (K f) f₀
  obtain ⟨hF, hinj⟩ := (htri (K f)).numFaces_eq_one_and_side_injective (Tp (K f))
  have hopen : IsOpen stdTriangleInterior := interior_stdTriangle ▸ isOpen_interior
  have hsub : stdTriangleInterior ⊆ stdTriangle := stdTriangleInterior_subset
  have hpun : ∀ z ∈ truncatedTriangle, (Tp (K f)).face f₀ z ∈ (G.piece (K f)).punctured :=
    fun z hz h => hz.2 (((Tp (K f)).face_mem_marked_iff hz.1).1 h)
  -- the open face of the piece lies over the open face
  have hover : ∀ x : (G.piece (K f)).punctured, (G.proj (K f) x : S.carrier) ∉ T.skeleton →
      (G.proj (K f) x : S.carrier) ∈ T.openFace f :=
    mem_openFace_of_piece_over_face htri hG (hface f)
  have himg : g '' stdTriangleInterior = T.openFace f := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨v, hv, rfl⟩
      obtain ⟨x, hx, hxs⟩ := exists_proj_face htri hG f₀ hv
      rw [hgval v (stdTriangleInterior_subset_truncatedTriangle hv) x hx]
      exact hover x hxs
    · rintro _ ⟨z, hz, rfl⟩
      have hz' := stdTriangleInterior_subset_truncatedTriangle hz
      have hoff : (G.proj (K f) (ψ f z) : S.carrier) ∉ T.skeleton := by
        rw [hψ f z hz']
        exact (T.disjoint_openFace_skeleton f).notMem_of_mem_left ⟨z, hz, rfl⟩
      rcases exists_edge_or_offCut (Tp := Tp) (K f) (ψ f z) with ⟨e, he⟩ | ⟨-, f', v, hv, hvz⟩
      · exact absurd (show (G.proj (K f) (ψ f z) : S.carrier) ∈ T.skeleton from
          Or.inr (mem_iUnion.2 ⟨_, proj_mem_inner hG he⟩)) hoff
      · rw [show f' = f₀ from Fin.ext (by omega)] at hvz
        exact ⟨v, hv, (hgval v (stdTriangleInterior_subset_truncatedTriangle hv) (ψ f z)
          hvz.symm).trans (hψ f z hz')⟩
  have hfinj : InjOn ((Tp (K f)).face f₀) truncatedTriangle := by
    have hside : ∀ z ∈ truncatedTriangle, z ∉ stdTriangleInterior →
        ∃ m, z ∈ stdTriangleSide m := fun z hz hzi => by
      rcases mem_stdTriangle_cases hz.1 with h | h | ⟨n, rfl⟩
      exacts [absurd h hzi, h, absurd ⟨n, rfl⟩ hz.2]
    intro a ha b hb e
    by_cases hai : a ∈ stdTriangleInterior
    · exact ((Tp (K f)).eq_of_face_eq_interior hb.1 hai e.symm).2.symm
    by_cases hbi : b ∈ stdTriangleInterior
    · exact ((Tp (K f)).eq_of_face_eq_interior ha.1 hbi e).2
    obtain ⟨m, hm⟩ := hside a ha hai
    obtain ⟨m', hm'⟩ := hside b hb hbi
    obtain rfl : m = m' := by
      refine hinj f₀ (by_contra fun hne => ?_)
      exact ((Tp (K f)).edge_disjoint hne).notMem_of_mem_left
        (((Tp (K f)).face_side f₀ m).mapsTo hm)
        (e ▸ ((Tp (K f)).face_side f₀ m').mapsTo hm')
    exact ((Tp (K f)).face_side f₀ m).injOn hm hm' e
  have hgfib : ∀ y, (stdTriangle ∩ g ⁻¹' {y}).Finite := by
    intro y
    have h1 : (truncatedTriangle ∩ g ⁻¹' {y}).Finite := by
      by_cases hy : y ∈ S.punctured
      · have hfin := (G.finite_fibre (K f) ⟨y, hy⟩).image
          (Subtype.val : (G.piece (K f)).punctured → _)
        refine Set.Finite.of_finite_image (f := (Tp (K f)).face f₀) (hfin.subset ?_)
          (hfinj.mono inter_subset_left)
        rintro _ ⟨z, ⟨hz, hzy⟩, rfl⟩
        exact ⟨⟨_, hpun z hz⟩, Subtype.ext ((hgval z hz ⟨_, hpun z hz⟩ rfl).symm.trans hzy), rfl⟩
      · refine Set.finite_empty.subset fun z ⟨hz, hzy⟩ => hy ?_
        rw [← show g z = y from hzy, hgval z hz ⟨_, hpun z hz⟩ rfl]
        exact (G.proj (K f) _).2
    refine (h1.union (finite_range stdTriangleVertex)).subset fun z hz => ?_
    by_cases h : z ∈ range stdTriangleVertex
    exacts [Or.inr h, Or.inl ⟨⟨hz.1, h⟩, hz.2⟩]
  have hgi : ∀ a ∈ stdTriangleInterior, ∀ z ∈ stdTriangle, g z = g a → z = a := by
    intro a ha z hz e
    obtain ⟨x, hx, hxs⟩ := exists_proj_face htri hG f₀ ha
    have ha' := stdTriangleInterior_subset_truncatedTriangle ha
    rw [hgval a ha' x hx] at e
    by_cases hv : z ∈ range stdTriangleVertex
    · obtain ⟨n, rfl⟩ := hv
      exact absurd (e ▸ hgv n) (G.proj (K f) x).2
    · have hz' : z ∈ truncatedTriangle := ⟨hz, hv⟩
      rw [hgval z hz' ⟨_, hpun z hz'⟩ rfl] at e
      exact hfinj hz' ha' ((congrArg Subtype.val (eq_of_proj_eq_same (Subtype.ext e.symm)
        (mem_offCut_of_notMem_skeleton hG hxs))).symm.trans hx)
  obtain ⟨Φ, hc, hb, hint, hfr, hΦ⟩ := exists_lift_of_convex isCompact_stdTriangle
    convex_stdTriangle (interior_stdTriangle.symm ▸ ⟨v₀, hv₀⟩) isCompact_stdTriangle
    convex_stdTriangle (interior_stdTriangle.symm ▸ ⟨v₀, hv₀⟩) (T.face_continuousOn f) hgc
    (T.finite_face_fibre f) hgfib
    (fun a ha z hz h => (T.eq_of_face_eq_interior hz (interior_stdTriangle ▸ ha) h).2)
    (fun a ha z hz h => hgi a (interior_stdTriangle ▸ ha) z hz h)
    (by rw [interior_stdTriangle]; exact himg.symm)
  rw [interior_stdTriangle] at hint
  have hgm : ∀ z ∈ stdTriangle, g z ∈ S.marked ↔ z ∈ range stdTriangleVertex := fun z hz =>
    ⟨fun h => by_contra fun hv => by
      rw [hgval z ⟨hz, hv⟩ ⟨_, hpun z ⟨hz, hv⟩⟩ rfl] at h
      exact (G.proj (K f) _).2 h, fun ⟨n, hn⟩ => hn ▸ hgv n⟩
  have hv : ∀ z ∈ frontier stdTriangle,
      Φ z ∈ range stdTriangleVertex ↔ z ∈ range stdTriangleVertex := fun z hz => by
    have hz' := isCompact_stdTriangle.isClosed.frontier_subset hz
    rw [← T.face_mem_marked_iff (f := f) (hb.mapsTo hz'), hΦ z hz', hgm z hz']
  have hΦv : Φ v₀ ∈ stdTriangleInterior := hint.mapsTo hv₀
  have hposg : PositivelyEmbeds S.orientation g v₀ := by
    obtain ⟨x₁, -, -⟩ := exists_proj_face htri hG f₀ hv₀
    let X : EuclideanSpace ℝ (Fin 2) → (G.piece (K f)).punctured := fun z =>
      if h : (Tp (K f)).face f₀ z ∈ (G.piece (K f)).punctured then ⟨_, h⟩ else x₁
    have hXv : ∀ z ∈ stdTriangleInterior, (X z : (G.piece (K f)).carrier) = (Tp (K f)).face f₀ z :=
      fun z hz => by
        simp only [X, dif_pos (hpun z (stdTriangleInterior_subset_truncatedTriangle hz))]
    have heq : ∀ z ∈ stdTriangleInterior, (G.proj (K f) (X z) : S.carrier) = g z := fun z hz =>
      (hgval z (stdTriangleInterior_subset_truncatedTriangle hz) (X z) (hXv z hz)).symm
    have hXd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) X v₀ := by
      refine ((ContMDiffAt.subtypeVal_comp_iff _ X v₀).1 ?_).mdifferentiableAt (by simp :
        (∞ : WithTop ℕ∞) ≠ 0)
      refine (((Tp (K f)).face_contMDiffOn f₀).contMDiffAt
        (hopen.mem_nhds hv₀)).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hv₀] with z hz using hXv z hz
    have hp : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) (G.proj (K f)) (X v₀) :=
      (G.proj_contMDiff (K f)).mdifferentiableAt (by simp)
    refine (positivelyEmbeds_of_mfderiv (γ := fun z => (G.proj (K f) (X z) : S.carrier)) hopen hv₀
      ((hgc.mono hsub).congr heq)
      (((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)).comp v₀ (hp.comp v₀ hXd))
      ?_).congr ?_
    · obtain ⟨_, hiff₁⟩ := ManifoldOrientation.isOrientationPreserving_restrict
        (G.piece (K f)).orientation (G.piece (K f)).punctured (X v₀)
      obtain ⟨_, hiff₂⟩ := G.proj_orientation (K f) (X v₀)
      obtain ⟨_, hiff₃⟩ := ManifoldOrientation.isOrientationPreserving_restrict
        S.orientation S.punctured (G.proj (K f) (X v₀))
      have hd : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2)
          (fun z => (G.proj (K f) (X z) : S.carrier)) v₀ =
          (mfderiv (𝓡∂ 2) (𝓡∂ 2) (Subtype.val : S.punctured → S.carrier)
            (G.proj (K f) (X v₀))).comp ((mfderiv (𝓡∂ 2) (𝓡∂ 2) (G.proj (K f)) (X v₀)).comp
              (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) X v₀)) :=
        (mfderiv_comp (g := (Subtype.val : S.punctured → S.carrier)) v₀
          ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
          (hp.comp v₀ hXd)).trans (by rw [mfderiv_comp v₀ hp hXd]; rfl)
      have hf : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ((Tp (K f)).face f₀) v₀ =
          (mfderiv (𝓡∂ 2) (𝓡∂ 2) (Subtype.val : (G.piece (K f)).punctured → _) (X v₀)).comp
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) X v₀) :=
        (Filter.EventuallyEq.mfderiv_eq (f₁ := Subtype.val ∘ X) (f := (Tp (K f)).face f₀) (by
          filter_upwards [hopen.mem_nhds hv₀] with z hz using hXv z hz)).symm.trans
          (mfderiv_comp v₀ ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)) hXd)
      have hpos : IsPositiveFrame ((G.piece (K f)).orientation.orient (X v₀)) fun i => ![
          mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ((Tp (K f)).face f₀) v₀
            (EuclideanSpace.single 0 (1 : ℝ)),
          mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ((Tp (K f)).face f₀) v₀
            (EuclideanSpace.single 1 (1 : ℝ))] (Fin.cast finrank_euclideanSpace_fin i) := by
        rw [hXv v₀ hv₀]
        exact (Tp (K f)).face_positive f₀ v₀ hv₀
      let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) X v₀
      have h₁ := (hiff₁ fun i => ![D (EuclideanSpace.single 0 (1 : ℝ)),
          D (EuclideanSpace.single 1 (1 : ℝ))] (Fin.cast finrank_euclideanSpace_fin i)).2
        ((congrArg (IsPositiveFrame ((G.piece (K f)).orientation.orient (X v₀)))
          (funext fun i => ?_)).mp hpos)
      · refine (congrArg (IsPositiveFrame (S.orientation.orient
          (G.proj (K f) (X v₀) : S.carrier))) (funext fun i => ?_)).mp
          ((hiff₃ _).1 ((hiff₂ _).1 h₁))
        simp only [frameMap, hd]
        obtain ⟨i, hi⟩ := i
        rcases i with _ | _ | i
        · rfl
        · rfl
        · exact absurd hi (by rw [finrank_euclideanSpace_fin]; omega)
      · simp only [frameMap, hf]
        obtain ⟨i, hi⟩ := i
        rcases i with _ | _ | i
        · rfl
        · rfl
        · exact absurd hi (by rw [finrank_euclideanSpace_fin]; omega)
    · filter_upwards [hopen.mem_nhds hv₀] with z hz using heq z hz
  have ho : IsOrientationPreservingAt Φ v₀ := by
    refine (positivelyEmbeds_of_mfderiv hopen hΦv ((T.face_continuousOn f).mono hsub)
      (((T.face_contMDiffOn f).contMDiffAt (hopen.mem_nhds hΦv)).mdifferentiableAt (by simp))
      (T.face_positive f _ hΦv)).isOrientationPreservingAt (U := stdTriangleInterior) hopen hv₀
      (hc.mono hsub) (hb.injOn.mono hsub) hopen hΦv ((T.face_continuousOn f).mono hsub)
      (T.face_injOn f) ?_
    refine hposg.congr ?_
    filter_upwards [hopen.mem_nhds hv₀] with v hv
    exact (hΦ v (hsub hv)).symm
  obtain ⟨d, hd⟩ := exists_rotation_of_isOrientationPreservingAt hc hb.injOn
    hint.mapsTo hfr.mapsTo hv hv₀ ho
  -- the lift carries the image of the open triangle, hence of each side, to the piece's
  refine ⟨-d, fun m => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, m = n + d := ⟨m - d, (sub_add_cancel m d).symm⟩
  rw [add_neg_cancel_right]
  obtain ⟨a, ha⟩ : (stdTriangleSide n).Nonempty :=
    ⟨_, ⟨1 / 2, 1 / 2, one_half_pos, one_half_pos, by norm_num, rfl⟩⟩
  have : (𝓝[stdTriangleInterior] a).NeBot := mem_closure_iff_nhdsWithin_neBot.1
    (stdTriangle_subset_closure_interior (stdTriangleSide_subset n ha))
  have ha' := stdTriangleSide_subset_truncatedTriangle n ha
  have hΦa := stdTriangleSide_subset_truncatedTriangle _ (hd n ha)
  have hlim₁ : Tendsto (fun z => (ψ f (Φ z) : (G.piece (K f)).carrier))
      (𝓝[stdTriangleInterior] a) (𝓝 (ψ f (Φ a) : (G.piece (K f)).carrier)) :=
    ((continuous_subtype_val.comp_continuousOn (hψc f)).continuousWithinAt hΦa).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨((hc a (stdTriangleSide_subset n ha)).mono hsub).tendsto,
        eventually_nhdsWithin_of_forall fun z hz =>
          stdTriangleInterior_subset_truncatedTriangle (hint.mapsTo hz)⟩)
  have hlim₂ : Tendsto (fun z => (ψ f (Φ z) : (G.piece (K f)).carrier))
      (𝓝[stdTriangleInterior] a) (𝓝 ((Tp (K f)).face f₀ a)) := by
    refine (((Tp (K f)).face_continuousOn f₀ a (stdTriangleSide_subset n ha)).mono
      hsub).tendsto.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    obtain ⟨x, hx, hxs⟩ := exists_proj_face htri hG f₀ hz
    have hz' := stdTriangleInterior_subset_truncatedTriangle hz
    refine hx.symm.trans (congrArg Subtype.val (eq_of_proj_eq_same (Subtype.ext ?_)
      (mem_offCut_of_notMem_skeleton hG hxs)))
    rw [hψ f _ (stdTriangleInterior_subset_truncatedTriangle (hint.mapsTo hz)),
      hΦ z (hsub hz), hgval z hz' x hx]
  by_contra hne
  exact ((Tp (K f)).edge_disjoint hne).notMem_of_mem_left ((hE f (n + d)).2 _ (hd n ha))
    (tendsto_nhds_unique hlim₁ hlim₂ ▸ ((Tp (K f)).face_side f₀ n).mapsTo ha)

end Canon.SurfaceGluing

end
