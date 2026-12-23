/-
Smooth ideal triangulations of the pieces of a cut surface.
-/
import Canon.Bridge.Proofs.MullerSkein.Triangulation
import Canon.Lemmas.Links5.Proofs.QuantumTrace.Assembly
import Canon.Lemmas.QuantumTrace.Flip.CutExchange
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceGluing.EdgeInjective
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.FaceCorrespondence
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Uniqueness.TriangleEdges

/-!
# Smooth ideal triangulations of the pieces of a cut surface

When a marked surface with an ideal triangulation is cut along some of the edges, a smooth
triangulation of the punctured surface by ideal triangles with the same edges lifts to the pieces:
the characteristic maps of the faces lift, with matching parameters.

## Main results

* `Links5.exists_isSmooth_piece`: the triangulations of the pieces.
-/

open Set Function Canon Topology
open scoped Manifold ContDiff
open Surface (idealTriangle planeToTriangle triangleToPlane planeSide)

noncomputable section

namespace Links5

variable {S : MarkedSurface} {T : Canon.IdealTriangulation S} {G : SurfaceGluing S}
  {Tp : ∀ k, Canon.IdealTriangulation (G.piece k)}
  {π : ∀ k, Fin (Tp k).numEdges → Fin T.numEdges}

/-- The projection of a piece is injective on each edge. -/
theorem eq_of_proj_eq (h : G.IsCompatible T Tp π) {k : Fin G.numPieces}
    {e : Fin (Tp k).numEdges} {x y : (G.piece k).punctured}
    (hx : (x : (G.piece k).carrier) ∈ ((Tp k).edge e).inner)
    (hy : (y : (G.piece k).carrier) ∈ ((Tp k).edge e).inner) (hp : G.proj k x = G.proj k y) :
    x = y := by
  by_cases hc : ∃ c, (G.proj k x : S.carrier) ∈ (G.cutArc c).inner
  · have hb : (𝓡∂ 2).IsBoundaryPoint x :=
      ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val.2
        ((G.fibre_cut _ hc).2 ⟨k, x⟩ rfl)
    refine h.eq_of_sameBoundaryEdge ((Tp k).sameBoundaryEdge_of_mem_edge hb hx hy) hp ?_
    simpa [SurfaceGluing.offCut] using hc
  · push Not at hc
    exact eq_of_heq (Sigma.mk.inj (G.injective_off_cut ⟨k, x⟩ ⟨k, y⟩ hp hc)).2

/-- The open face of a piece in the surface, by its characteristic map. -/
theorem image_pieceFace (k : Fin G.numPieces) (f : Fin (Tp k).numFaces) :
    SurfaceGluing.pieceFace Tp k f '' stdTriangleInterior =
      G.projImage k ((Tp k).openFace f) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨SurfaceGluing.faceLift Tp k f z,
      ⟨z, hz, (SurfaceGluing.coe_faceLift k f (interior_subset_sdiff_vertex hz)).symm⟩, rfl⟩
  · rintro _ ⟨x, ⟨z, hz, e⟩, rfl⟩
    exact ⟨z, hz, congrArg (fun x => (G.proj k x : S.carrier))
      (Subtype.ext ((SurfaceGluing.coe_faceLift k f (interior_subset_sdiff_vertex hz)).trans e))⟩

/-- The coordinates of a face of the surface and of the face of the piece over it differ by a map of
the closed triangle that turns the corners round, off the corners a map over the surface. -/
theorem exists_transition (h : G.IsCompatible T Tp π) (k : Fin G.numPieces)
    (f : Fin (Tp k).numFaces) {F : Fin T.numFaces}
    (himg : G.projImage k ((Tp k).openFace f) = T.openFace F) :
    ∃ (Φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (d : Fin 3),
      ContinuousOn Φ stdTriangle ∧ MapsTo Φ stdTriangleInterior stdTriangleInterior ∧
      (∀ l, Φ (stdTriangleVertex l) = stdTriangleVertex (l + d)) ∧
      (∀ l, MapsTo Φ (stdTriangleSide l) (stdTriangleSide (l + d))) ∧
      (∀ l, π k ((Tp k).side f (l + d)) = T.side F l) ∧
      MapsTo Φ (stdTriangle \ range stdTriangleVertex) (stdTriangle \ range stdTriangleVertex) ∧
      EqOn (SurfaceGluing.pieceFace Tp k f ∘ Φ) (T.face F)
        (stdTriangle \ range stdTriangleVertex) := by
  obtain ⟨Φ, d, hΦ, hi, he, hv, hd, hs⟩ := SurfaceGluing.exists_face_transition (G := G) (Tp := Tp)
    (π := π) k f h ((image_pieceFace k f).trans himg)
  have hm : MapsTo Φ (stdTriangle \ range stdTriangleVertex)
      (stdTriangle \ range stdTriangleVertex) := fun z hz => by
    rcases mem_stdTriangle_cases hz.1 with h | ⟨l, h⟩ | ⟨l, rfl⟩
    exacts [interior_subset_sdiff_vertex (hi h), side_subset_sdiff_vertex _ (hs l h),
      absurd (mem_range_self l) hz.2]
  exact ⟨Φ, d, hΦ, hi, hv, hs, hd, hm, EqOn.of_subset_closure (s := stdTriangleInterior) he
    ((SurfaceGluing.continuousOn_pieceFace k f).comp (hΦ.mono sdiff_subset) hm)
    ((T.face_continuousOn F).mono sdiff_subset) interior_subset_sdiff_vertex
    (sdiff_subset.trans stdTriangle_subset_closure_interior)⟩

/-- The characteristic map of a face of the surface lifts to the piece over which it lies. -/
theorem exists_lift_face (h : G.IsCompatible T Tp π) (k : Fin G.numPieces)
    (f : Fin (Tp k).numFaces) {F : Fin T.numFaces}
    (himg : G.projImage k ((Tp k).openFace f) = T.openFace F) :
    ∃ (φ : EuclideanSpace ℝ (Fin 2) → (G.piece k).carrier) (d : Fin 3),
      ContinuousOn φ stdTriangle ∧
      (∀ z ∈ stdTriangle, φ z ∈ (G.piece k).marked ↔ z ∈ range stdTriangleVertex) ∧
      BijOn φ stdTriangleInterior ((Tp k).openFace f) ∧
      (∀ l, BijOn φ (stdTriangleSide l) ((Tp k).edge ((Tp k).side f (l + d))).inner) ∧
      (∀ l, π k ((Tp k).side f (l + d)) = T.side F l) ∧
      ∀ z ∈ stdTriangle \ range stdTriangleVertex, ∀ hz : φ z ∈ (G.piece k).punctured,
        (G.proj k ⟨φ z, hz⟩ : S.carrier) = T.face F z := by
  obtain ⟨Φ, d, hΦ, hi, hv, hs, hd, hm, heq⟩ := exists_transition h k f himg
  set K := stdTriangle \ range stdTriangleVertex with hK
  have hm' : MapsTo Φ stdTriangle stdTriangle := fun z hz => by
    by_cases hv' : z ∈ range stdTriangleVertex
    · obtain ⟨l, rfl⟩ := hv'
      exact (hv l).symm ▸ stdTriangleVertex_mem _
    · exact (hm ⟨hz, hv'⟩).1
  have hproj : ∀ z ∈ K, ∀ hz : (Tp k).face f (Φ z) ∈ (G.piece k).punctured,
      (G.proj k ⟨(Tp k).face f (Φ z), hz⟩ : S.carrier) = T.face F z := fun z hz hz' => by
    rw [← heq hz]
    exact congrArg (fun x => (G.proj k x : S.carrier))
      (Subtype.ext (SurfaceGluing.coe_faceLift k f (hm hz)).symm)
  have hpun : ∀ z ∈ K, (Tp k).face f (Φ z) ∈ (G.piece k).punctured := fun z hz =>
    SurfaceGluing.face_mem_punctured k f (hm hz)
  refine ⟨(Tp k).face f ∘ Φ, d, ((Tp k).face_continuousOn f).comp hΦ hm', fun z hz => ?_,
    ⟨fun z hz => mem_image_of_mem _ (hi hz), fun z hz w hw e => ?_, ?_⟩,
    fun l => ⟨fun z hz => ((Tp k).face_side f _).mapsTo (hs l hz), fun z hz w hw e => ?_, ?_⟩, hd,
    hproj⟩
  · constructor
    · exact fun hz' => by_contra fun hv' => hpun z ⟨hz, hv'⟩ hz'
    · rintro ⟨l, rfl⟩
      rw [comp_apply, hv]
      exact ((Tp k).face_mem_marked_iff (stdTriangleVertex_mem _)).2 (mem_range_self _)
  · have hz' := interior_subset_sdiff_vertex hz
    have hw' := interior_subset_sdiff_vertex hw
    refine T.face_injOn F hz hw ?_
    rw [← hproj z hz' (hpun z hz'), ← hproj w hw' (hpun w hw')]
    exact congrArg (fun x => (G.proj k x : S.carrier)) (Subtype.ext e)
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨w, hw, e⟩ := ((image_pieceFace k f).trans himg).subset (mem_image_of_mem _ hz)
    exact ⟨w, hw, congrArg _ (SurfaceGluing.injOn_pieceFace k f h (hi hw) hz
      ((heq (interior_subset_sdiff_vertex hw)).trans e))⟩
  · have hz' := side_subset_sdiff_vertex l hz
    have hw' := side_subset_sdiff_vertex l hw
    refine (T.face_side F l).injOn hz hw ?_
    rw [← hproj z hz' (hpun z hz'), ← hproj w hw' (hpun w hw')]
    exact congrArg (fun x => (G.proj k x : S.carrier)) (Subtype.ext e)
  · intro y hy
    obtain ⟨t, ht, hty⟩ := id hy
    have hyp : y ∈ (G.piece k).punctured := hty ▸ ((Tp k).edge _).notMem_marked t ht
    have hye : (G.proj k ⟨y, hyp⟩ : S.carrier) ∈ (T.edge (T.side F l)).inner := by
      rw [← hd, ← h.1]
      exact ⟨⟨y, hyp⟩, hy, rfl⟩
    obtain ⟨w, hw, e⟩ := (T.face_side F l).surjOn hye
    have hw' := side_subset_sdiff_vertex l hw
    refine ⟨w, hw, congrArg Subtype.val (eq_of_proj_eq h (x := ⟨_, hpun w hw'⟩) (y := ⟨y, hyp⟩)
      (((Tp k).face_side f _).mapsTo (hs l hw)) hy (Subtype.ext ?_))⟩
    exact (hproj w hw' (hpun w hw')).trans e

/-- In a triangulation by glued triangles the parameters of two sides over one edge match. -/
theorem markedFace_planeSide {F E : Type*} (lam : Surface.IdealTriangulation S.punctured F E)
    {f g : F} {k l : Fin 3} (hne : (f, k) ≠ (g, l)) (hs : lam.side f k = lam.side g l) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    lam.markedFace f (planeSide k t) = lam.markedFace g (planeSide l (1 - t)) := by
  have ht' : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rw [lam.markedFace_of_mem f (Surface.IdealTriangulation.planeSide_mem k ht),
    lam.markedFace_of_mem g (Surface.IdealTriangulation.planeSide_mem l ht')]
  refine congrArg Subtype.val (lam.faceMap_eq_faceMap_iff.2 (.inr ⟨k, l, hne, hs, ?_⟩))
  simp [Surface.planeToTriangle_planeSide, Surface.sideAt_add_two, Surface.sideAt_add_one,
    Surface.sideAt_self]

/-- **Smooth triangulations of the pieces.**  A smooth triangulation of the punctured surface with
the edges of `T` lifts to smooth triangulations of the pieces with the edges of `Tp`; the
projections keep barycentric coordinates. -/
theorem exists_isSmooth_piece (h : G.IsCompatible T Tp π)
    {lam : Surface.IdealTriangulation S.punctured (Fin T.numFaces) (Fin T.numEdges)}
    (hs : lam.IsSmooth (𝓡∂ 2) (Manifold.Orientation.ofOther S.puncturedOrientation))
    (he : ∀ e, Subtype.val '' lam.edgeSet e = (T.edge e).inner) :
    ∃ (φ : (Σ k, Fin (Tp k).numFaces) ≃ Fin T.numFaces)
      (μ : ∀ k, Surface.IdealTriangulation (G.piece k).punctured (Fin (Tp k).numFaces)
        (Fin (Tp k).numEdges)),
      (∀ k, (μ k).IsSmooth (𝓡∂ 2)
        (Manifold.Orientation.ofOther (G.piece k).puncturedOrientation)) ∧
      (∀ k e, Subtype.val '' (μ k).edgeSet e = ((Tp k).edge e).inner) ∧
      (∀ k f l, π k ((μ k).side f l) = lam.side (φ ⟨k, f⟩) l) ∧
      ∀ k f x, G.proj k ((μ k).faceMap f x) = lam.faceMap (φ ⟨k, f⟩) x := by
  obtain ⟨T', eE, eF, hside, hface, hedge⟩ := lam.exists_other
    ((Manifold.Orientation.preserves_ofOther_iff _ _ _).2
      (S.orientation.isOrientationPreserving_restrict S.punctured)) hs
  have hT' : ∀ e, (T'.edge (eE.symm e)).inner = (T.edge e).inner := fun e => by
    rw [hedge, eE.apply_symm_apply, he]
  have h' : G.IsCompatible T' Tp fun k e => eE.symm (π k e) := by
    refine ⟨fun k e => (h.1 k e).trans (hT' _).symm, fun i => ?_, fun c => ?_⟩
    · obtain ⟨k, e, hke⟩ := h.2.1 (eE i)
      exact ⟨k, e, (eE.symm_apply_eq).2 hke⟩
    · obtain ⟨i, hi⟩ := h.2.2 c
      exact ⟨eE.symm i, hi.trans (hT' i).symm⟩
  obtain ⟨φ, hφ⟩ := h'.exists_face_equiv
  choose ψ d hc hV hI hS hd hp using fun k f => exists_lift_face h' k f (hφ k f).1
  have hd' : ∀ k f l, π k ((Tp k).side f (l + d k f)) = lam.side (eF (φ ⟨k, f⟩)) l :=
    fun k f l => by rw [← hside, ← hd, eE.apply_symm_apply]
  have key : ∀ k, ∃ μ : Surface.IdealTriangulation (G.piece k).punctured (Fin (Tp k).numFaces)
      (Fin (Tp k).numEdges), (∀ f l, μ.side f l = (Tp k).side f (l + d k f)) ∧
      (∀ f (x : idealTriangle), (μ.faceMap f x : (G.piece k).carrier) =
        ψ k f (triangleToPlane x)) ∧ ∀ e, Subtype.val '' μ.edgeSet e = ((Tp k).edge e).inner := by
    intro k
    refine exists_idealTriangulation_of_closedFace (hc k) (hV k) (hI k) (hS k)
      fun f l g m hne e t ht => ?_
    have ht' : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hz : ∀ (l : Fin 3) {t}, t ∈ Ioo (0 : ℝ) 1 → planeSide l t ∈ stdTriangleSide l :=
      fun l t ht => Surface.image_planeSide l ▸ mem_image_of_mem _ ht
    have hm : ∀ f (l : Fin 3) {t}, t ∈ Ioo (0 : ℝ) 1 → ψ k f (planeSide l t) ∈
        (G.piece k).punctured := fun f l t ht hm => by
      have h1 := side_subset_sdiff_vertex l (hz l ht)
      exact h1.2 ((hV k f _ h1.1).1 hm)
    refine congrArg Subtype.val (eq_of_proj_eq h (x := ⟨_, hm f l ht⟩) (y := ⟨_, hm g m ht'⟩)
      ((hS k f l).mapsTo (hz l ht)) (e ▸ (hS k g m).mapsTo (hz m ht')) (Subtype.ext ?_))
    rw [hp k f _ (side_subset_sdiff_vertex l (hz l ht)),
      hp k g _ (side_subset_sdiff_vertex m (hz m ht')), hface, hface]
    refine markedFace_planeSide lam (fun he' => hne ?_) (by rw [← hd', ← hd', e]) ht
    obtain ⟨h1, h2⟩ := Prod.mk.inj he'
    have h3 := φ.injective (eF.injective h1)
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h3
    rw [h3, h2]
  choose μ hμ hμf hμe using key
  have hproj : ∀ k f x, G.proj k ((μ k).faceMap f x) = lam.faceMap ((φ.trans eF) ⟨k, f⟩) x := by
    intro k f x
    have hx : triangleToPlane x ∈ stdTriangle \ range stdTriangleVertex := by
      refine ⟨triangleToPlane_mem (Surface.toSimplex x), fun hv => ?_⟩
      obtain ⟨i, hi⟩ := (triangleToPlane_mem_range_vertex_iff (Surface.toSimplex x)).1 hv
      exact x.2.2 i hi
    refine Subtype.ext (((congrArg (fun y => (G.proj k y : S.carrier)) (Subtype.ext (hμf k f x))
      ).trans (hp k f _ hx ((hμf k f x) ▸ ((μ k).faceMap f x).2))).trans ?_)
    have hx2 : planeToTriangle (triangleToPlane x) ∈ idealTriangle := by
      rw [Surface.planeToTriangle_triangleToPlane x.2]
      exact x.2
    rw [hface, lam.markedFace_of_mem _ hx2]
    exact congrArg (fun y => (lam.faceMap _ y : S.carrier))
      (Subtype.ext (Surface.planeToTriangle_triangleToPlane x.2))
  exact ⟨φ.trans eF, μ, fun k => hs.of_comp_faceMap (G.proj_contMDiff k)
    ((Manifold.Orientation.preserves_ofOther_iff _ _ _).2 (G.proj_orientation k)) _ (hproj k), hμe,
    fun k f l => by rw [hμ, hd']; rfl, hproj⟩

end Links5
