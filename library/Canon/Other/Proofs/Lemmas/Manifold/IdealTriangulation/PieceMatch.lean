import Canon.Other.Proofs.Lemmas.Manifold.SurfaceGluing.Factor
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceGluing.FacePiece
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.TriangleChart
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.FaceCorrespondence
import Canon.Other.Proofs.Lemmas.Skein.ChekhovFock.Adjacency

/-!
# Two cuttings into the triangles of one triangulation

Two cuttings of a surface into ideal triangles along the edges of one triangulation differ by a
bijection of the pieces and diffeomorphisms of the punctured pieces over the surface. These
preserve orientation, carry edges to edges over the same edge and keep the cyclic order of the
sides, so also the skew adjacency matrices.

## Main results

* `Canon.SurfaceGluing.exists_pieceMatch`: the bijection, diffeomorphisms and maps of edges.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Function

namespace Canon

namespace SurfaceGluing

variable {S : MarkedSurface} {T : IdealTriangulation S}
  {G : SurfaceGluing S} {Tp : ∀ k, IdealTriangulation (G.piece k)}
  {π : ∀ k, Fin (Tp k).numEdges → Fin T.numEdges}
  {G' : SurfaceGluing S} {Tp' : ∀ k, IdealTriangulation (G'.piece k)}
  {π' : ∀ k, Fin (Tp' k).numEdges → Fin T.numEdges}
  (htri : ∀ k, (G.piece k).IsIdealTriangle) (hG : G.IsCompatible T Tp π)
  (htri' : ∀ k, (G'.piece k).IsIdealTriangle) (hG' : G'.IsCompatible T Tp' π')

include htri in
/-- An interior point of a triangle piece is inside its face. -/
lemma exists_faceLift_eq {k : Fin G.numPieces} (f : Fin (Tp k).numFaces)
    {x : (G.piece k).punctured} (hx : (𝓡∂ 2).IsInteriorPoint x) :
    ∃ z ∈ stdTriangleInterior, faceLift Tp k f z = x := by
  have hx' : (x : (G.piece k).carrier) ∈ (G.piece k).interior :=
    ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val.1 hx
  rcases (Tp k).cover x.1 with hm | ⟨e, he⟩ | ⟨g, z, hz, ez⟩
  · exact absurd hm x.2
  · exact absurd ((htri k).edge_isBoundary (Tp k) e he)
      ((𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left hx')
  · obtain rfl := (htri k).face_eq (Tp k) g f
    exact ⟨z, hz, Subtype.ext
      ((coe_faceLift k g (interior_subset_sdiff_vertex hz)).trans ez)⟩

include htri hG in
/-- An interior point of a triangle piece lies over no edge. -/
lemma proj_notMem_inner_of_isInteriorPoint {k : Fin G.numPieces} {x : (G.piece k).punctured}
    (hx : (𝓡∂ 2).IsInteriorPoint x) (i : Fin T.numEdges) :
    (G.proj k x : S.carrier) ∉ (T.edge i).inner := by
  obtain ⟨hF, -⟩ := (htri k).numFaces_eq_one_and_side_injective (Tp k)
  obtain ⟨z, hz, rfl⟩ := exists_faceLift_eq htri (⟨0, by omega⟩ : Fin (Tp k).numFaces) hx
  exact pieceFace_notMem_inner k _ hG hz i

include htri hG in
/-- Over the image of an interior point of a triangle piece there is no other point. -/
lemma eq_of_proj_eq_of_isInteriorPoint {k : Fin G.numPieces} {x : (G.piece k).punctured}
    (hx : (𝓡∂ 2).IsInteriorPoint x) {j : Fin G.numPieces} {y : (G.piece j).punctured}
    (e : G.proj j y = G.proj k x) :
    (⟨k, x⟩ : Σ j, (G.piece j).punctured) = ⟨j, y⟩ :=
  G.injective_off_cut ⟨k, x⟩ ⟨j, y⟩ e.symm fun c hc => by
    obtain ⟨i, hi⟩ := hG.2.2 c
    exact proj_notMem_inner_of_isInteriorPoint htri hG hx i (hi ▸ hc)

omit G' Tp' π' in
include htri in
/-- The interior of a punctured triangle piece is dense and not empty. -/
lemma dense_interior_piece (k : Fin G.numPieces) (T' : IdealTriangulation (G.piece k)) :
    Dense {x : (G.piece k).punctured | (𝓡∂ 2).IsInteriorPoint x} ∧
      ∃ x : (G.piece k).punctured, (𝓡∂ 2).IsInteriorPoint x := by
  obtain ⟨hF, -⟩ := (htri k).numFaces_eq_one_and_side_injective T'
  set f : Fin T'.numFaces := ⟨0, by omega⟩
  have hmem : ∀ z ∈ stdTriangleInterior, ∃ x : (G.piece k).punctured,
      (x : (G.piece k).carrier) = T'.face f z ∧ (𝓡∂ 2).IsInteriorPoint x := fun z hz =>
    ⟨⟨_, T'.notMem_marked f z hz⟩, rfl,
      ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val.2 (T'.face_mem_interior f hz)⟩
  refine ⟨?_, (hmem (EuclideanSpace.single (0 : Fin 2) (1 / 4) +
    EuclideanSpace.single (1 : Fin 2) (1 / 4)) (by norm_num [stdTriangleInterior])).imp
      fun x hx => hx.2⟩
  intro x
  rw [closure_subtype]
  obtain ⟨z, hz, e⟩ := ((htri k).bijOn_face_truncated T' f).surjOn x.2
  refine e ▸ closure_mono ?_ ((((T'.face_continuousOn f).continuousWithinAt hz.1).mono
    stdTriangleInterior_subset).mem_closure_image (stdTriangle_subset_closure_interior hz.1))
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨y, hy, hy'⟩ := hmem w hw
  exact ⟨y, hy', hy⟩

include htri hG hG' in
/-- A piece maps continuously over the surface to a piece of the other cutting. -/
lemma exists_lift_piece (k : Fin G.numPieces) :
    ∃ k', ∃ φ : (G.piece k).punctured → (G'.piece k').punctured, Continuous φ ∧
      ∀ x, G'.proj k' (φ x) = G.proj k x := by
  obtain ⟨hF, -⟩ := (htri k).numFaces_eq_one_and_side_injective (Tp k)
  set f : Fin (Tp k).numFaces := ⟨0, by omega⟩
  obtain ⟨e, hec, hem, -, he⟩ := (htri k).exists_face_inverse (Tp k) f
  have hIc : Convex ℝ stdTriangleInterior := interior_stdTriangle ▸ convex_stdTriangle.interior
  have hlift : ContinuousOn (faceLift Tp k f) truncatedTriangle :=
    Topology.IsInducing.subtypeVal.continuousOn_iff.2
      ((((Tp k).face_continuousOn f).mono fun z hz => hz.1).congr fun z hz => coe_faceLift k f hz)
  obtain ⟨k', g, hgc, hg⟩ := G'.exists_lift_extend stdTriangleInterior_subset_truncatedTriangle
    (fun z hz => stdTriangle_subset_closure_interior hz.1) hIc.isPreconnected
    ⟨EuclideanSpace.single (0 : Fin 2) (1 / 4) + EuclideanSpace.single (1 : Fin 2) (1 / 4),
      by norm_num [stdTriangleInterior]⟩
    (fun z _ U hU => by
      obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
      exact ⟨Metric.ball z ε, Metric.ball_mem_nhds z hε, hεU,
        ((convex_ball z ε).inter hIc).isPreconnected⟩)
    ((G.proj_contMDiff k).continuous.comp_continuousOn hlift)
    fun z hz c hc => by
      obtain ⟨i, hi⟩ := hG'.2.2 c
      exact pieceFace_notMem_inner k f hG hz i (hi ▸ hc)
  refine ⟨k', fun x => g (e x), hgc.comp_continuous (hec.comp continuous_subtype_val)
    fun x => hem x.2, fun x => ?_⟩
  rw [hg _ (hem x.2), comp_apply, show faceLift Tp k f (e x) = x from
    Subtype.ext ((coe_faceLift k f (hem x.2)).trans (he x))]

include htri hG htri' hG' in
/-- Each piece is diffeomorphic over the surface to a piece of the other cutting. -/
theorem exists_diffeomorph_piece (k : Fin G.numPieces) :
    ∃ k', ∃ φ : (G.piece k).punctured ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ (G'.piece k').punctured,
      ∀ x, G'.proj k' (φ x) = G.proj k x := by
  obtain ⟨k', φ, hφc, hφ⟩ := exists_lift_piece htri hG hG' k
  obtain ⟨j, ψ, hψc, hψ⟩ := exists_lift_piece htri' hG' hG k'
  obtain ⟨hd, x₀, hx₀⟩ := dense_interior_piece htri k (Tp k)
  obtain rfl : k = j :=
    congrArg Sigma.fst (eq_of_proj_eq_of_isInteriorPoint htri hG hx₀ ((hψ _).trans (hφ x₀)))
  have h₁ : ∀ x, ψ (φ x) = x := congrFun ((hψc.comp hφc).ext_on hd continuous_id fun x hx =>
    (eq_of_heq (Sigma.mk.inj (eq_of_proj_eq_of_isInteriorPoint htri hG hx
      ((hψ _).trans (hφ x)))).2).symm)
  obtain ⟨hd', -⟩ := dense_interior_piece htri' k' (Tp' k')
  have h₂ : ∀ y, φ (ψ y) = y := congrFun ((hφc.comp hψc).ext_on hd' continuous_id fun y hy =>
    (eq_of_heq (Sigma.mk.inj (eq_of_proj_eq_of_isInteriorPoint htri' hG' hy
      ((hφ _).trans (hψ y)))).2).symm)
  exact ⟨k', ⟨⟨φ, ψ, h₁, h₂⟩, G'.contMDiff_lift (G.proj_contMDiff k) hφc hφ,
    G.contMDiff_lift (G'.proj_contMDiff k') hψc hψ⟩, hφ⟩

/-- A diffeomorphism of triangle pieces over the surface turns the sides round. -/
theorem exists_rotation_of_proj_eq (htri : ∀ k, (G.piece k).IsIdealTriangle)
    (htri' : ∀ k, (G'.piece k).IsIdealTriangle)
    (hG' : G'.IsCompatible T Tp' π') {k : Fin G.numPieces} {k' : Fin G'.numPieces}
    (φ : (G.piece k).punctured ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ (G'.piece k').punctured)
    (hφ : ∀ x, G'.proj k' (φ x) = G.proj k x)
    (f : Fin (Tp k).numFaces) (f' : Fin (Tp' k').numFaces) :
    ∃ d : Fin 3, ∀ n (x : (G.piece k).punctured),
      (φ x : (G'.piece k').carrier) ∈ ((Tp' k').edge ((Tp' k').side f' (n + d))).inner ↔
        (x : (G.piece k).carrier) ∈ ((Tp k).edge ((Tp k).side f n)).inner := by
  obtain ⟨e, hec, hem, hel, he⟩ := (htri k).exists_face_inverse (Tp k) f
  obtain ⟨e', hec', hem', hel', he'⟩ := (htri' k').exists_face_inverse (Tp' k') f'
  set h := fun z => e' (φ (faceLift Tp k f z)) with hh
  set h' := fun z => e (φ.symm (faceLift Tp' k' f' z)) with hh'
  have hl : ∀ z ∈ truncatedTriangle, ∀ x : (G.piece k).punctured,
      (Tp k).face f z = x → faceLift Tp k f z = x :=
    fun z hz x hx => Subtype.ext ((coe_faceLift k f hz).trans hx)
  have hl' : ∀ z ∈ truncatedTriangle, ∀ x : (G'.piece k').punctured,
      (Tp' k').face f' z = x → faceLift Tp' k' f' z = x :=
    fun z hz x hx => Subtype.ext ((coe_faceLift k' f' hz).trans hx)
  have hm : MapsTo h truncatedTriangle truncatedTriangle := fun z _ => hem' (Subtype.prop _)
  have hm' : MapsTo h' truncatedTriangle truncatedTriangle := fun z _ => hem (Subtype.prop _)
  have hc : ContinuousOn h truncatedTriangle :=
    (hec'.comp (continuous_subtype_val.comp φ.continuous)).comp_continuousOn
      (Topology.IsInducing.subtypeVal.continuousOn_iff.2
        ((((Tp k).face_continuousOn f).mono fun z hz => hz.1).congr fun z hz => coe_faceLift k f hz))
  have hc' : ContinuousOn h' truncatedTriangle :=
    (hec.comp (continuous_subtype_val.comp φ.symm.continuous)).comp_continuousOn
      (Topology.IsInducing.subtypeVal.continuousOn_iff.2
        ((((Tp' k').face_continuousOn f').mono fun z hz => hz.1).congr
          fun z hz => coe_faceLift k' f' hz))
  have hlift : ∀ z ∈ truncatedTriangle,
      faceLift Tp' k' f' (h z) = φ (faceLift Tp k f z) := fun z hz =>
    hl' _ (hm hz) _ (he' _)
  have hinv : InvOn h' h truncatedTriangle truncatedTriangle := by
    refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · show e (φ.symm (faceLift Tp' k' f' (h z))) = z
      rw [hlift z hz, φ.symm_apply_apply, coe_faceLift k f hz]
      exact hel hz.1
    · show e' (φ (faceLift Tp k f (h' z))) = z
      rw [show faceLift Tp k f (h' z) = φ.symm (faceLift Tp' k' f' z) from
        hl _ (hm' hz) _ (he _), φ.apply_symm_apply, coe_faceLift k' f' hz]
      exact hel' hz.1
  have hin : ∀ {j : Fin G.numPieces} (g : Fin (Tp j).numFaces), ∀ z ∈ truncatedTriangle,
      (𝓡∂ 2).IsInteriorPoint (faceLift Tp j g z) ↔ z ∈ stdTriangleInterior := by
    intro j g z hz
    refine ⟨fun hx => ?_, fun hi => ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val.2 ?_⟩
    · obtain ⟨w, hw, ew⟩ := exists_faceLift_eq htri g hx
      have := congrArg Subtype.val ew
      rw [coe_faceLift j g hz, coe_faceLift j g (interior_subset_sdiff_vertex hw)] at this
      exact ((Tp j).eq_of_face_eq_interior hz.1 hw this.symm).2 ▸ hw
    · rw [coe_faceLift j g hz]
      exact (Tp j).face_mem_interior g hi
  have hin' : ∀ z ∈ truncatedTriangle,
      (𝓡∂ 2).IsInteriorPoint (faceLift Tp' k' f' z) ↔ z ∈ stdTriangleInterior := by
    intro z hz
    refine ⟨fun hx => ?_, fun hi => ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val.2 ?_⟩
    · obtain ⟨w, hw, ew⟩ := exists_faceLift_eq htri' f' hx
      have := congrArg Subtype.val ew
      rw [coe_faceLift k' f' hz, coe_faceLift k' f' (interior_subset_sdiff_vertex hw)] at this
      exact ((Tp' k').eq_of_face_eq_interior hz.1 hw this.symm).2 ▸ hw
    · rw [coe_faceLift k' f' hz]
      exact (Tp' k').face_mem_interior f' hi
  have hint : ∀ z ∈ truncatedTriangle, h z ∈ stdTriangleInterior ↔ z ∈ stdTriangleInterior :=
    fun z hz => by
      rw [← hin' _ (hm hz), hlift z hz, ← (φ.isLocalDiffeomorph _).isInteriorPoint_iff (by simp),
        hin f z hz]
  obtain ⟨c, hci⟩ : stdTriangleInterior.Nonempty := ⟨EuclideanSpace.single (0 : Fin 2) (1 / 4) +
    EuclideanSpace.single (1 : Fin 2) (1 / 4), by norm_num [stdTriangleInterior]⟩
  have hopen : IsOpen stdTriangleInterior := interior_stdTriangle ▸ isOpen_interior
  have hce : ∀ v ∈ stdTriangleInterior, pieceFace Tp' k' f' (h v) = pieceFace Tp k f v :=
    fun v hv => by
      show (G'.proj k' _ : S.carrier) = _
      rw [hlift v (stdTriangleInterior_subset_truncatedTriangle hv), hφ]
      rfl
  have ho : IsOrientationPreservingAt h c := by
    have hhc : h c ∈ stdTriangleInterior :=
      (hint c (stdTriangleInterior_subset_truncatedTriangle hci)).2 hci
    refine (positivelyEmbeds_pieceFace k' f' hhc).isOrientationPreservingAt hopen hci
      (hc.mono stdTriangleInterior_subset_truncatedTriangle)
      (hinv.1.injOn.mono stdTriangleInterior_subset_truncatedTriangle) hopen hhc
      ((continuousOn_pieceFace k' f').mono interior_subset_sdiff_vertex)
      (injOn_pieceFace k' f' hG') ((positivelyEmbeds_pieceFace k f hci).congr ?_)
    filter_upwards [hopen.mem_nhds hci] with v hv
    exact (hce v hv).symm
  obtain ⟨d, hd⟩ := exists_rotation_of_truncatedTriangle hc hc' hm hm' hinv hint hci ho
  refine ⟨d, fun n x => ?_⟩
  have hx : faceLift Tp k f (e x) = x := hl _ (hem x.2) _ (he _)
  have key : ∀ {P : MarkedSurface} (U : IdealTriangulation P) (u : Fin U.numFaces) (m : Fin 3),
      P.IsIdealTriangle → ∀ z ∈ truncatedTriangle,
        U.face u z ∈ (U.edge (U.side u m)).inner ↔ z ∈ stdTriangleSide m := by
    refine fun U u m hP z hz => ⟨fun hi => ?_, fun hs => (U.face_side u m).mapsTo hs⟩
    obtain ⟨w, hw, ew⟩ := (U.face_side u m).surjOn hi
    exact (hP.bijOn_face U u).injOn (stdTriangleSide_subset m hw) hz.1 ew ▸ hw
  have hy : (Tp' k').face f' (h (e x)) = φ x := by
    rw [← coe_faceLift k' f' (hm (hem x.2)), hlift _ (hem x.2), hx]
  rw [← hy, key _ f' _ (htri' k') _ (hm (hem x.2)), hd n _ (hem x.2), ← key _ f n (htri k) _
    (hem x.2), he]

include htri hG htri' hG' in
/-- Two cuttings into the triangles of one triangulation differ by a bijection of the pieces,
orientation preserving diffeomorphisms over the surface and bijections of the edges, which lie
over the same edges and keep the skew adjacency matrices. -/
theorem exists_pieceMatch :
    ∃ σ : Fin G.numPieces ≃ Fin G'.numPieces,
    ∃ φ : ∀ k, (G.piece k).punctured ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ (G'.piece (σ k)).punctured,
    ∃ ε : ∀ k, Fin (Tp k).numEdges ≃ Fin (Tp' (σ k)).numEdges,
      (∀ k x, G'.proj (σ k) (φ k x) = G.proj k x) ∧
      (∀ k, IsOrientationPreserving (G.piece k).puncturedOrientation
        (G'.piece (σ k)).puncturedOrientation (φ k)) ∧
      (∀ k e, π' (σ k) (ε k e) = π k e) ∧
      (∀ k f f', IsRotation (ε k ∘ (Tp k).side f) ((Tp' (σ k)).side f')) ∧
      (∀ k i j, (Tp' (σ k)).gluing.skewAdjacency (ε k i) (ε k j) =
        (Tp k).gluing.skewAdjacency i j) ∧
      ∀ k e (x : (G.piece k).punctured),
        (φ k x : (G'.piece (σ k)).carrier) ∈ ((Tp' (σ k)).edge (ε k e)).inner ↔
          (x : (G.piece k).carrier) ∈ ((Tp k).edge e).inner := by
  classical
  choose s φ hφ using exists_diffeomorph_piece htri hG htri' hG'
  have hinj : Injective s := fun k l hkl => by
    obtain ⟨-, x, hx⟩ := dense_interior_piece htri k (Tp k)
    have aux : ∀ {j} (_ : s l = j) (y : (G'.piece j).punctured),
        ∃ z, G.proj l z = G'.proj j y := fun h y => by
      subst h
      exact ⟨(φ l).symm y, by rw [← hφ l, (φ l).apply_symm_apply]⟩
    obtain ⟨z, hz⟩ := aux hkl.symm (φ k x)
    exact congrArg Sigma.fst (eq_of_proj_eq_of_isInteriorPoint htri hG hx (hz.trans (hφ k x)))
  have hsurj : Surjective s := fun k' => by
    obtain ⟨k, ψ, hψ⟩ := exists_diffeomorph_piece htri' hG' htri hG k'
    obtain ⟨-, y, hy⟩ := dense_interior_piece htri' k' (Tp' k')
    exact ⟨k, (congrArg Sigma.fst (eq_of_proj_eq_of_isInteriorPoint htri' hG' hy
      (show G'.proj (s k) (φ k (ψ y)) = G'.proj k' y from (hφ _ _).trans (hψ y)))).symm⟩
  let σ := Equiv.ofBijective s ⟨hinj, hsurj⟩
  have hf : ∀ {P : MarkedSurface} (h : P.IsIdealTriangle) (U : IdealTriangulation P),
      Nonempty (Fin U.numFaces) := fun h U => ⟨⟨0, by
    have := (h.numFaces_eq_one_and_side_injective U).1
    omega⟩⟩
  let f : ∀ k, Fin (Tp k).numFaces := fun k => (hf (htri k) (Tp k)).some
  let f' : ∀ k, Fin (Tp' k).numFaces := fun k => (hf (htri' k) (Tp' k)).some
  have hbij : ∀ {P : MarkedSurface} (h : P.IsIdealTriangle) (U : IdealTriangulation P)
      (u : Fin U.numFaces), Bijective (U.side u) := fun h U u =>
    ⟨(h.numFaces_eq_one_and_side_injective U).2 u, h.exists_side U u⟩
  choose d hd using fun k =>
    exists_rotation_of_proj_eq htri htri' hG' (φ k) (hφ k) (f k) (f' (s k))
  let S₁ := fun k => Equiv.ofBijective _ (hbij (htri k) (Tp k) (f k))
  let ε : ∀ k, Fin (Tp k).numEdges ≃ Fin (Tp' (s k)).numEdges := fun k =>
    (S₁ k).symm.trans ((Equiv.addRight (d k)).trans
      (Equiv.ofBijective _ (hbij (htri' (s k)) (Tp' (s k)) (f' (s k)))))
  have hε : ∀ k n, ε k ((Tp k).side (f k) n) = (Tp' (s k)).side (f' (s k)) (n + d k) :=
    fun k n => by
      show (Tp' (s k)).side (f' (s k)) ((S₁ k).symm ((S₁ k) n) + d k) = _
      rw [Equiv.symm_apply_apply]
  have hedge : ∀ k e (x : (G.piece k).punctured),
      (φ k x : (G'.piece (s k)).carrier) ∈ ((Tp' (s k)).edge (ε k e)).inner ↔
        (x : (G.piece k).carrier) ∈ ((Tp k).edge e).inner := fun k e x => by
    obtain ⟨n, rfl⟩ := (htri k).exists_side (Tp k) (f k) e
    rw [hε k n]
    exact hd k n x
  have hrot : ∀ k, IsRotation (ε k ∘ (Tp k).side (f k)) ((Tp' (s k)).side (f' (s k))) :=
    fun k => ⟨d k, hε k⟩
  refine ⟨σ, φ, ε, hφ, fun k => G'.isOrientationPreserving_lift (G.proj_orientation k)
    (φ k).contMDiff (hφ k), fun k e => ?_,
    fun k g g' => ?_, fun k i j => ?_, hedge⟩
  · show π' (s k) (ε k e) = π k e
    obtain ⟨x, hx⟩ := ((Tp k).edge e).inner_nonempty
    have hxm : x ∈ (G.piece k).punctured := by
      obtain ⟨t, ht, rfl⟩ := hx
      exact ((Tp k).edge e).notMem_marked t ht
    by_contra hne
    refine (T.edge_disjoint hne).notMem_of_mem_left
      ((hG'.1 (s k) (ε k e)).subset ⟨φ k ⟨x, hxm⟩, (hedge k e _).2 hx, rfl⟩) ?_
    show (G'.proj (s k) (φ k ⟨x, hxm⟩) : S.carrier) ∈ _
    rw [hφ]
    exact (hG.1 k e).subset ⟨⟨x, hxm⟩, hx, rfl⟩
  · obtain rfl := (htri k).face_eq (Tp k) g (f k)
    obtain rfl := (htri' (s k)).face_eq (Tp' (s k)) g' (f' (s k))
    exact hrot k
  · show (Tp' (s k)).gluing.skewAdjacency (ε k i) (ε k j) = _
    rw [TriangleGluing.skewAdjacency_eq_sum, TriangleGluing.skewAdjacency_eq_sum,
      Fintype.sum_eq_single (f' (s k))
        (fun u hu => absurd ((htri' (s k)).face_eq (Tp' (s k)) u (f' (s k))) hu),
      Fintype.sum_eq_single (f k) (fun u hu => absurd ((htri k).face_eq (Tp k) u (f k)) hu)]
    show TriangleGluing.faceSkew ((Tp' (s k)).side (f' (s k))) (ε k i) (ε k j) =
      TriangleGluing.faceSkew ((Tp k).side (f k)) i j
    rw [← TriangleGluing.faceSkew_congr (hrot k)]
    simp [TriangleGluing.faceSkew, (ε k).apply_eq_iff_eq]

end SurfaceGluing

end Canon

end
