import Canon.Other.Proofs.Lemmas.Manifold.IdealPolygon.Glue
import Canon.Other.Proofs.Lemmas.Manifold.IdealPolygon.Chords
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.EdgeRegion
import Canon.Other.Proofs.Lemmas.Skein.ChekhovFock.Adjacency
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# Polygons made of faces

Faces of an ideal triangulation glued along some of their edges form a polygon: a single face is
one, and a face outside a polygon is added along an edge that one of its sides shares with the
boundary. The boundary of such a polygon is bounded by the skeleton in the sense of
`PolygonChart.IsBoundedBy`.
-/

noncomputable section

open scoped Real Topology Manifold
open Set Metric Function

namespace Canon

variable {S : MarkedSurface}

/-- The polygon `χ` is made of the faces in `Fs` glued along the edges in `Es`: each of these
faces sits in the disc by `emb`, they cover it, their sides along other edges lie on the circle,
and a point of the circle off the corners comes from one of them only. -/
structure IsFacePolygon (T : IdealTriangulation S) (χ : PolygonChart S)
    (emb : Fin T.numFaces → EuclideanSpace ℝ (Fin 2) → ℂ) (Fs : Finset (Fin T.numFaces))
    (Es : Finset (Fin T.numEdges)) : Prop where
  mapsTo : ∀ f ∈ Fs, MapsTo (emb f) stdTriangle (closedBall 0 1)
  mapsTo_interior : ∀ f ∈ Fs, MapsTo (emb f) stdTriangleInterior (ball 0 1)
  continuousOn : ∀ f ∈ Fs, ContinuousOn (emb f) stdTriangle
  injOn : ∀ f ∈ Fs, InjOn (emb f) stdTriangle
  apply_eq : ∀ f ∈ Fs, ∀ q ∈ stdTriangle, χ.toFun (emb f q) = T.face f q
  region_eq : χ.region = (⋃ f ∈ Fs, T.openFace f) ∪ ⋃ j ∈ Es, (T.edge j).inner
  cover : ∀ z ∈ closedBall (0 : ℂ) 1, ∃ f ∈ Fs, ∃ q ∈ stdTriangle, emb f q = z
  unique : ∀ z ∈ sphere (0 : ℂ) 1, χ.toFun z ∉ S.marked → ∀ f ∈ Fs, ∀ g ∈ Fs,
    ∀ q ∈ stdTriangle, ∀ q' ∈ stdTriangle, emb f q = z → emb g q' = z → f = g ∧ q = q'
  mem_of_side : ∀ f k, T.side f k ∈ Es → f ∈ Fs

namespace IsFacePolygon

variable {T : IdealTriangulation S} {χ : PolygonChart S}
  {emb : Fin T.numFaces → EuclideanSpace ℝ (Fin 2) → ℂ} {Fs : Finset (Fin T.numFaces)}
  {Es : Finset (Fin T.numEdges)}

/-- An edge lies in the polygon exactly when it is one of the glued ones. -/
lemma inner_inter_region (h : IsFacePolygon T χ emb Fs Es) {j : Fin T.numEdges} (hj : j ∉ Es) :
    Disjoint (T.edge j).inner χ.region := by
  rw [h.region_eq, disjoint_union_right]
  refine ⟨disjoint_iUnion₂_right.2 fun f _ => T.edge_face_disjoint j f,
    disjoint_iUnion₂_right.2 fun i hi => T.edge_disjoint (ne_of_mem_of_not_mem hi hj).symm⟩

/-- The sides along edges that are not glued lie on the circle. -/
lemma side_mem_sphere (h : IsFacePolygon T χ emb Fs Es) {f : Fin T.numFaces} (hf : f ∈ Fs)
    {k : Fin 3} (hk : T.side f k ∉ Es) {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ stdTriangleSide k) : emb f q ∈ sphere (0 : ℂ) 1 := by
  have hqD := h.mapsTo f hf (stdTriangleSide_subset k hq)
  rw [← ball_union_sphere] at hqD
  refine hqD.resolve_left fun hb => ?_
  exact (h.inner_inter_region hk).notMem_of_mem_left ((T.face_side f k).mapsTo hq)
    ⟨_, hb, h.apply_eq f hf q (stdTriangleSide_subset k hq)⟩

/-- A vertex of a face sits at a corner. -/
lemma vertex_mem_corners (h : IsFacePolygon T χ emb Fs Es) {f : Fin T.numFaces} (hf : f ∈ Fs)
    (n : Fin 3) : emb f (stdTriangleVertex n) ∈ sphere (0 : ℂ) 1 ∧
      χ.toFun (emb f (stdTriangleVertex n)) ∈ S.marked := by
  have hm : χ.toFun (emb f (stdTriangleVertex n)) ∈ S.marked := by
    rw [h.apply_eq f hf _ (stdTriangleVertex_mem n)]
    exact T.face_vertex_mem_marked f n
  refine ⟨?_, hm⟩
  have hqD := h.mapsTo f hf (stdTriangleVertex_mem n)
  rw [← ball_union_sphere] at hqD
  exact hqD.resolve_left fun hb => χ.marked_notMem _ hm ⟨_, hb, rfl⟩

/-- The corners are the images of the vertices. -/
lemma exists_vertex_of_corner (h : IsFacePolygon T χ emb Fs Es) {z : ℂ}
    (hz : z ∈ sphere (0 : ℂ) 1) (hm : χ.toFun z ∈ S.marked) :
    ∃ f ∈ Fs, ∃ n, emb f (stdTriangleVertex n) = z := by
  obtain ⟨f, hf, q, hq, rfl⟩ := h.cover z (sphere_subset_closedBall hz)
  rw [h.apply_eq f hf q hq] at hm
  obtain ⟨n, rfl⟩ := (T.face_mem_marked_iff hq).1 hm
  exact ⟨f, hf, n, rfl⟩

/-- A point of the circle off the corners lies on a side along an edge that is not glued. -/
lemma exists_side_of_sphere (h : IsFacePolygon T χ emb Fs Es) {z : ℂ}
    (hz : z ∈ sphere (0 : ℂ) 1) (hm : χ.toFun z ∉ S.marked) :
    ∃ f ∈ Fs, ∃ k, T.side f k ∉ Es ∧ ∃ q ∈ stdTriangleSide k, emb f q = z := by
  obtain ⟨f, hf, q, hq, rfl⟩ := h.cover z (sphere_subset_closedBall hz)
  rw [h.apply_eq f hf q hq] at hm
  rcases mem_stdTriangle_cases hq with hi | ⟨k, hk⟩ | ⟨n, rfl⟩
  · exact absurd (mem_sphere_zero_iff_norm.1 hz)
      (mem_ball_zero_iff.1 (h.mapsTo_interior f hf hi)).ne
  · refine ⟨f, hf, k, fun hE => ?_, q, hk, rfl⟩
    refine χ.sphere_notMem _ hz ?_
    show χ.toFun (emb f q) ∈ χ.region
    rw [h.apply_eq f hf q hq, h.region_eq]
    exact .inr (mem_biUnion hE ((T.face_side f k).mapsTo hk))
  · exact absurd (T.face_vertex_mem_marked f n) hm

/-- The circle is sent into the skeleton. -/
lemma mem_skeleton (h : IsFacePolygon T χ emb Fs Es) {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) :
    χ.toFun z ∈ (S.marked : Set S.carrier) ∪ ⋃ (j) (_ : j ∉ Es), (T.edge j).inner := by
  by_cases hm : χ.toFun z ∈ S.marked
  · exact .inl hm
  · obtain ⟨f, hf, k, hk, q, hq, rfl⟩ := h.exists_side_of_sphere hz hm
    rw [h.apply_eq f hf q (stdTriangleSide_subset k hq)]
    exact .inr (mem_iUnion₂.2 ⟨_, hk, (T.face_side f k).mapsTo hq⟩)

/-- A polygon of faces, carried along by a homeomorphism keeping interior and marked points, is
bounded by every triangulation whose skeleton contains the images of its sides that are not
glued. -/
theorem isBoundedBy (h : IsFacePolygon T χ emb Fs Es) {U : IdealTriangulation S}
    (φ : S.carrier ≃ₜ S.carrier) (hφ : ∀ x, φ x ∈ S.marked ↔ x ∈ S.marked)
    (hint : ∀ x, φ x ∈ S.boundary ↔ x ∈ S.boundary)
    (hsk : ∀ f ∈ Fs, ∀ k, T.side f k ∉ Es → φ '' (T.edge (T.side f k)).inner ⊆ U.skeleton) :
    (χ.map φ hφ).IsBoundedBy U where
  mem_skeleton z hz := by
    by_cases hm : χ.toFun z ∈ S.marked
    · exact .inl ((hφ _).2 hm)
    · obtain ⟨f, hf, k, hk, q, hq, rfl⟩ := h.exists_side_of_sphere hz hm
      refine hsk f hf k hk (mem_image_of_mem φ ?_)
      rw [h.apply_eq f hf q (stdTriangleSide_subset k hq)]
      exact (T.face_side f k).mapsTo hq
  injOn_arc a b hab hba hno' := by
    intro x hx y hy e
    replace e : χ.toFun (Circle.exp x) = χ.toFun (Circle.exp y) := φ.injective e
    have hno : ∀ θ ∈ Ioo a b, χ.toFun (Circle.exp θ) ∉ S.marked := fun θ hθ hm =>
      hno' θ hθ ((hφ _).2 hm)
    -- the arc runs along one side
    have hA : ∀ t, (Circle.exp t : ℂ) ∈ sphere (0 : ℂ) 1 := fun t =>
      mem_sphere_zero_iff_norm.2 (Circle.norm_coe _)
    have hcont : ContinuousOn (fun t : ℝ => (Circle.exp t : ℂ)) (Ioo a b) :=
      Continuous.continuousOn (by fun_prop)
    obtain ⟨f, hf, k, hk, qx, hqx, hex⟩ := h.exists_side_of_sphere (hA x) (hno x hx)
    have hall : ∀ t ∈ Ioo a b, ∃ q ∈ stdTriangleSide k, emb f q = Circle.exp t := by
      let K : Fin T.numFaces × Fin 3 → Set ℂ := fun p =>
        emb p.1 '' segment ℝ (stdTriangleVertex p.2) (stdTriangleVertex (p.2 + 1))
      have hKc : ∀ p : Fin T.numFaces × Fin 3, p.1 ∈ Fs → IsClosed (K p) := fun p hp =>
        ((segment_eq_image ℝ (stdTriangleVertex p.2) (stdTriangleVertex (p.2 + 1)) ▸
          isCompact_Icc.image (by fun_prop) :
            IsCompact (segment ℝ (stdTriangleVertex p.2) (stdTriangleVertex (p.2 + 1)))
          ).image_of_continuousOn ((h.continuousOn p.1 hp).mono
            (convex_stdTriangle.segment_subset (stdTriangleVertex_mem _)
              (stdTriangleVertex_mem _)))).isClosed
      have hKside : ∀ t ∈ Ioo a b, ∀ p : Fin T.numFaces × Fin 3, p.1 ∈ Fs →
          (Circle.exp t : ℂ) ∈ K p → ∃ q ∈ stdTriangleSide p.2, emb p.1 q = Circle.exp t := by
        intro t ht p hp ⟨q, hq, e⟩
        rw [← insert_endpoints_openSegment] at hq
        rcases hq with rfl | rfl | hq
        · exact absurd (e ▸ (h.vertex_mem_corners hp _).2) (hno t ht)
        · exact absurd (e ▸ (h.vertex_mem_corners hp _).2) (hno t ht)
        · exact ⟨q, hq, e⟩
      let others : Set ℂ := ⋃ p ∈ {p : Fin T.numFaces × Fin 3 | p.1 ∈ Fs ∧ p ≠ (f, k)}, K p
      have ho : IsClosed others := (toFinite _).isClosed_biUnion fun p hp => hKc p hp.1
      have hsub := (isPreconnected_Ioo.image _ hcont).subset_left_of_subset_union
        (u := othersᶜ) (v := (K (f, k))ᶜ) ho.isOpen_compl (hKc (f, k) hf).isOpen_compl
      intro t ht
      by_contra hnot
      have hcov : ∀ s ∈ Ioo a b, (Circle.exp s : ℂ) ∈ K (f, k) ∨ (Circle.exp s : ℂ) ∈ others := by
        intro s hs
        obtain ⟨g, hg, l, -, q, hq, e⟩ := h.exists_side_of_sphere (hA s) (hno s hs)
        have hmem : (Circle.exp s : ℂ) ∈ K (g, l) := ⟨q, openSegment_subset_segment ℝ _ _ hq, e⟩
        by_cases hp : (g, l) = (f, k)
        · exact .inl (hp ▸ hmem)
        · exact .inr (mem_biUnion (x := (g, l)) ⟨hg, hp⟩ hmem)
      have hdisj : ∀ s ∈ Ioo a b, (Circle.exp s : ℂ) ∈ others →
          (Circle.exp s : ℂ) ∉ K (f, k) := by
        intro s hs hso hsK
        obtain ⟨⟨g, l⟩, ⟨hg, hne⟩, hmem⟩ := mem_iUnion₂.1 hso
        obtain ⟨q, hq, e⟩ := hKside s hs (g, l) hg hmem
        obtain ⟨q', hq', e'⟩ := hKside s hs (f, k) hf hsK
        obtain ⟨rfl, rfl⟩ := h.unique _ (hA s) (hno s hs) g hg f hf q (stdTriangleSide_subset _ hq)
          q' (stdTriangleSide_subset _ hq') e e'
        refine hne (Prod.ext rfl ?_)
        by_contra hlk
        exact (disjoint_stdTriangleSide hlk).notMem_of_mem_left hq hq'
      have hpre := isPreconnected_iff_subset_of_disjoint_closed.1 (isPreconnected_Ioo.image _ hcont)
        (K (f, k)) others (hKc (f, k) hf) ho
        (by rintro _ ⟨s, hs, rfl⟩; exact hcov s hs)
        (by
          rw [eq_empty_iff_forall_notMem]
          rintro _ ⟨⟨s, hs, rfl⟩, h₁, h₂⟩
          exact hdisj s hs h₂ h₁)
      rcases hpre with hp | hp
      · exact hnot (hKside t ht (f, k) hf (hp (mem_image_of_mem _ ht)))
      · exact hdisj x hx (hp (mem_image_of_mem _ hx))
          ⟨qx, openSegment_subset_segment ℝ _ _ hqx, hex⟩
    obtain ⟨qy, hqy, hey⟩ := hall y hy
    simp only [← hex, ← hey, h.apply_eq f hf _ (stdTriangleSide_subset k hqx),
      h.apply_eq f hf _ (stdTriangleSide_subset k hqy)] at e
    have e' : Circle.exp x = Circle.exp y :=
      Subtype.ext (by rw [← hex, ← hey, (T.face_side f k).injOn hqx hqy e])
    exact eq_of_exp_eq_exp (abs_lt.2 ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩) e'
  other_side z hz hm' := by
    have hm : χ.toFun z ∉ S.marked := fun h' => hm' ((hφ _).2 h')
    obtain ⟨f, hf, k, hk, q, hq, rfl⟩ := h.exists_side_of_sphere hz hm
    have hqD := stdTriangleSide_subset k hq
    simp only [PolygonChart.map, comp_apply, PolygonChart.region, image_comp φ χ.toFun]
    rw [h.apply_eq f hf q hqD]
    have hx := (T.face_side f k).mapsTo hq
    rcases (T.edge (T.side f k)).isInterior_or_isBoundary with hi | hb
    swap
    · exact .inl ((hint _).2 (hb hx))
    obtain ⟨⟨g, l⟩, hgl, hne⟩ := exists_ne_of_one_lt_ncard
      (s := {p : Fin T.numFaces × Fin 3 | T.side p.1 p.2 = T.side f k})
      (by rw [T.ncard_interior _ hi]; norm_num) (f, k)
    have hgl' : T.side g l = T.side f k := hgl
    obtain ⟨q', hq', e'⟩ := (T.face_side g l).surjOn (hgl'.symm ▸ hx)
    have hq'D := stdTriangleSide_subset l hq'
    by_cases hg : g ∈ Fs
    · refine .inr (.inl ⟨emb g q', h.side_mem_sphere hg (hgl' ▸ hk) hq', fun e => hne ?_, ?_⟩)
      · obtain ⟨rfl, rfl⟩ := h.unique _ hz hm g hg f hf q' hq'D q hqD e rfl
        refine Prod.ext rfl ?_
        by_contra hlk
        exact (disjoint_stdTriangleSide hlk).notMem_of_mem_left hq' hq
      · rw [h.apply_eq g hg q' hq'D, e']
    · refine .inr (.inr ?_)
      rw [← e']
      have hmem : φ (T.face g q') ∈ closure (φ '' T.openFace g ∩ (U.skeleton)ᶜ) := by
        have hcl : φ '' T.openFace g ⊆ closure (φ '' T.openFace g ∩ (U.skeleton)ᶜ) := by
          intro y hy
          rcases U.cover y with hy' | ⟨i, hi⟩ | ⟨g', hg'⟩
          · exact absurd hy' (by
              obtain ⟨_, ⟨w, hw, rfl⟩, rfl⟩ := hy
              exact fun hy' => T.notMem_marked g w hw ((hφ _).1 hy'))
          · obtain ⟨p, hp⟩ := U.exists_side_eq i
            refine closure_mono (inter_subset_inter_right _ fun z hz hzs =>
              (U.disjoint_openFace_skeleton p.1).notMem_of_mem_left hz hzs)
              ((φ.isOpenMap _ (T.isOpen_openFace g)).inter_closure ⟨hy, ?_⟩)
            exact U.inner_subset_closure_openFace (n := p.2) (hp ▸ hi)
          · exact subset_closure
              ⟨hy, (U.disjoint_openFace_skeleton g').notMem_of_mem_left hg'⟩
        refine closure_minimal hcl isClosed_closure (mem_closure_image φ.continuous.continuousAt
          ((((T.face_continuousOn g) q' hq'D).mono
            stdTriangleInterior_subset).mem_closure_image ?_))
        rw [← interior_stdTriangle,
          convex_stdTriangle.closure_interior_eq_closure_of_nonempty_interior
            ⟨EuclideanSpace.single (0 : Fin 2) (1 / 4) + EuclideanSpace.single (1 : Fin 2) (1 / 4),
              by rw [interior_stdTriangle]; norm_num [stdTriangleInterior]⟩]
        exact subset_closure hq'D
      refine closure_mono ?_ hmem
      rintro _ ⟨⟨_, ⟨w, hw, rfl⟩, rfl⟩, hns⟩ (hr | hs)
      · rw [φ.injective.mem_set_image] at hr
        replace hr : T.face g w ∈ χ.region := hr
        rw [h.region_eq] at hr
        rcases hr with hr | hr
        · obtain ⟨f', hf', hr⟩ := mem_iUnion₂.1 hr
          exact (T.face_disjoint (ne_of_mem_of_not_mem hf' hg)).notMem_of_mem_left hr ⟨w, hw, rfl⟩
        · obtain ⟨j, -, hr⟩ := mem_iUnion₂.1 hr
          exact (T.edge_face_disjoint j g).notMem_of_mem_left hr ⟨w, hw, rfl⟩
      · exact hns hs

end IsFacePolygon

/-- A face is a polygon. -/
theorem exists_isFacePolygon_single (T : IdealTriangulation S) (f : Fin T.numFaces) :
    ∃ χ emb, IsFacePolygon T χ emb {f} ∅ ∧ χ.corners.ncard ≤ 3 := by
  obtain ⟨h, hint, hcl, hfr⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (s := stdTriangle) convex_stdTriangle
    ⟨EuclideanSpace.single (0 : Fin 2) (1 / 4) + EuclideanSpace.single (1 : Fin 2) (1 / 4),
      by rw [interior_stdTriangle]; norm_num [stdTriangleInterior]⟩ isCompact_stdTriangle.isBounded
  let L : EuclideanSpace ℝ (Fin 2) ≃ₜ ℂ :=
    h.trans Complex.orthonormalBasisOneI.repr.symm.toHomeomorph
  have hnorm : ∀ x, ‖L x‖ = ‖h x‖ := fun x =>
    Complex.orthonormalBasisOneI.repr.symm.norm_map (h x)
  rw [interior_stdTriangle] at hint
  rw [isCompact_stdTriangle.isClosed.closure_eq] at hcl
  have hT : ∀ x, x ∈ stdTriangle ↔ L x ∈ closedBall (0 : ℂ) 1 := fun x => by
    rw [mem_closedBall_zero_iff, hnorm, ← mem_closedBall_zero_iff, ← hcl,
      h.injective.mem_set_image]
  have hI : ∀ x, x ∈ stdTriangleInterior ↔ L x ∈ ball (0 : ℂ) 1 := fun x => by
    rw [mem_ball_zero_iff, hnorm, ← mem_ball_zero_iff, ← hint, h.injective.mem_set_image]
  have hTs : ∀ z ∈ closedBall (0 : ℂ) 1, L.symm z ∈ stdTriangle := fun z hz => by
    rwa [hT, L.apply_symm_apply]
  have hIs : ∀ z ∈ ball (0 : ℂ) 1, L.symm z ∈ stdTriangleInterior := fun z hz => by
    rwa [hI, L.apply_symm_apply]
  have himg : (T.face f ∘ L.symm) '' ball 0 1 = T.openFace f := by
    rw [image_comp]
    refine congrArg _ (subset_antisymm (by rintro _ ⟨z, hz, rfl⟩; exact hIs z hz) fun x hx => ?_)
    exact ⟨L x, (hI x).1 hx, L.symm_apply_apply x⟩
  let χ : PolygonChart S :=
    { toFun := T.face f ∘ L.symm
      continuousOn := (T.face_continuousOn f).comp L.symm.continuous.continuousOn hTs
      injOn := (T.face_injOn f).comp L.symm.injective.injOn hIs
      isOpen_image := himg ▸ T.isOpen_openFace f
      sphere_notMem := fun z hz hmem => by
        rw [himg] at hmem
        obtain ⟨w, hw, e⟩ := hmem
        have h1 := (T.eq_of_face_eq_interior (hTs z (sphere_subset_closedBall hz)) hw e.symm).2
        have h2 := (hI _).1 (h1 ▸ hw)
        rw [L.apply_symm_apply, mem_ball_zero_iff] at h2
        exact h2.ne (mem_sphere_zero_iff_norm.1 hz)
      marked_notMem := fun p hp hmem => by
        rw [himg] at hmem
        obtain ⟨w, hw, rfl⟩ := hmem
        exact T.notMem_marked f w hw hp
      finite_corners := ((finite_range stdTriangleVertex).image L).subset fun z hz =>
        ⟨L.symm z, (T.face_mem_marked_iff (hTs z (sphere_subset_closedBall hz.1))).1 hz.2,
          L.apply_symm_apply z⟩ }
  refine ⟨χ, fun _ => L, ?_, ?_⟩
  swap
  · refine (ncard_le_ncard (t := L '' range stdTriangleVertex) ?_).trans ?_
    · exact fun z hz => ⟨L.symm z,
        let ⟨n, hn⟩ := (T.face_mem_marked_iff (hTs z (sphere_subset_closedBall hz.1))).1 hz.2
        ⟨n, hn⟩, L.apply_symm_apply z⟩
    · refine (ncard_image_le (finite_range _)).trans ?_
      rw [← image_univ]
      exact (ncard_image_le finite_univ).trans (by simp)
  constructor
  · exact fun g _ x hx => (hT x).1 hx
  · exact fun g _ x hx => (hI x).1 hx
  · exact fun g _ => L.continuous.continuousOn
  · exact fun g _ => L.injective.injOn
  · intro g hg q _
    obtain rfl := Finset.mem_singleton.1 hg
    simp [χ]
  · exact himg.trans (by simp)
  · exact fun z hz => ⟨f, Finset.mem_singleton_self f, L.symm z, hTs z hz, L.apply_symm_apply z⟩
  · intro z _ _ g hg g' hg' q _ q' _ e e'
    exact ⟨(Finset.mem_singleton.1 hg).trans (Finset.mem_singleton.1 hg').symm,
      L.injective (e.trans e'.symm)⟩
  · simp

/-- An injective path on the circle is the first half of a reparametrisation of the circle. -/
theorem exists_based {w : ℝ → ℂ} (hc : ContinuousOn w (Icc 0 1)) (hi : InjOn w (Icc 0 1))
    (hn : ∀ s ∈ Icc (0 : ℝ) 1, ‖w s‖ = 1) :
    ∃ R : ℂ ≃ₜ ℂ, (∀ x, ‖R x‖ = ‖x‖) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, R (Circle.exp (π * s)) = w s := by
  classical
  have hc' : Continuous fun s : Icc (0 : ℝ) 1 =>
      (⟨w s, mem_sphere_zero_iff_norm.2 (hn s s.2)⟩ : Circle) :=
    (hc.comp_continuous continuous_subtype_val fun s => s.2).subtype_mk _
  have : ContractibleSpace (Icc (0 : ℝ) 1) :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, left_mem_Icc.2 zero_le_one⟩
  have : LocallyPathConnectedSpace (Icc (0 : ℝ) 1) :=
    (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  obtain ⟨θ, ⟨-, hθ⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨_, hc'⟩ ⟨0, left_mem_Icc.2 zero_le_one⟩ (Complex.arg (w 0))
    (Circle.exp_arg ⟨w 0, mem_sphere_zero_iff_norm.2 (hn 0 (left_mem_Icc.2 zero_le_one))⟩)
  let Θ : ℝ → ℝ := IccExtend (zero_le_one' ℝ) θ
  have hΘc : Continuous Θ := θ.continuous.Icc_extend'
  have hΘ : ∀ s ∈ Icc (0 : ℝ) 1, (Circle.exp (Θ s) : ℂ) = w s := fun s hs => by
    simp only [Θ, IccExtend_of_mem _ _ hs]
    exact congrArg Subtype.val (congrFun hθ ⟨s, hs⟩)
  have hΘi : InjOn Θ (Icc 0 1) := fun s hs t ht e => hi hs ht (by rw [← hΘ s hs, ← hΘ t ht, e])
  have hlt : |Θ 1 - Θ 0| < 2 * π := by
    by_contra! hge
    have h2 := Real.two_pi_pos
    have key : ∀ d : ℝ, Θ 0 + d ∈ uIcc (Θ 0) (Θ 1) → Circle.exp d = 1 → d ≠ 0 → False := by
      intro d hd hd1 hd0
      obtain ⟨s, hs, e⟩ := intermediate_value_uIcc hΘc.continuousOn hd
      rw [uIcc_of_le zero_le_one] at hs
      have := hi hs (left_mem_Icc.2 zero_le_one) (by
        rw [← hΘ s hs, ← hΘ 0 (left_mem_Icc.2 zero_le_one), e, Circle.exp_add, hd1, mul_one])
      subst this
      exact hd0 (by linarith)
    rcases le_abs.1 hge with h | h
    · exact key (2 * π) (mem_uIcc.2 (.inl ⟨by linarith, by linarith⟩)) Circle.exp_two_pi h2.ne'
    · exact key (-(2 * π)) (mem_uIcc.2 (.inr ⟨by linarith, by linarith⟩))
        (by rw [Circle.exp_neg, Circle.exp_two_pi, inv_one]) (by linarith)
  -- close the lifted path up by the rest of one turn
  let ε : ℝ := if Θ 0 ≤ Θ 1 then 1 else -1
  let G : ℝ → ℝ := fun t => if t ≤ 1 / 2 then Θ (2 * t)
    else Θ 1 + (2 * t - 1) * (Θ 0 + ε * (2 * π) - Θ 1)
  have hGc : ContinuousOn G (Icc 0 1) := by
    refine ((continuous_if_le continuous_id continuous_const (hΘc.comp (by fun_prop)).continuousOn
      (Continuous.continuousOn (by fun_prop)) fun t ht => ?_).continuousOn)
    simp only [id] at ht
    rw [ht]
    norm_num
  have hG0 : G 0 = Θ 0 := by simp [G]
  have hG1 : G 1 = Θ 0 + ε * (2 * π) := by norm_num [G]
  have hGi : InjOn G (Icc 0 1) := by
    intro s hs t ht e
    have hmono := hΘc.continuousOn.strictMonoOn_of_injOn_Icc' (zero_le_one' ℝ) hΘi
    rcases le_total (Θ 0) (Θ 1) with hle | hle
    · have hm : StrictMonoOn Θ (Icc 0 1) := hmono.resolve_right fun ha => by
        linarith [ha (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) one_pos]
      have hε : ε = 1 := if_pos hle
      have hGm : StrictMonoOn G (Icc 0 1) := by
        intro s hs t ht hst
        simp only [G, hε]
        split_ifs with h1 h2 h3
        · exact hm ⟨by linarith [hs.1], by linarith⟩ ⟨by linarith [ht.1], by linarith⟩ (by linarith)
        · have a1 := hm.monotoneOn (⟨by linarith [hs.1], by linarith⟩ : 2 * s ∈ Icc (0 : ℝ) 1)
            (right_mem_Icc.2 zero_le_one) (by linarith)
          nlinarith [(abs_lt.1 hlt).2, ht.2]
        · linarith
        · nlinarith [(abs_lt.1 hlt).2]
      exact hGm.injOn hs ht e
    · have ha : StrictAntiOn Θ (Icc 0 1) := hmono.resolve_left fun hm => by
        linarith [hm (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) one_pos]
      have hne : ¬Θ 0 ≤ Θ 1 := fun h => by
        linarith [ha (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) one_pos]
      have hε : ε = -1 := if_neg hne
      have hGm : StrictAntiOn G (Icc 0 1) := by
        intro s hs t ht hst
        simp only [G, hε]
        split_ifs with h1 h2 h3
        · exact ha ⟨by linarith [hs.1], by linarith⟩ ⟨by linarith [ht.1], by linarith⟩ (by linarith)
        · linarith
        · have a1 := ha.antitoneOn (⟨by linarith [hs.1], by linarith⟩ : 2 * s ∈ Icc (0 : ℝ) 1)
            (right_mem_Icc.2 zero_le_one) (by linarith)
          nlinarith [(abs_lt.1 hlt).1, ht.2]
        · nlinarith [(abs_lt.1 hlt).1]
      exact hGm.injOn hs ht e
  obtain ⟨R, hR, hRe⟩ := exists_radial_extension (γ := fun t => (Circle.exp (G t) : ℂ))
    ((by fun_prop : Continuous fun a : ℝ => (Circle.exp a : ℂ)).comp_continuousOn hGc)
    (fun t _ => Circle.norm_coe _) (by
      intro s hs t ht e
      have hb : ∀ u ∈ Icc (0 : ℝ) 1, u ≠ 1 → ε * (G u - G 0) ∈ Ico 0 (2 * π) := by
        intro u hu hu1
        have hε2 : ε * ε = 1 := by simp only [ε]; split_ifs <;> norm_num
        have hmon := hGc.strictMonoOn_of_injOn_Icc' (zero_le_one' ℝ) hGi
        rcases hmon with hm | hm
        · have h1 := hm.monotoneOn (left_mem_Icc.2 zero_le_one) hu hu.1
          have h2 := hm hu (right_mem_Icc.2 zero_le_one) (hu.2.lt_of_ne hu1)
          have h3 := hm (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) one_pos
          rw [hG1] at h2 h3
          rw [hG0] at h1 h3 ⊢
          have hε : ε = 1 := by
            simp only [ε] at h3 ⊢
            split_ifs at h3 ⊢ with hc
            · rfl
            · nlinarith [Real.pi_pos]
          rw [hε] at h2 ⊢
          exact ⟨by linarith, by linarith⟩
        · have h1 := hm.antitoneOn (left_mem_Icc.2 zero_le_one) hu hu.1
          have h2 := hm hu (right_mem_Icc.2 zero_le_one) (hu.2.lt_of_ne hu1)
          have h3 := hm (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) one_pos
          rw [hG1] at h2 h3
          rw [hG0] at h1 h3 ⊢
          have hε : ε = -1 := by
            simp only [ε] at h3 ⊢
            split_ifs at h3 ⊢ with hc
            · nlinarith [Real.pi_pos]
            · rfl
          rw [hε] at h2 ⊢
          exact ⟨by linarith, by linarith⟩
      have hs' := hb s (Ico_subset_Icc_self hs) hs.2.ne
      have ht' := hb t (Ico_subset_Icc_self ht) ht.2.ne
      have hε : |ε| = 1 := by simp only [ε]; split_ifs <;> norm_num
      have habs : |G s - G t| < 2 * π := by
        rw [← one_mul |G s - G t|, ← hε, ← abs_mul,
          show ε * (G s - G t) = ε * (G s - G 0) - ε * (G t - G 0) by ring]
        exact abs_lt.2 ⟨by linarith [hs'.1, ht'.2], by linarith [hs'.2, ht'.1]⟩
      exact hGi (Ico_subset_Icc_self hs) (Ico_subset_Icc_self ht)
        (eq_of_exp_eq_exp habs (Subtype.ext e)))
    (by
      rw [hG1, hG0, Circle.exp_add]
      simp only [ε]
      split_ifs <;> simp)
  refine ⟨R, hR, fun s hs => ?_⟩
  have := hRe (s / 2) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  rw [show 2 * π * (s / 2) = π * s by ring] at this
  rw [this, show G (s / 2) = Θ s by simp only [G]; rw [if_pos (by linarith [hs.2])]; ring_nf]
  exact hΘ s hs

namespace IsFacePolygon

variable {T : IdealTriangulation S} {χ : PolygonChart S}
  {emb : Fin T.numFaces → EuclideanSpace ℝ (Fin 2) → ℂ} {Fs : Finset (Fin T.numFaces)}
  {Es : Finset (Fin T.numEdges)}

/-- A face outside a polygon is glued to it along an edge shared with the boundary: the new
polygon contains the old one by an embedding. -/
theorem exists_insert (h : IsFacePolygon T χ emb Fs Es) {f g : Fin T.numFaces} {k l : Fin 3}
    (hf : f ∈ Fs) (hg : g ∉ Fs) (hk : T.side f k ∉ Es) (hgl : T.side g l = T.side f k) :
    ∃ χ' emb' e, IsFacePolygon T χ' emb' (insert g Fs) (insert (T.side f k) Es) ∧
      ContinuousOn e (closedBall (0 : ℂ) 1) ∧ InjOn e (closedBall (0 : ℂ) 1) ∧
      MapsTo e (closedBall (0 : ℂ) 1) (closedBall (0 : ℂ) 1) ∧
      MapsTo e (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, χ'.toFun (e z) = χ.toFun z) ∧
      χ'.corners.ncard ≤ χ.corners.ncard + 1 := by
  classical
  set j := T.side f k with hj
  have hfg : f ≠ g := ne_of_mem_of_not_mem hf hg
  have hinc : ∀ p : Fin T.numFaces × Fin 3, T.side p.1 p.2 = j → p = (f, k) ∨ p = (g, l) := by
    intro p hp
    rcases TriangleGluing.incidences_eq_or_eq_or_eq (G := T.gluing) (a := (f, k)) (b := (g, l))
      (c := p) (e := j) rfl hgl hp with e | e | e
    · exact absurd (Prod.mk.inj e).1 hfg
    · exact .inl e.symm
    · exact .inr e.symm
  obtain ⟨χ₂, emb₂, h₂, -⟩ := exists_isFacePolygon_single T g
  set a := T.edge j
  have key : ∀ (χ : PolygonChart S) (emb : Fin T.numFaces → EuclideanSpace ℝ (Fin 2) → ℂ)
      (Fs : Finset (Fin T.numFaces)) (Es : Finset (Fin T.numEdges)),
      IsFacePolygon T χ emb Fs Es → ∀ f ∈ Fs, ∀ k, T.side f k = j → j ∉ Es →
      ∃ R : ℂ ≃ₜ ℂ, ∃ hR : ∀ x, ‖R x‖ = ‖x‖,
        IsFacePolygon T (χ.reparam R hR) (fun f' => R.symm ∘ emb f') Fs Es ∧
        (∀ s ∈ Icc (0 : ℝ) 1, χ.toFun (R (Circle.exp (π * s))) = a s) ∧
        (∀ s ∈ Ioo (0 : ℝ) 1, ∃ q ∈ stdTriangleSide k,
          R.symm (emb f q) = Circle.exp (π * s) ∧ T.face f q = a s) ∧
        ∀ n, n = k ∨ n = k + 1 → ∃ s ∈ Icc (0 : ℝ) 1,
          R.symm (emb f (stdTriangleVertex n)) = Circle.exp (π * s) := by
    intro χ emb Fs Es h f hf k hfk hjE
    let p : ℝ → S.carrier := fun s => T.face f (sidePath k s)
    have hp : ContinuousOn p (Icc 0 1) := (T.face_continuousOn f).comp
      (continuous_sidePath k).continuousOn fun s hs => sidePath_mem_stdTriangle k hs
    have hpi : InjOn p (Ioo 0 1) := (T.face_side f k).injOn.comp (sidePath_injective k).injOn
      fun s hs => sidePath_image k ▸ mem_image_of_mem _ hs
    have himg : p '' Ioo 0 1 = a.inner := by
      rw [← image_image, sidePath_image, (T.face_side f k).image_eq, hfk]
    obtain ⟨g₁, hg₁, hg₁m, hg₁I, hg₁i, hend, hpq⟩ :=
      IdealArc.exists_reparam (M := (S.marked : Set S.carrier)) hp hpi
        (by simpa [p, sidePath] using T.face_vertex_mem_marked f k)
        (by simpa [p, sidePath] using T.face_vertex_mem_marked f (k + 1))
        a.continuousOn a.injOn (fun s hs hm => by
          obtain ⟨t, ht, e⟩ := himg.subset (mem_image_of_mem p hs)
          exact a.notMem_marked t ht (e ▸ hm))
        himg
    let w : ℝ → ℂ := fun s => emb f (sidePath k (g₁ s))
    have hw : ∀ s ∈ Icc (0 : ℝ) 1, sidePath k (g₁ s) ∈ stdTriangle := fun s hs =>
      sidePath_mem_stdTriangle k (hg₁m hs)
    have hg₁inj : InjOn g₁ (Icc 0 1) := by
      intro s hs t ht e
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | hs' <;>
        rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht'
      all_goals first | rfl | exact hg₁i hs' ht' e | skip
      all_goals
        rcases hend with ⟨e₀, e₁⟩ | ⟨e₀, e₁⟩ <;>
          first
            | (rw [e₀, e₁] at e; norm_num at e)
            | (exfalso
               have hmem := hg₁I.subset (mem_image_of_mem g₁ ht')
               simp only [← e, e₀, e₁, mem_Ioo, lt_self_iff_false, false_and, and_false] at hmem)
            | (exfalso
               have hmem := hg₁I.subset (mem_image_of_mem g₁ hs')
               simp only [e, e₀, e₁, mem_Ioo, lt_self_iff_false, false_and, and_false] at hmem)
    have hwc : ContinuousOn w (Icc 0 1) := (h.continuousOn f hf).comp
      ((continuous_sidePath k).comp_continuousOn hg₁) hw
    have hwi : InjOn w (Icc 0 1) := fun s hs t ht e => hg₁inj hs ht
      (sidePath_injective k (h.injOn f hf (hw s hs) (hw t ht) e))
    have hwn : ∀ s ∈ Icc (0 : ℝ) 1, ‖w s‖ = 1 := by
      intro s hs
      refine mem_sphere_zero_iff_norm.1 ?_
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (hg₁m hs) with e | e | e
      · simpa [w, e, sidePath] using (h.vertex_mem_corners hf k).1
      · simpa [w, e, sidePath] using (h.vertex_mem_corners hf (k + 1)).1
      · exact h.side_mem_sphere hf (hfk ▸ hjE) (sidePath_image k ▸ mem_image_of_mem _ e)
    obtain ⟨R, hR, hRw⟩ := exists_based hwc hwi hwn
    have hR' : ∀ x, ‖R.symm x‖ = ‖x‖ := fun x => by
      conv_rhs => rw [← R.apply_symm_apply x]
      exact (hR _).symm
    refine ⟨R, hR, ?_, fun s hs => ?_, fun s hs => ⟨_,
      sidePath_image k ▸ mem_image_of_mem _ (hg₁I.subset (mem_image_of_mem g₁ hs)),
      R.injective (by rw [R.apply_symm_apply, hRw s (Ioo_subset_Icc_self hs)]),
      hpq s (Ioo_subset_Icc_self hs)⟩, fun n hn => ?_⟩
    rotate_left 2
    · obtain ⟨s, hs, e⟩ : ∃ s ∈ Icc (0 : ℝ) 1, sidePath k (g₁ s) = stdTriangleVertex n := by
        have h₀ := left_mem_Icc.2 (zero_le_one' ℝ)
        have h₁ := right_mem_Icc.2 (zero_le_one' ℝ)
        rcases hend with ⟨e₀, e₁⟩ | ⟨e₀, e₁⟩ <;> rcases hn with rfl | rfl <;>
          first
            | (refine ⟨0, h₀, ?_⟩; simp [e₀, sidePath]; done)
            | (refine ⟨1, h₁, ?_⟩; simp [e₁, sidePath])
      exact ⟨s, hs, R.injective (by rw [R.apply_symm_apply, hRw s hs, ← e])⟩
    · constructor
      · exact fun g hg x hx => by simpa [hR'] using h.mapsTo g hg hx
      · exact fun g hg x hx => by simpa [hR'] using h.mapsTo_interior g hg hx
      · exact fun g hg => R.symm.continuous.comp_continuousOn (h.continuousOn g hg)
      · exact fun g hg => R.symm.injective.comp_injOn (h.injOn g hg)
      · intro g hg q hq
        simpa [PolygonChart.reparam] using h.apply_eq g hg q hq
      · rw [PolygonChart.region_reparam, h.region_eq]
      · intro z hz
        obtain ⟨g, hg, q, hq, e⟩ := h.cover (R z) (by simpa [hR] using hz)
        exact ⟨g, hg, q, hq, by simp [e]⟩
      · intro z hz hm g hg g' hg' q hq q' hq' e e'
        exact h.unique (R z) (by simpa [hR] using hz) hm g hg g' hg' q hq q' hq'
          (by simp [← e]) (by simp [← e'])
      · exact h.mem_of_side
    · rw [hRw s hs, h.apply_eq f hf _ (hw s hs)]
      exact hpq s hs
  obtain ⟨R₁, hR₁, h₁, ha₁, hs₁, -⟩ := key χ emb Fs Es h f hf k rfl hk
  obtain ⟨R₂, hR₂, h₂', ha₂, hs₂, hv₂⟩ := key χ₂ emb₂ {g} ∅ h₂ g (Finset.mem_singleton_self g) l hgl
    (Finset.notMem_empty _)
  set X₁ := χ.reparam R₁ hR₁ with hX₁
  set X₂ := χ₂.reparam R₂ hR₂ with hX₂
  have hreg₂ : X₂.region = T.openFace g := by simpa using h₂'.region_eq
  have hd : Disjoint X₁.region X₂.region := by
    rw [hreg₂, h₁.region_eq, disjoint_union_left]
    exact ⟨disjoint_iUnion₂_left.2 fun i hi => T.face_disjoint (ne_of_mem_of_not_mem hi hg),
      disjoint_iUnion₂_left.2 fun i _ => T.edge_face_disjoint i g⟩
  have hexp : ∀ t : ℝ, (Circle.exp t : ℂ) ∈ sphere (0 : ℂ) 1 := fun t =>
    mem_sphere_zero_iff_norm.2 (Circle.norm_coe _)
  -- the rest of each circle misses the new polygon
  have hout : ∀ (X : PolygonChart S) (em : Fin T.numFaces → EuclideanSpace ℝ (Fin 2) → ℂ)
      (F : Finset (Fin T.numFaces)) (E : Finset (Fin T.numEdges)) (i : Fin T.numFaces) (m : Fin 3),
      IsFacePolygon T X em F E → i ∈ F →
      (∀ p : Fin T.numFaces × Fin 3, p.1 ∈ F → T.side p.1 p.2 = j → p = (i, m)) →
      (∀ s ∈ Ioo (0 : ℝ) 1, ∃ q ∈ stdTriangleSide m,
        em i q = Circle.exp (π * s) ∧ T.face i q = a s) →
      j ∉ E → (∀ i' ∈ Es, i' ∉ E → ∀ p : Fin T.numFaces × Fin 3, p.1 ∈ F → T.side p.1 p.2 ≠ i') →
      ∀ s ∈ Icc (0 : ℝ) 1,
        X.toFun (Circle.exp (π * (1 + s))) ∉ X₁.region ∪ X₂.region ∪ a.toFun '' Ioo 0 1 := by
    intro X em F E i m hX hi honly hseg hjE hold s hs hmem
    have hA := hexp (π * (1 + s))
    by_cases hm : X.toFun (Circle.exp (π * (1 + s))) ∈ S.marked
    · rcases hmem with (h' | h') | ⟨t, ht, e⟩
      exacts [X₁.marked_notMem _ hm h', X₂.marked_notMem _ hm h', a.notMem_marked t ht (e ▸ hm)]
    obtain ⟨i', hi', m', hm', q, hq, e⟩ := hX.exists_side_of_sphere hA hm
    rw [← e, hX.apply_eq i' hi' q (stdTriangleSide_subset m' hq)] at hmem
    have hx := (T.face_side i' m').mapsTo hq
    rcases hmem with (h' | h') | h'
    · rw [h₁.region_eq] at h'
      rcases h' with h' | h'
      · obtain ⟨i'', -, h''⟩ := mem_iUnion₂.1 h'
        exact (T.edge_face_disjoint _ i'').notMem_of_mem_left hx h''
      · obtain ⟨j', hj', h''⟩ := mem_iUnion₂.1 h'
        have hj'' : T.side i' m' = j' := by_contra fun hne =>
          (T.edge_disjoint hne).notMem_of_mem_left hx h''
        exact hold j' hj' (hj'' ▸ hm') (i', m') hi' hj''
    · rw [hreg₂] at h'
      exact (T.edge_face_disjoint _ g).notMem_of_mem_left hx h'
    · obtain ⟨t, ht, e'⟩ := h'
      have hj' : T.side i' m' = j := by_contra fun hne =>
        (T.edge_disjoint hne).notMem_of_mem_left hx ⟨t, ht, e'⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (honly (i', m') hi' hj')
      obtain ⟨q', hq', eq', e''⟩ := hseg t ht
      have := (T.face_side i' m').injOn hq hq' (e'.symm.trans e''.symm)
      subst this
      rw [eq'] at e
      have := eq_of_exp_eq_exp
        (abs_lt.2 ⟨by nlinarith [ht.1, hs.2, Real.pi_pos], by nlinarith [ht.2, hs.1, Real.pi_pos]⟩)
        (Subtype.ext e)
      nlinarith [Real.pi_pos, ht.2, hs.1]
  have hold₂ : ∀ i' ∈ Es, i' ∉ (∅ : Finset (Fin T.numEdges)) →
      ∀ p : Fin T.numFaces × Fin 3, p.1 ∈ ({g} : Finset (Fin T.numFaces)) →
        T.side p.1 p.2 ≠ i' := fun i' hi' _ p hp e =>
    hg (Finset.mem_singleton.1 hp ▸ h.mem_of_side p.1 p.2 (e ▸ hi'))
  have honly₁ : ∀ p : Fin T.numFaces × Fin 3, p.1 ∈ Fs → T.side p.1 p.2 = j → p = (f, k) :=
    fun p hp e => (hinc p e).resolve_right fun e' => hg (by rw [e'] at hp; exact hp)
  have honly₂ : ∀ p : Fin T.numFaces × Fin 3, p.1 ∈ ({g} : Finset (Fin T.numFaces)) →
      T.side p.1 p.2 = j → p = (g, l) := fun p hp e => (hinc p e).resolve_left fun e' =>
    hfg (by rw [e'] at hp; exact Finset.mem_singleton.1 hp)
  have hopen : IsOpen (X₁.region ∪ X₂.region ∪ a.toFun '' Ioo 0 1) := by
    have hstar : T.edgeStar j ⊆ X₁.region ∪ X₂.region ∪ a.toFun '' Ioo 0 1 := by
      rintro x (hx | hx)
      · exact .inr hx
      · obtain ⟨p, hp, q, hq, rfl⟩ := mem_iUnion₂.1 hx
        rcases hinc p hp with e | e <;> subst e
        · exact .inl (.inl (h₁.region_eq.symm ▸ .inl (mem_biUnion hf ⟨q, hq.1, rfl⟩)))
        · exact .inl (.inr (hreg₂ ▸ ⟨q, hq.1, rfl⟩))
    have heq : X₁.region ∪ X₂.region ∪ a.toFun '' Ioo 0 1 =
        X₁.region ∪ X₂.region ∪ T.edgeStar j :=
      subset_antisymm (union_subset_union_right _ fun x hx => Or.inl hx)
        (union_subset subset_union_left hstar)
    rw [heq]
    exact (X₁.isOpen_image.union X₂.isOpen_image).union (T.isOpen_edgeStar j)
  obtain ⟨χ', hreg, -, e₁, e₂, ⟨he₁c, he₁i, he₁b, he₁⟩, ⟨he₂c, he₂i, he₂b, he₂⟩, hK, hP⟩ :=
    PolygonChart.exists_glue X₁ X₂ a a.injOn a.notMem_marked ha₁ ha₂ hd
      (hout X₁ _ Fs Es f k h₁ hf honly₁ hs₁ hk fun _ hi hn => absurd hi hn)
      (hout X₂ _ {g} ∅ g l h₂' (Finset.mem_singleton_self g) honly₂ hs₂ (Finset.notMem_empty _)
        hold₂)
      hopen
  set D := closedBall (0 : ℂ) 1 with hD
  have he₁D : MapsTo e₁ D D := fun z hz => hK.subset (.inl (mem_image_of_mem e₁ hz))
  have he₂D : MapsTo e₂ D D := fun z hz => hK.subset (.inr (mem_image_of_mem e₂ hz))
  -- a point on the circle covered from both halves is a corner
  have hboth : ∀ z₁ ∈ D, ∀ z₂ ∈ D, e₁ z₁ = e₂ z₂ → e₁ z₁ ∈ sphere (0 : ℂ) 1 →
      χ'.toFun (e₁ z₁) ∈ S.marked := by
    intro z₁ hz₁ z₂ hz₂ e hsph
    have hn : ∀ z ∈ D, ∀ (ei : ℂ → ℂ), MapsTo ei (ball 0 1) (ball 0 1) →
        ‖ei z‖ = 1 → ‖z‖ = 1 := fun z hz ei hb hne =>
      (mem_closedBall_zero_iff.1 hz).eq_of_not_lt fun hlt =>
        (mem_ball_zero_iff.1 (hb (mem_ball_zero_iff.2 hlt))).ne hne
    have hn₁ := hn z₁ hz₁ e₁ he₁b (mem_sphere_zero_iff_norm.1 hsph)
    have hn₂ := hn z₂ hz₂ e₂ he₂b (by rw [← e]; exact mem_sphere_zero_iff_norm.1 hsph)
    obtain ⟨r, hr, hr'⟩ := exists_exp_pi_mul_eq ⟨z₁, mem_sphere_zero_iff_norm.2 hn₁⟩
    obtain ⟨r', hr'', hr'''⟩ := exists_exp_pi_mul_eq ⟨z₂, mem_sphere_zero_iff_norm.2 hn₂⟩
    have hz₁' : z₁ = Circle.exp (π * r) := (congrArg Subtype.val hr').symm
    have hz₂' : z₂ = Circle.exp (π * r') := (congrArg Subtype.val hr''').symm
    have hend : ∀ s ∈ Icc (0 : ℝ) 1, ‖(1 : ℂ) - 2 * s‖ = 1 → s = 0 ∨ s = 1 := fun s hs hns => by
      rw [show (1 : ℂ) - 2 * s = ((1 - 2 * s : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_eq_abs] at hns
      rcases le_total 0 (1 - 2 * s) with h' | h'
      · rw [abs_of_nonneg h'] at hns; left; linarith
      · rw [abs_of_nonpos h'] at hns; right; linarith
    have hamk : ∀ s : ℝ, s = 0 ∨ s = 1 → a s ∈ S.marked := by
      rintro s (rfl | rfl)
      exacts [a.zero_mem, a.one_mem]
    have hmem : χ'.toFun (e₁ z₁) = X₁.toFun z₁ := he₁ z₁ hz₁
    rcases le_or_gt r 1 with h₁r | h₁r
    · rw [hmem, hz₁', show X₁.toFun _ = a r from ha₁ r ⟨hr.1, h₁r⟩]
      refine hamk r (hend r ⟨hr.1, h₁r⟩ ?_)
      rw [← (hP r ⟨hr.1, h₁r⟩).1.1, ← hz₁']
      exact mem_sphere_zero_iff_norm.1 hsph
    rcases le_or_gt r' 1 with h₂r | h₂r
    · rw [e, he₂ z₂ hz₂, hz₂', show X₂.toFun _ = a r' from ha₂ r' ⟨hr''.1, h₂r⟩]
      refine hamk r' (hend r' ⟨hr''.1, h₂r⟩ ?_)
      rw [← (hP r' ⟨hr''.1, h₂r⟩).1.2, ← hz₂', ← e]
      exact mem_sphere_zero_iff_norm.1 hsph
    exfalso
    have hc₁ := (hP (r - 1) ⟨by linarith, by linarith [hr.2]⟩).2.1
    have hc₂ := (hP (r' - 1) ⟨by linarith, by linarith [hr''.2]⟩).2.2
    rw [show π * (1 + (r - 1)) = π * r by ring, ← hz₁', e] at hc₁
    rw [show π * (1 + (r' - 1)) = π * r' by ring, ← hz₂', hc₁] at hc₂
    rw [hz₂'] at hc₂
    have := eq_of_exp_eq_exp
      (abs_lt.2 ⟨by nlinarith [hr.2, hr''.2, Real.pi_pos], by nlinarith [Real.pi_pos]⟩)
      (Subtype.ext hc₂)
    nlinarith [Real.pi_pos]
  have hR₁s : ∀ x, ‖R₁.symm x‖ = ‖x‖ := fun x => by
    conv_rhs => rw [← R₁.apply_symm_apply x]
    exact (hR₁ _).symm
  let E : Fin T.numFaces → EuclideanSpace ℝ (Fin 2) → ℂ := fun i q =>
    if i = g then e₂ (R₂.symm (emb₂ g q)) else e₁ (R₁.symm (emb i q))
  have hEg : E g = e₂ ∘ (R₂.symm ∘ emb₂ g) := funext fun q => if_pos rfl
  have hEi : ∀ i ∈ Fs, E i = e₁ ∘ (R₁.symm ∘ emb i) := fun i hi =>
    funext fun q => if_neg (ne_of_mem_of_not_mem hi hg)
  refine ⟨χ', E, e₁ ∘ R₁.symm, ?_, he₁c.comp R₁.symm.continuous.continuousOn
    (fun z hz => by simpa [hR₁s, hD] using hz), he₁i.comp R₁.symm.injective.injOn
      (fun z hz => by simpa [hR₁s, hD] using hz),
    fun z hz => he₁D (by simpa [hR₁s, hD] using hz),
    fun z hz => he₁b (by simpa [hR₁s] using hz), fun z hz => ?_, ?_⟩
  · have hg1 := Finset.mem_singleton_self g
    constructor
    · intro i hi
      rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [hEg]; exact he₂D.comp (h₂'.mapsTo i hg1)
      · rw [hEi i hi]; exact he₁D.comp (h₁.mapsTo i hi)
    · intro i hi
      rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [hEg]; exact he₂b.comp (h₂'.mapsTo_interior i hg1)
      · rw [hEi i hi]; exact he₁b.comp (h₁.mapsTo_interior i hi)
    · intro i hi
      rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [hEg]; exact he₂c.comp (h₂'.continuousOn i hg1) (h₂'.mapsTo i hg1)
      · rw [hEi i hi]; exact he₁c.comp (h₁.continuousOn i hi) (h₁.mapsTo i hi)
    · intro i hi
      rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [hEg]; exact he₂i.comp (h₂'.injOn i hg1) (h₂'.mapsTo i hg1)
      · rw [hEi i hi]; exact he₁i.comp (h₁.injOn i hi) (h₁.mapsTo i hi)
    · intro i hi q hq
      rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [hEg, comp_apply, he₂ _ (h₂'.mapsTo i hg1 hq)]; exact h₂'.apply_eq i hg1 q hq
      · rw [hEi i hi, comp_apply, he₁ _ (h₁.mapsTo i hi hq)]; exact h₁.apply_eq i hi q hq
    · rw [hreg, h₁.region_eq, hreg₂, Finset.set_biUnion_insert, Finset.set_biUnion_insert]
      ext x
      simp only [mem_union, IdealArc.inner]
      tauto
    · intro z hz
      rcases hK.symm.subset hz with ⟨z', hz', rfl⟩ | ⟨z', hz', rfl⟩
      · obtain ⟨i, hi, q, hq, e⟩ := h₁.cover z' hz'
        refine ⟨i, Finset.mem_insert_of_mem hi, q, hq, ?_⟩
        rw [hEi i hi]; exact congrArg e₁ e
      · obtain ⟨i, hi, q, hq, e⟩ := h₂'.cover z' hz'
        obtain rfl := Finset.mem_singleton.1 hi
        refine ⟨i, Finset.mem_insert_self _ _, q, hq, ?_⟩
        rw [hEg]; exact congrArg e₂ e
    · intro z hz hm i hi i' hi' q hq q' hq' e e'
      have hpre : ∀ (X : PolygonChart S) (ei : ℂ → ℂ), MapsTo ei (ball 0 1) (ball 0 1) →
          (∀ w ∈ D, χ'.toFun (ei w) = X.toFun w) → ∀ w ∈ D, ei w = z →
          w ∈ sphere (0 : ℂ) 1 ∧ X.toFun w ∉ S.marked := by
        intro X ei hb hX w hw hwz
        refine ⟨mem_sphere_zero_iff_norm.2
          ((mem_closedBall_zero_iff.1 hw).eq_of_not_lt fun hlt => ?_),
          fun h' => hm ?_⟩
        · have := hb (mem_ball_zero_iff.2 hlt)
          rw [hwz, mem_ball_zero_iff] at this
          exact this.ne (mem_sphere_zero_iff_norm.1 hz)
        · rw [← hwz, hX w hw]; exact h'
      rcases Finset.mem_insert.1 hi with rfl | hiF <;>
        rcases Finset.mem_insert.1 hi' with rfl | hi'F
      · rw [hEg] at e e'
        obtain ⟨h', hm'⟩ := hpre X₂ e₂ he₂b he₂ _ (h₂'.mapsTo _ hg1 hq) e
        exact h₂'.unique _ h' hm' _ hg1 _ hg1 q hq q' hq' rfl
          (he₂i (h₂'.mapsTo _ hg1 hq') (h₂'.mapsTo _ hg1 hq) (e'.trans e.symm))
      · rw [hEg] at e
        rw [hEi i' hi'F] at e'
        simp only [comp_apply] at e e'
        have := hboth _ (h₁.mapsTo i' hi'F hq') _ (h₂'.mapsTo _ hg1 hq) (e'.trans e.symm)
          (by simp only [comp_apply]; rw [e']; exact hz)
        simp only [comp_apply] at this
        exact absurd (e' ▸ this) hm
      · rw [hEi i hiF] at e
        rw [hEg] at e'
        simp only [comp_apply] at e e'
        have := hboth _ (h₁.mapsTo i hiF hq) _ (h₂'.mapsTo _ hg1 hq') (e.trans e'.symm)
          (by simp only [comp_apply]; rw [e]; exact hz)
        simp only [comp_apply] at this
        exact absurd (e ▸ this) hm
      · rw [hEi i hiF] at e
        rw [hEi i' hi'F] at e'
        obtain ⟨h', hm'⟩ := hpre X₁ e₁ he₁b he₁ _ (h₁.mapsTo i hiF hq) e
        exact h₁.unique _ h' hm' i hiF i' hi'F q hq q' hq' rfl
          (he₁i (h₁.mapsTo i' hi'F hq') (h₁.mapsTo i hiF hq) (e'.trans e.symm))
    · intro i m hi
      rcases Finset.mem_insert.1 hi with e | e
      · rcases hinc (i, m) e with e' | e'
        · exact Finset.mem_insert_of_mem ((Prod.mk.inj e').1 ▸ hf)
        · exact Finset.mem_insert.2 (.inl (Prod.mk.inj e').1)
      · exact Finset.mem_insert_of_mem (h.mem_of_side i m e)
  · rw [comp_apply, he₁ _ (by simpa [hR₁s, hD] using hz)]
    simp [hX₁, PolygonChart.reparam]
  · refine (ncard_le_ncard (t := insert (e₂ (R₂.symm (emb₂ g (stdTriangleVertex (l + 2)))))
      (e₁ ∘ R₁.symm '' χ.corners)) ?_ ((χ.finite_corners.image _).insert _)).trans
        ((ncard_insert_le _ _).trans (Nat.add_le_add_right
          (ncard_image_le χ.finite_corners) 1))
    rintro z ⟨hz, hm⟩
    rcases hK.symm.subset (sphere_subset_closedBall hz) with ⟨z', hz', rfl⟩ | ⟨z', hz', rfl⟩
    · refine .inr ⟨R₁ z', χ.mem_corners (by simpa [hR₁, hD] using hz') ?_, by simp⟩
      rwa [he₁ z' hz'] at hm
    · have hzc := X₂.mem_corners hz' (he₂ z' hz' ▸ hm)
      obtain ⟨i, hi, n, hn⟩ := h₂'.exists_vertex_of_corner hzc.1 hzc.2
      obtain rfl := Finset.mem_singleton.1 hi
      rcases (show ∀ n l : Fin 3, n = l ∨ n = l + 1 ∨ n = l + 2 by decide) n l with e | e | e
      iterate 2
        obtain ⟨s, hs, hs'⟩ := hv₂ n (by simp [e])
        have hz'' : z' = Circle.exp (π * s) := hn.symm.trans hs'
        refine .inr ⟨R₁ (Circle.exp (π * s)), χ.mem_corners
          (mem_closedBall_zero_iff.2 ((hR₁ _).trans_le (Circle.norm_coe _).le)) ?_, ?_⟩
        · rw [hz'', he₂ _ (mem_closedBall_zero_iff.2 (Circle.norm_coe _).le),
            show X₂.toFun _ = a s from ha₂ s hs] at hm
          rwa [ha₁ s hs]
        · rw [comp_apply, R₁.symm_apply_apply, hz'', (hP s hs).1.1, (hP s hs).1.2]
      exact .inl (hn ▸ e ▸ rfl)

end IsFacePolygon

end Canon

end
