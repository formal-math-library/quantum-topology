/-
Ideal triangulations of a punctured surface with given characteristic maps of the faces.
-/
import Canon.Bridge.Proofs.Export.Skein.TriangleModel
import Canon.Lemmas.Surface.IdealTriangulation.SmoothInverse
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.EdgeStar

/-!
# Ideal triangulations with given characteristic maps

An ideal triangulation of a marked surface by ideal arcs and characteristic maps of the faces
matches the sides of the faces along the arcs, but not their parameters.  Characteristic maps of
the same faces with matching parameters glue the punctured surface from ideal triangles.

## Main results

* `Links5.exists_idealTriangulation_of_face`: the triangulation of the punctured surface.
* `Links5.exists_idealTriangulation_of_closedFace`: the same for maps of closed triangles.
-/

open Set Function Canon Topology
open Surface (idealTriangle planeToTriangle triangleToPlane planeSide SideGlued)

noncomputable section

namespace Links5

variable {S : MarkedSurface} (T : Canon.IdealTriangulation S)

/-- No edge is a side three times. -/
theorem sideLeTwo_side : Surface.SideLeTwo T.side := by
  intro p q r hpq hqr
  by_contra! h
  obtain ⟨h1, h2, h3⟩ := h
  have hsub : ({p, q, r} : Set (Fin T.numFaces × Fin 3)) ⊆
      {p | T.side p.1 p.2 = T.side r.1 r.2} := by
    rintro s (rfl | rfl | rfl)
    exacts [hpq.trans hqr, hqr, rfl]
  have hcard : ({p, q, r} : Set (Fin T.numFaces × Fin 3)).ncard = 3 :=
    Set.ncard_eq_three.2 ⟨p, q, r, h1, h3, h2, rfl⟩
  have hle := hcard ▸ Set.ncard_le_ncard hsub
  rcases (T.edge (T.side r.1 r.2)).isInterior_or_isBoundary with hi | hb
  · rw [T.ncard_interior _ hi] at hle
    omega
  · rw [T.ncard_boundary _ hb] at hle
    omega

/-- A point of the ideal triangle is inside or on a side. -/
theorem pos_or_exists_side (x : idealTriangle) : (∀ i, 0 < x.1 i) ∨ ∃ k : Fin 3, x.1 (k + 2) = 0 :=
  or_iff_not_imp_left.2 fun h => by
    obtain ⟨i, hi⟩ := not_forall.1 h
    exact ⟨i + 1, by
      rw [show i + 1 + 2 = i from (show ∀ i : Fin 3, i + 1 + 2 = i by decide) i]
      exact (x.2.1.1 i).antisymm' (not_lt.1 hi)⟩

variable {T} in
/-- **Gluing ideal triangles.**  Characteristic maps of the faces of a triangulation, in which the
parameters of sides over one edge match, give a triangulation of the punctured surface by ideal
triangles with the same edges. -/
theorem exists_idealTriangulation_of_face {d : Fin T.numFaces → Fin 3}
    {ψ : Fin T.numFaces → idealTriangle → S.punctured}
    (hψ : IsQuotientMap fun p : (_ : Fin T.numFaces) × idealTriangle => ψ p.1 p.2)
    (hface : ∀ f x, (∀ i, 0 < x.1 i) → (ψ f x : S.carrier) ∈ T.openFace f)
    (hface' : ∀ f, InjOn (ψ f) {x | ∀ i, 0 < x.1 i})
    (hside : ∀ f k x, x.1 (k + 2) = 0 → (ψ f x : S.carrier) ∈ (T.edge (T.side f (k + d f))).inner)
    (hside' : ∀ f k, InjOn (ψ f) {x | x.1 (k + 2) = 0})
    (hg : ∀ f k g l, (f, k) ≠ (g, l) → T.side f (k + d f) = T.side g (l + d g) →
      ∀ x y : idealTriangle, x.1 (k + 2) = 0 → y.1 (l + 2) = 0 → y.1 l = x.1 (k + 1) →
        ψ f x = ψ g y) :
    ∃ lam : Surface.IdealTriangulation S.punctured (Fin T.numFaces) (Fin T.numEdges),
      (∀ f k, lam.side f k = T.side f (k + d f)) ∧ (∀ f, lam.faceMap f = ψ f) ∧
      ∀ e, Subtype.val '' lam.edgeSet e = (T.edge e).inner := by
  have hsurj : ∀ e, ∃ f k, T.side f (k + d f) = e := fun e => by
    obtain ⟨p, hp⟩ := T.exists_side_eq e
    exact ⟨p.1, p.2 - d p.1, by rw [sub_add_cancel]; exact hp⟩
  have hturn : ∀ p q : Fin T.numFaces × Fin 3,
      (p.1, p.2 + d p.1) = (q.1, q.2 + d q.1) → p = q := by
    rintro ⟨f, k⟩ ⟨g, l⟩ h
    obtain ⟨rfl : f = g, h⟩ := Prod.mk.inj h
    exact congrArg _ (add_right_cancel h)
  have hle : Surface.SideLeTwo fun f k => T.side f (k + d f) := fun p q r hpq hqr =>
    (sideLeTwo_side T (p.1, p.2 + d p.1) (q.1, q.2 + d q.1) (r.1, r.2 + d r.1) hpq hqr).imp
      (hturn _ _) (Or.imp (hturn _ _) (hturn _ _))
  have hfib : ∀ p q : (_ : Fin T.numFaces) × idealTriangle, ψ p.1 p.2 = ψ q.1 q.2 ↔
      p = q ∨ SideGlued (fun f k => T.side f (k + d f)) p q := by
    rintro ⟨f, x⟩ ⟨g, y⟩
    constructor
    · intro h
      have h' : (ψ f x : S.carrier) = ψ g y := congrArg Subtype.val h
      rcases pos_or_exists_side x with hx | ⟨k, hx⟩ <;>
        rcases pos_or_exists_side y with hy | ⟨l, hy⟩
      · obtain rfl : f = g := by_contra fun hne => disjoint_left.1 (T.face_disjoint hne)
          (hface f x hx) (h' ▸ hface g y hy)
        exact .inl (congrArg _ (hface' f hx hy h))
      · exact (disjoint_left.1 (T.edge_face_disjoint _ _) (hside g l y hy)
          (h' ▸ hface f x hx)).elim
      · exact (disjoint_left.1 (T.edge_face_disjoint _ _) (hside f k x hx)
          (h' ▸ hface g y hy)).elim
      · have he : T.side f (k + d f) = T.side g (l + d g) := by_contra fun hne =>
          disjoint_left.1 (T.edge_disjoint hne) (hside f k x hx) (h' ▸ hside g l y hy)
        by_cases hkl : (f, k) = (g, l)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hkl
          exact .inl (congrArg _ (hside' f k hx hy h))
        · have hx' := Surface.idealTriangle_pos_of_side x.2 hx
          have hx1 := Surface.idealTriangle_lt_one x.2 (k + 1)
          let z : idealTriangle := ⟨Surface.sideAt l (1 - x.1 (k + 1)),
            Surface.sideAt_mem l (sub_pos.2 hx1) (sub_lt_self _ hx'.2)⟩
          have hz : z.1 (l + 2) = 0 := Surface.sideAt_add_two _ _
          have hzl : z.1 l = x.1 (k + 1) := (Surface.sideAt_self _ _).trans (sub_sub_cancel _ _)
          obtain rfl : y = z := hside' g l hy hz (h.symm.trans (hg f k g l hkl he x z hx hz hzl))
          have hs := Surface.idealTriangle_sum x.2 k
          refine .inr ⟨k, l, hkl, he, hx, hz, hzl, (Surface.sideAt_add_one _ _).trans ?_⟩
          linarith
    · rintro (h | ⟨k, l, hkl, hs, hk, hl, h1, -⟩)
      · cases h
        rfl
      · exact hg f k g l hkl hs x y hk hl h1
  let lam : Surface.IdealTriangulation S.punctured (Fin T.numFaces) (Fin T.numEdges) :=
    { side := fun f k => T.side f (k + d f)
      finite_faces := inferInstance
      side_surjective := hsurj
      side_le_two := hle
      toHomeomorph := Surface.IdealRealization.homeomorphOfIsQuotientMap _ hψ hfib }
  have hf : ∀ f, lam.faceMap f = ψ f := fun f => rfl
  refine ⟨lam, fun f k => rfl, hf, fun e => subset_antisymm ?_ fun y hy => ?_⟩
  · rintro _ ⟨_, ⟨f, k, x, rfl, hx, rfl⟩, rfl⟩
    exact hside f k x hx
  · have hm : y ∈ S.punctured := fun hm => by
      obtain ⟨t, ht, rfl⟩ := hy
      exact (T.edge e).notMem_marked t ht hm
    obtain ⟨⟨f, x⟩, hx⟩ := hψ.surjective ⟨y, hm⟩
    have hxy : (ψ f x : S.carrier) = y := congrArg Subtype.val hx
    rcases pos_or_exists_side x with h | ⟨k, h⟩
    · exact (disjoint_left.1 (T.edge_face_disjoint e f) hy (hxy ▸ hface f x h)).elim
    · refine ⟨⟨y, hm⟩, ⟨f, k, x, by_contra fun hne => ?_, h, hx⟩, rfl⟩
      exact disjoint_left.1 (T.edge_disjoint hne) (hside f k x h) (hxy.symm ▸ hy)

/-! ### Closed characteristic maps -/

/-- A point of the closed triangle in barycentric coordinates. -/
theorem planeToTriangle_triangleToPlane (x : stdSimplex ℝ (Fin 3)) :
    planeToTriangle (triangleToPlane x) = x := by
  have hx := (Surface.stdSimplex_coords x).2.2.2
  funext i
  fin_cases i
  · change 1 - x 1 - x 2 = x 0
    linarith
  · rfl
  · rfl

/-- The points of the closed triangle in the plane. -/
theorem triangleToPlane_mem (x : stdSimplex ℝ (Fin 3)) : triangleToPlane x ∈ stdTriangle :=
  Surface.mem_stdTriangle_iff.2 fun i => (planeToTriangle_triangleToPlane x).symm ▸ x.2.1 i

/-- Every point of the plane triangle has barycentric coordinates. -/
theorem exists_triangleToPlane_eq {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ stdTriangle) :
    ∃ x : stdSimplex ℝ (Fin 3), triangleToPlane x = z :=
  ⟨⟨planeToTriangle z, Surface.mem_stdTriangle_iff.1 hz, by
    simp [Fin.sum_univ_three, planeToTriangle]
    ring⟩, Surface.triangleToPlane_planeToTriangle z⟩

/-- The vertices in barycentric coordinates. -/
theorem triangleToPlane_mem_range_vertex_iff (x : stdSimplex ℝ (Fin 3)) :
    triangleToPlane x ∈ range stdTriangleVertex ↔ ∃ i, x i = 1 := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have h := congrFun ((Surface.planeToTriangle_stdTriangleVertex k).symm.trans
      ((congrArg planeToTriangle hk).trans (planeToTriangle_triangleToPlane x))) k
    exact h.symm.trans (if_pos rfl)
  · rintro ⟨i, hx⟩
    rcases Surface.planeToTriangle_mem_or_eq_vertex (triangleToPlane_mem x) with h | ⟨k, hk⟩
    · exact absurd ((congrFun (planeToTriangle_triangleToPlane x) i).trans hx) (h.2 i)
    · exact ⟨k, hk.symm⟩

/-- The points of a side in the plane. -/
theorem triangleToPlane_mem_side_iff {x : Fin 3 → ℝ} (hx : x ∈ idealTriangle) {k : Fin 3} :
    triangleToPlane x ∈ stdTriangleSide k ↔ x (k + 2) = 0 := by
  rw [Export.mem_stdTriangleSide_iff, Surface.planeToTriangle_triangleToPlane hx]
  exact and_iff_right hx

/-- The points of the interior in the plane. -/
theorem triangleToPlane_mem_interior_iff {x : Fin 3 → ℝ} (hx : x ∈ idealTriangle) :
    triangleToPlane x ∈ stdTriangleInterior ↔ ∀ i, 0 < x i := by
  rw [Surface.mem_stdTriangleInterior_iff, Surface.planeToTriangle_triangleToPlane hx]

/-- A point of a side and its parameter. -/
theorem triangleToPlane_eq_planeSide {x : Fin 3 → ℝ} (hx : x ∈ idealTriangle) {k : Fin 3}
    (hk : x (k + 2) = 0) : triangleToPlane x = planeSide k (x (k + 1)) := by
  conv_lhs => rw [Surface.eq_sideAt hx hk]
  rw [← Surface.planeToTriangle_planeSide, Surface.triangleToPlane_planeToTriangle]

variable {T} in
/-- **Gluing triangles with their vertices.**  The triangulation by ideal triangles given by maps of
the closed triangles, only the vertices of which go to marked points. -/
theorem exists_idealTriangulation_of_closedFace {d : Fin T.numFaces → Fin 3}
    {φ : Fin T.numFaces → EuclideanSpace ℝ (Fin 2) → S.carrier}
    (hφ : ∀ f, ContinuousOn (φ f) stdTriangle)
    (hV : ∀ f, ∀ z ∈ stdTriangle, φ f z ∈ S.marked ↔ z ∈ range stdTriangleVertex)
    (hface : ∀ f, BijOn (φ f) stdTriangleInterior (T.openFace f))
    (hside : ∀ f k, BijOn (φ f) (stdTriangleSide k) (T.edge (T.side f (k + d f))).inner)
    (hg : ∀ f k g l, (f, k) ≠ (g, l) → T.side f (k + d f) = T.side g (l + d g) →
      ∀ t ∈ Ioo (0 : ℝ) 1, φ f (planeSide k t) = φ g (planeSide l (1 - t))) :
    ∃ lam : Surface.IdealTriangulation S.punctured (Fin T.numFaces) (Fin T.numEdges),
      (∀ f k, lam.side f k = T.side f (k + d f)) ∧
      (∀ f (x : idealTriangle), (lam.faceMap f x : S.carrier) = φ f (triangleToPlane x)) ∧
      ∀ e, Subtype.val '' lam.edgeSet e = (T.edge e).inner := by
  have hV' : ∀ f (x : stdSimplex ℝ (Fin 3)), φ f (triangleToPlane x) ∈ (S.marked : Set S.carrier) ↔
      ∃ i, x i = 1 := fun f x =>
    (hV f _ (triangleToPlane_mem x)).trans (triangleToPlane_mem_range_vertex_iff x)
  have hm : ∀ f (x : idealTriangle), φ f (triangleToPlane x) ∈ S.punctured := fun f x h =>
    let ⟨i, hi⟩ := (hV' f (Surface.toSimplex x)).1 h
    x.2.2 i hi
  have hinj : Injective fun x : idealTriangle => triangleToPlane x := fun x y h => Subtype.ext
    ((Surface.planeToTriangle_triangleToPlane x.2).symm.trans
      ((congrArg planeToTriangle h).trans (Surface.planeToTriangle_triangleToPlane y.2)))
  refine (exists_idealTriangulation_of_face (d := d) (ψ := fun f x => ⟨_, hm f x⟩)
    (Surface.isQuotientMap_of_closed (S.marked : Set S.carrier)
      (fun f x => φ f (triangleToPlane x)) (fun f => ?_) (fun y hy => ?_) hV'
      (fun p => ⟨_, hm p.1 p.2⟩) fun p => rfl)
    (fun f x hx => (hface f).mapsTo ((triangleToPlane_mem_interior_iff x.2).2 hx))
    (fun f x hx y hy h => hinj ((hface f).injOn ((triangleToPlane_mem_interior_iff x.2).2 hx)
      ((triangleToPlane_mem_interior_iff y.2).2 hy) (congrArg Subtype.val h)))
    (fun f k x hx => (hside f k).mapsTo ((triangleToPlane_mem_side_iff x.2).2 hx))
    (fun f k x hx y hy h => hinj ((hside f k).injOn ((triangleToPlane_mem_side_iff x.2).2 hx)
      ((triangleToPlane_mem_side_iff y.2).2 hy) (congrArg Subtype.val h)))
    fun f k g l hkl he x y hx hy hxy => Subtype.ext ?_).imp fun lam h =>
      ⟨h.1, fun f x => congrArg Subtype.val (congrFun (h.2.1 f) x), h.2.2⟩
  · exact (hφ f).comp_continuous (Surface.continuous_triangleToPlane.comp continuous_subtype_val)
      triangleToPlane_mem
  · rcases T.cover y with h | ⟨i, h⟩ | ⟨f, hf⟩
    · exact absurd h hy
    · obtain ⟨⟨f, k⟩, rfl⟩ := T.exists_side_eq i
      obtain ⟨z, hz, rfl⟩ := (hside f (k - d f)).surjOn (by rwa [sub_add_cancel])
      obtain ⟨x, rfl⟩ := exists_triangleToPlane_eq (stdTriangleSide_subset _ hz)
      exact ⟨f, x, rfl⟩
    · obtain ⟨z, hz, rfl⟩ := (hface f).surjOn hf
      obtain ⟨x, rfl⟩ := exists_triangleToPlane_eq (stdTriangleInterior_subset hz)
      exact ⟨f, x, rfl⟩
  · have h := hg f k g l hkl he (x.1 (k + 1)) ⟨(Surface.idealTriangle_pos_of_side x.2 hx).2,
      Surface.idealTriangle_lt_one x.2 (k + 1)⟩
    have e : 1 - x.1 (k + 1) = y.1 (l + 1) := by
      have := Surface.idealTriangle_sum y.2 l
      linarith
    rwa [e, ← triangleToPlane_eq_planeSide x.2 hx, ← triangleToPlane_eq_planeSide y.2 hy] at h

end Links5
