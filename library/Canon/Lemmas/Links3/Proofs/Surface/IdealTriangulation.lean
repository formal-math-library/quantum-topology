/-
The ideal triangulations of a marked surface as glued ideal triangles.
-/
import Canon.Bridge.Proofs.MullerSkein.Triangulation
import Canon.Lemmas.Surface.PuncturedTriangulation
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.Scheme

/-!
# Ideal triangulations of a marked surface as glued ideal triangles

A `Canon.IdealTriangulation` of a marked surface consists of edges, which are smooth arcs between
marked points, and of characteristic maps of the faces, each side of which runs along an edge with
some parameter.  A `Surface.IdealTriangulation` is a homeomorphism from a space of ideal triangles
glued affinely along their sides.  The two sides on one edge run along it in opposite directions, so
after a change of the parameters of the sides, coned over each face, the characteristic maps of the
first kind give a triangulation of the second kind with the same faces, edges and sides.

## Main definitions and results

* `Published3.Links.puncturedTriangulation T`: the triangulation by closed triangles, with the
  marked points for vertices.
* `Published3.Links.idealTriangulation T`: the triangulation of the surface without its marked
  points by ideal triangles.
* `Published3.Links.coe_image_edgeSet`, `Published3.Links.coe_image_faceSet`: it has the edges and
  the faces of `T`.
-/

open Set Topology Metric Surface
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links

/-- The closed triangle of barycentric coordinates and the standard triangle of the plane. -/
def triangleHomeomorph : stdSimplex ℝ (Fin 3) ≃ₜ Canon.stdTriangle where
  toFun x := ⟨!₂[(x : Fin 3 → ℝ) 1, (x : Fin 3 → ℝ) 2], by
    obtain ⟨h0, h1, h2, hs⟩ := stdSimplex_coords x
    exact ⟨h1, h2, by simp; linarith⟩⟩
  invFun z := ⟨planeToTriangle z, mem_stdTriangle_iff.1 z.2, by
    rw [Fin.sum_univ_three]; exact planeToTriangle_sum _⟩
  left_inv x := by
    obtain ⟨h0, h1, h2, hs⟩ := stdSimplex_coords x
    refine DFunLike.ext _ _ fun i => ?_
    change planeToTriangle !₂[(x : Fin 3 → ℝ) 1, (x : Fin 3 → ℝ) 2] i = (x : Fin 3 → ℝ) i
    fin_cases i
    · rw [show ((⟨0, by norm_num⟩ : Fin 3)) = 0 from rfl, planeToTriangle_apply_zero]
      simp
      linarith
    · rfl
    · rfl
  right_inv z := Subtype.ext (by
    ext i
    fin_cases i <;> rfl)
  continuous_toFun := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    fin_cases i
    · exact (continuous_apply 1).comp continuous_subtype_val
    · exact (continuous_apply 2).comp continuous_subtype_val
  continuous_invFun := (continuous_planeToTriangle.comp continuous_subtype_val).subtype_mk _

/-- A point of the side `k` of the triangle, by the coordinate that grows along this side. -/
theorem coe_triangleHomeomorph_of_side {x : stdSimplex ℝ (Fin 3)} {k : Fin 3}
    (h : (x : Fin 3 → ℝ) (k + 2) = 0) :
    (triangleHomeomorph x : EuclideanSpace ℝ (Fin 2)) =
      Canon.sidePath k ((x : Fin 3 → ℝ) (k + 1)) := by
  obtain ⟨h0, h1, h2, hs⟩ := stdSimplex_coords x
  ext i
  fin_cases k <;> fin_cases i <;>
    simp [triangleHomeomorph, Canon.sidePath, Canon.stdTriangleVertex, Fin.add_def] at h ⊢ <;>
    linarith

/-- The corners of the triangle are its vertices. -/
theorem coe_triangleHomeomorph_corner (k : Fin 3) :
    (triangleHomeomorph (triangleCorner k) : EuclideanSpace ℝ (Fin 2)) =
      Canon.stdTriangleVertex k := by
  ext i
  fin_cases k <;> fin_cases i <;>
    simp [triangleHomeomorph, triangleCorner_apply, Canon.stdTriangleVertex]

variable {M : Canon.MarkedSurface} (T : Canon.IdealTriangulation M)

/-- The closed triangle parametrises each face in such a way that every side has the parameter of
its edge, read forwards or backwards. -/
theorem exists_sideParametrisation (f : Fin T.numFaces) :
    ∃ e : stdSimplex ℝ (Fin 3) ≃ₜ Canon.stdTriangle,
      (∀ k, (e (triangleCorner k) : EuclideanSpace ℝ (Fin 2)) = Canon.stdTriangleVertex k) ∧
      ∀ (k : Fin 3) (x : stdSimplex ℝ (Fin 3)), (x : Fin 3 → ℝ) (k + 2) = 0 →
        (e x : EuclideanSpace ℝ (Fin 2)) ∈ Canon.sidePath k '' Icc 0 1 ∧
          T.face f (e x) = T.sidePoint f k ((x : Fin 3 → ℝ) (k + 1)) := by
  obtain ⟨e₁, he₁⟩ := T.exists_facePolygon f
  obtain ⟨e₀, he₀⟩ := Canon.exists_homeomorph_stdTriangle_of_isRimLoop (n := 3)
    (by exact_mod_cast Canon.isRimLoop_rimPath)
  have key : ∀ (k : Fin 3) (x : stdSimplex ℝ (Fin 3)), (x : Fin 3 → ℝ) (k + 2) = 0 →
      e₀.symm (triangleHomeomorph x) =
        Canon.polygonPoint 3 ((k : ℕ) + (x : Fin 3 → ℝ) (k + 1)) := by
    intro k x hx
    have hI : (x : Fin 3 → ℝ) (k + 1) ∈ Icc (0 : ℝ) 1 := by
      constructor <;> fin_cases k <;> simp at hx ⊢
    have hk : ((k : ℕ) : ℝ) ≤ 2 := by exact_mod_cast (by omega : (k : ℕ) ≤ 2)
    rw [Homeomorph.symm_apply_eq]
    refine Subtype.ext ?_
    rw [he₀ _ ⟨by linarith [hI.1, (k : ℕ).cast_nonneg (α := ℝ)], by push_cast; linarith [hI.2]⟩,
      Canon.rimPath_add k hI, coe_triangleHomeomorph_of_side hx]
  refine ⟨triangleHomeomorph.trans (e₀.symm.trans e₁), fun k => ?_, fun k x hx => ?_⟩
  · have h1 : ((triangleCorner k : stdSimplex ℝ (Fin 3)) : Fin 3 → ℝ) (k + 2) = 0 := by
      rw [triangleCorner_apply, if_neg ((show ∀ k : Fin 3, k + 2 ≠ k by decide) k)]
    have h2 : ((triangleCorner k : stdSimplex ℝ (Fin 3)) : Fin 3 → ℝ) (k + 1) = 0 := by
      rw [triangleCorner_apply, if_neg ((show ∀ k : Fin 3, k + 1 ≠ k by decide) k)]
    change (e₁ (e₀.symm (triangleHomeomorph (triangleCorner k))) : EuclideanSpace ℝ (Fin 2)) = _
    rw [key k _ h1, h2]
    exact (he₁ k 0 (left_mem_Icc.2 zero_le_one)).2.2.1 rfl
  · have hI : (x : Fin 3 → ℝ) (k + 1) ∈ Icc (0 : ℝ) 1 := by
      obtain ⟨h0, h1, h2, hs⟩ := stdSimplex_coords x
      constructor <;> fin_cases k <;> simp at hx ⊢
    change (e₁ (e₀.symm (triangleHomeomorph x)) : EuclideanSpace ℝ (Fin 2)) ∈ _ ∧
      T.face f (e₁ (e₀.symm (triangleHomeomorph x))) = _
    rw [key k x hx]
    exact ⟨(he₁ k _ hI).1, (he₁ k _ hI).2.1⟩

/-- The parametrisation of a face by the closed triangle. -/
def parametrisation (f : Fin T.numFaces) : stdSimplex ℝ (Fin 3) ≃ₜ Canon.stdTriangle :=
  (exists_sideParametrisation T f).choose

/-- The characteristic map of a face in this parametrisation. -/
def faceMap (f : Fin T.numFaces) (x : stdSimplex ℝ (Fin 3)) : M.carrier :=
  T.face f (parametrisation T f x)

theorem parametrisation_corner (f : Fin T.numFaces) (k : Fin 3) :
    (parametrisation T f (triangleCorner k) : EuclideanSpace ℝ (Fin 2)) =
      Canon.stdTriangleVertex k :=
  (exists_sideParametrisation T f).choose_spec.1 k

theorem parametrisation_mem (f : Fin T.numFaces) {k : Fin 3} {x : stdSimplex ℝ (Fin 3)}
    (hx : (x : Fin 3 → ℝ) (k + 2) = 0) :
    (parametrisation T f x : EuclideanSpace ℝ (Fin 2)) ∈ Canon.sidePath k '' Icc 0 1 :=
  ((exists_sideParametrisation T f).choose_spec.2 k x hx).1

/-- On a side the characteristic map is the edge in its own parameter. -/
theorem faceMap_of_side (f : Fin T.numFaces) {k : Fin 3} {x : stdSimplex ℝ (Fin 3)}
    (hx : (x : Fin 3 → ℝ) (k + 2) = 0) :
    faceMap T f x = T.sidePoint f k ((x : Fin 3 → ℝ) (k + 1)) :=
  ((exists_sideParametrisation T f).choose_spec.2 k x hx).2

theorem continuous_faceMap (f : Fin T.numFaces) : Continuous (faceMap T f) :=
  (T.face_continuousOn f).comp_continuous
    (continuous_subtype_val.comp (parametrisation T f).continuous) fun x =>
      (parametrisation T f x).2

/-- A point whose image lies on the open side `k` lies on the side `k`, off the corners. -/
theorem coord_of_mem_side {f : Fin T.numFaces} {k : Fin 3} {x : stdSimplex ℝ (Fin 3)}
    (h : (parametrisation T f x : EuclideanSpace ℝ (Fin 2)) ∈ Canon.stdTriangleSide k) :
    (x : Fin 3 → ℝ) (k + 2) = 0 ∧ (x : Fin 3 → ℝ) (k + 1) ∈ Ioo (0 : ℝ) 1 := by
  -- the point of the edge fixes the parameter
  obtain ⟨t, ht, hte⟩ := (T.face_side f k).mapsTo h
  set s := if T.sense f k then t else 1 - t with hsd
  have hs : s ∈ Ioo (0 : ℝ) 1 := by
    rw [hsd]; split_ifs
    exacts [ht, ⟨by linarith [ht.2], by linarith [ht.1]⟩]
  have hpt : T.sidePoint f k s = T.face f (parametrisation T f x) := by
    rw [Canon.IdealTriangulation.sidePoint, hsd, ← hte]; split_ifs <;> simp
  -- the point of the side at this parameter
  let y : stdSimplex ℝ (Fin 3) := ⟨sideAt k s, (sideAt_mem k hs.1 hs.2).1⟩
  have hy2 : (y : Fin 3 → ℝ) (k + 2) = 0 := sideAt_add_two k s
  have hy1 : (y : Fin 3 → ℝ) (k + 1) = s := sideAt_add_one k s
  have hfy : T.face f (parametrisation T f y) = T.face f (parametrisation T f x) := by
    rw [← hpt]
    exact (faceMap_of_side T f hy2).trans (by rw [hy1])
  have hm : T.face f (parametrisation T f y) ∉ M.marked := by
    rw [hfy, ← hte]
    exact (T.edge _).notMem_marked t ht
  have hyside : (parametrisation T f y : EuclideanSpace ℝ (Fin 2)) ∈ Canon.stdTriangleSide k := by
    obtain ⟨u, hu, hue⟩ := parametrisation_mem T f hy2
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hu with rfl | rfl | hu'
    · exact absurd (by
        rw [← hue]; simpa [Canon.sidePath] using T.face_vertex_mem_marked f k) hm
    · exact absurd (by
        rw [← hue]; simpa [Canon.sidePath] using T.face_vertex_mem_marked f (k + 1)) hm
    · exact hue ▸ Canon.sidePath_image k ▸ mem_image_of_mem _ hu'
  have hxy : y = x := (parametrisation T f).injective
    (Subtype.ext ((T.face_side f k).injOn hyside h hfy))
  rw [← hxy]
  exact ⟨hy2, hy1 ▸ hs⟩

/-- Two points of different sides on one edge, at opposite parameters, are glued. -/
theorem closedSideGlued {p q : Fin T.numFaces × Fin 3} (hne : p ≠ q)
    (h : T.side p.1 p.2 = T.side q.1 q.2) {x y : stdSimplex ℝ (Fin 3)}
    (hx : (x : Fin 3 → ℝ) (p.2 + 2) = 0) (hy : (y : Fin 3 → ℝ) (q.2 + 2) = 0)
    (hxy : (y : Fin 3 → ℝ) (q.2 + 1) = 1 - (x : Fin 3 → ℝ) (p.2 + 1)) :
    ClosedSideGlued T.side ⟨p.1, x⟩ ⟨q.1, y⟩ := by
  have hsum : ∀ (k : Fin 3) (z : stdSimplex ℝ (Fin 3)),
      (z : Fin 3 → ℝ) k + (z : Fin 3 → ℝ) (k + 1) + (z : Fin 3 → ℝ) (k + 2) = 1 := by
    intro k z
    obtain ⟨-, -, -, hs⟩ := stdSimplex_coords z
    fin_cases k <;> simp at hs ⊢ <;> linarith
  refine ⟨p.2, q.2, hne, h, hx, hy, ?_, ?_⟩
  · linarith [hsum q.2 y]
  · linarith [hsum p.2 x]

/-- Glued points of the triangles have the same image. -/
theorem faceMap_eq_of_glued {p q : (_ : Fin T.numFaces) × stdSimplex ℝ (Fin 3)}
    (h : ClosedSideGlued T.side p q) : faceMap T p.1 p.2 = faceMap T q.1 q.2 := by
  obtain ⟨k, l, hne, hside, hp, hq, h1, h2⟩ := h
  have hsum : (p.2 : Fin 3 → ℝ) k + (p.2 : Fin 3 → ℝ) (k + 1) + (p.2 : Fin 3 → ℝ) (k + 2) = 1 := by
    obtain ⟨-, -, -, hs⟩ := stdSimplex_coords p.2
    fin_cases k <;> simp at hs ⊢ <;> linarith
  have h3 : (q.2 : Fin 3 → ℝ) (l + 1) = 1 - (p.2 : Fin 3 → ℝ) (k + 1) := by linarith
  rw [faceMap_of_side T p.1 hp, faceMap_of_side T q.1 hq, h3, Canon.IdealTriangulation.sidePoint,
    Canon.IdealTriangulation.sidePoint, ← hside, T.sense_eq_not hne hside]
  cases T.sense q.1 l <;> simp

/-- Points of the triangles with the same image are glued, at the corners in several steps. -/
theorem eqvGen_of_faceMap_eq {p q : (_ : Fin T.numFaces) × stdSimplex ℝ (Fin 3)}
    (h : faceMap T p.1 p.2 = faceMap T q.1 q.2) :
    Relation.EqvGen (ClosedSideGlued T.side) p q := by
  obtain ⟨f, x⟩ := p
  obtain ⟨g, y⟩ := q
  change T.face f (parametrisation T f x) = T.face g (parametrisation T g y) at h
  rcases Canon.mem_stdTriangle_cases (parametrisation T f x).2 with hz | ⟨k, hk⟩ | ⟨k, hk⟩
  · obtain ⟨rfl, e⟩ := T.eq_of_face_eq_interior (parametrisation T g y).2 hz h.symm
    rw [(parametrisation T g).injective (Subtype.ext e)]
    exact Relation.EqvGen.refl _
  · obtain ⟨l, hl, hside⟩ := T.exists_side_of_face_mem_inner (parametrisation T g y).2
      (h ▸ (T.face_side f k).mapsTo hk)
    by_cases hp : ((f, k) : Fin T.numFaces × Fin 3) = (g, l)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
      rw [(parametrisation T f).injective (Subtype.ext ((T.face_side f k).injOn hk hl h))]
      exact Relation.EqvGen.refl _
    obtain ⟨hx, hs⟩ := coord_of_mem_side T hk
    obtain ⟨hy, hu⟩ := coord_of_mem_side T hl
    refine Relation.EqvGen.rel _ _ (closedSideGlued T hp hside.symm hx hy ?_)
    have e := (faceMap_of_side T f hx).symm.trans (h.trans (faceMap_of_side T g hy))
    simp only [Canon.IdealTriangulation.sidePoint, T.sense_eq_not hp hside.symm, hside] at e
    cases hb : T.sense g l
    · simp only [hb, Bool.not_false, if_true, Bool.false_eq_true, if_false] at e
      have := (T.edge _).injOn hs ⟨by linarith [hu.2], by linarith [hu.1]⟩ e
      linarith
    · simp only [hb, Bool.not_true, Bool.false_eq_true, if_false, if_true] at e
      have := (T.edge _).injOn ⟨by linarith [hs.2], by linarith [hs.1]⟩ hu e
      linarith
  · obtain ⟨m, hm⟩ := (T.face_mem_marked_iff (parametrisation T g y).2).1
      (h ▸ hk ▸ T.face_vertex_mem_marked f k)
    have hx : x = triangleCorner k := (parametrisation T f).injective
      (Subtype.ext (hk.trans (parametrisation_corner T f k).symm))
    have hy : y = triangleCorner m := (parametrisation T g).injective
      (Subtype.ext (hm.symm.trans (parametrisation_corner T g m).symm))
    -- corners at one marked point follow one another
    have hc := T.eqvGen_nextCorner_of_vertex_eq (c := (f, k - 1)) (d := (g, m - 1))
      (by simpa [hk, ← hm] using h)
    suffices H : ∀ c d, Relation.EqvGen T.gluing.NextCorner c d →
        Relation.EqvGen (ClosedSideGlued T.side) ⟨c.1, triangleCorner (c.2 + 1)⟩
          ⟨d.1, triangleCorner (d.2 + 1)⟩ by
      simpa [hx, hy] using H _ _ hc
    intro c d hcd
    induction hcd with
    | rel c d hcd =>
      refine Relation.EqvGen.rel _ _ (closedSideGlued T (p := c) (q := (d.1, d.2 + 1))
        hcd.2.symm hcd.1.symm ?_ ?_ ?_)
      · rw [triangleCorner_apply, if_neg ((show ∀ k : Fin 3, k + 2 ≠ k + 1 by decide) c.2)]
      · rw [triangleCorner_apply,
          if_neg ((show ∀ k : Fin 3, k + 1 + 2 ≠ k + 1 by decide) d.2)]
      · rw [triangleCorner_apply, triangleCorner_apply, if_pos rfl,
          if_neg ((show ∀ k : Fin 3, k + 1 + 1 ≠ k + 1 by decide) d.2), sub_self]
    | refl => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ i₁ i₂ => exact i₁.trans _ _ _ i₂

/-- No edge is a side three times. -/
theorem sideLeTwo : SideLeTwo T.side := by
  intro p q r hpq hqr
  by_contra! h
  have h1 := T.sense_eq_not h.1 hpq
  have h2 := T.sense_eq_not h.2.1 hqr
  have h3 := T.sense_eq_not h.2.2 (hpq.trans hqr)
  rw [h2, Bool.not_not] at h1
  rw [h1] at h3
  exact absurd h3 (by cases T.sense r.1 r.2 <;> simp)

/-- **The triangulation by closed triangles.**  The closed surface is glued from the closed
triangles of an ideal triangulation, with the marked points for vertices. -/
def puncturedTriangulation :
    PuncturedIdealTriangulation M.carrier (M.marked : Set M.carrier) (Fin T.numFaces)
      (Fin T.numEdges) :=
  PuncturedIdealTriangulation.ofFaceMaps T.side
    (fun e => let ⟨p, hp⟩ := T.exists_side_eq e; ⟨p.1, p.2, hp⟩) (sideLeTwo T) (faceMap T)
    (continuous_faceMap T)
    (fun s => by
      obtain ⟨f, z, hz, rfl⟩ := T.exists_face_eq s
      exact ⟨f, (parametrisation T f).symm ⟨z, hz⟩, by simp [faceMap]⟩)
    (fun _ _ h => faceMap_eq_of_glued T h) (fun _ _ h => eqvGen_of_faceMap_eq T h) (by
      ext p
      constructor
      · rintro ⟨c, rfl⟩
        change T.face c.1 (parametrisation T c.1 (triangleCorner c.2)) ∈ _
        rw [parametrisation_corner]
        exact T.face_vertex_mem_marked c.1 c.2
      · intro hp
        obtain ⟨f, z, hz, rfl⟩ := T.exists_face_eq p
        obtain ⟨k, rfl⟩ := (T.face_mem_marked_iff hz).1 hp
        exact ⟨(f, k), congrArg (T.face f) (parametrisation_corner T f k)⟩)

/-- **The triangulation by ideal triangles.**  The surface without its marked points is glued from
the ideal triangles of an ideal triangulation, with the same sides on the same edges. -/
def idealTriangulation :
    Surface.IdealTriangulation M.punctured (Fin T.numFaces) (Fin T.numEdges) :=
  (puncturedTriangulation T).toIdealTriangulation

/-- The sides of the faces are kept. -/
@[simp] theorem idealTriangulation_side : (idealTriangulation T).side = T.side := rfl

/-- The characteristic map of a face is that of the given triangulation after a change of the
parameters in the triangle. -/
theorem coe_idealTriangulation_faceMap (f : Fin T.numFaces) (x : idealTriangle) :
    ((idealTriangulation T).faceMap f x : M.carrier) =
      T.face f (parametrisation T f (toSimplex x)) := rfl

/-- A point of the closed triangle goes to a corner exactly when it is one. -/
theorem parametrisation_mem_range_vertex_iff {f : Fin T.numFaces} {x : stdSimplex ℝ (Fin 3)} :
    (parametrisation T f x : EuclideanSpace ℝ (Fin 2)) ∈ range Canon.stdTriangleVertex ↔
      ∃ i, (x : Fin 3 → ℝ) i = 1 := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [show x = triangleCorner k from (parametrisation T f).injective
      (Subtype.ext (hk.symm.trans (parametrisation_corner T f k).symm)), triangleCorner_apply,
      if_pos rfl]
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [eq_triangleCorner hk, parametrisation_corner]⟩

/-- The face `f` is the face `f` of the given triangulation, without the marked points. -/
theorem coe_image_faceSet (f : Fin T.numFaces) :
    Subtype.val '' (idealTriangulation T).faceSet f =
      T.face f '' Canon.stdTriangle \ (M.marked : Set M.carrier) := by
  ext s
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨⟨_, (parametrisation T f (toSimplex x)).2, rfl⟩, ((idealTriangulation T).faceMap f x).2⟩
  · rintro ⟨⟨z, hz, rfl⟩, hs⟩
    have hx : ¬ ∃ i, ((parametrisation T f).symm ⟨z, hz⟩ : Fin 3 → ℝ) i = 1 := by
      rw [← parametrisation_mem_range_vertex_iff T (f := f), Homeomorph.apply_symm_apply,
        ← T.face_mem_marked_iff hz]
      exact hs
    refine ⟨_, ⟨ofSimplex _ hx, rfl⟩, ?_⟩
    rw [coe_idealTriangulation_faceMap, toSimplex_ofSimplex, Homeomorph.apply_symm_apply]

/-- The edge `i` is the edge `i` of the given triangulation. -/
theorem coe_image_edgeSet (i : Fin T.numEdges) :
    Subtype.val '' (idealTriangulation T).edgeSet i = (T.edge i).inner := by
  ext s
  constructor
  · rintro ⟨_, ⟨f, k, x, hfk, hx, rfl⟩, rfl⟩
    obtain ⟨u, hu, hue⟩ := parametrisation_mem T f (x := toSimplex x) hx
    have hv : (parametrisation T f (toSimplex x) : EuclideanSpace ℝ (Fin 2)) ∉
        range Canon.stdTriangleVertex := fun h =>
      not_exists_toSimplex_eq_one x ((parametrisation_mem_range_vertex_iff T).1 h)
    rw [coe_idealTriangulation_faceMap, ← hfk]
    refine (T.face_side f k).mapsTo ?_
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hu with rfl | rfl | hu'
    · exact absurd ⟨k, by rw [← hue]; simp [Canon.sidePath]⟩ hv
    · exact absurd ⟨k + 1, by rw [← hue]; simp [Canon.sidePath]⟩ hv
    · exact hue ▸ Canon.sidePath_image k ▸ mem_image_of_mem _ hu'
  · intro hs
    obtain ⟨⟨f, k⟩, hfk⟩ := T.exists_side_eq i
    obtain ⟨z, hz, rfl⟩ := (T.face_side f k).surjOn (hfk ▸ hs)
    have hzT : z ∈ Canon.stdTriangle := by
      obtain ⟨u, hu, rfl⟩ := (Canon.sidePath_image k).symm ▸ hz
      exact Canon.sidePath_mem_stdTriangle k (Ioo_subset_Icc_self hu)
    have hx := coord_of_mem_side T (f := f) (k := k) (x := (parametrisation T f).symm ⟨z, hzT⟩)
      (by rwa [Homeomorph.apply_symm_apply])
    have hx' : ¬ ∃ i, ((parametrisation T f).symm ⟨z, hzT⟩ : Fin 3 → ℝ) i = 1 := by
      rw [← parametrisation_mem_range_vertex_iff T (f := f), Homeomorph.apply_symm_apply,
        ← T.face_mem_marked_iff hzT]
      obtain ⟨t, ht, hte⟩ := (T.face_side f k).mapsTo hz
      exact hte ▸ (T.edge _).notMem_marked t ht
    refine ⟨_, ⟨f, k, ofSimplex _ hx', hfk, hx.1, rfl⟩, ?_⟩
    rw [coe_idealTriangulation_faceMap, toSimplex_ofSimplex, Homeomorph.apply_symm_apply]

end Published3.Links
