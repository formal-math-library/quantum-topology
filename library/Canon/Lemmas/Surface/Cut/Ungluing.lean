/-
Ungluing an ideal triangulation: the glued space of a finer labelling of the sides, and its
projection onto the surface.
-/
import Canon.Lemmas.Surface.IdealRealization.Smooth
import Canon.Lemmas.Surface.IdealTriangulation

/-!
# Ungluing an ideal triangulation

Let `lam` be an ideal triangulation of a surface `S`.  An *ungluing* of `lam` is a second
labelling of the sides of its faces which identifies fewer sides: two sides with the same new
label lie on the same edge of `lam`.  The glued space of the new labelling is the surface cut
open along the edges whose two sides got different labels, and it projects onto `S`.  This file
contains the topology of that projection.

## Main definitions

* `Surface.IdealTriangulation.Ungluing lam F₁ E₁`: a labelling of the sides of the faces of
  `lam`, indexed by `F₁` through a bijection, by labels in `E₁`, finer than that of `lam`.
* `Surface.IdealTriangulation.Ungluing.proj`: the projection of the glued space onto `S`.
* `Surface.IdealTriangulation.Ungluing.IsNewSide`, `newBoundary`: the sides that have lost their
  partner, and the subset of the glued space that they form.
* `Surface.IdealTriangulation.Ungluing.offBoundary`: the projection off the new boundary, as a
  homeomorphism onto an open subset of `S`.
* `Surface.IdealTriangulation.sideFace`: a face of `lam` read in the coordinates adapted to one of
  its sides.

## Main statements

* `Surface.IdealTriangulation.Ungluing.mem_newBoundary_of_proj_eq`: two different points with the
  same projection lie on the new boundary.
* `Surface.IdealTriangulation.Ungluing.isQuotientMap_proj`: the projection is a quotient map.
* `Surface.IdealTriangulation.Ungluing.proj_edgeChart_symm`: around a new boundary side, the
  projection read in the chart of the glued space around that side is the face read in the
  coordinates adapted to the side.
-/

open Topology Set

noncomputable section

namespace Surface

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F E : Type*}

/-- The face `f` of an ideal triangulation read in the coordinates adapted to its side `k`: the
point of the surface given by the point of the face whose adapted coordinates are `v`.  Outside
the ideal triangle the value is the centre of the face. -/
def sideFace (lam : IdealTriangulation S F E) (f : F) (k : Fin 3)
    (v : EuclideanSpace ℝ (Fin 2)) : S :=
  lam.toHomeomorph (IdealRealization.mkOfPlane lam.side f (sidePoint k v))

/-- A face read in adapted coordinates, at the coordinates of a point of the ideal triangle. -/
theorem sideFace_of_mem (lam : IdealTriangulation S F E) (f : F) (k : Fin 3)
    {v : EuclideanSpace ℝ (Fin 2)} (h : sidePoint k v ∈ idealTriangle) :
    lam.sideFace f k v = lam.faceMap f ⟨sidePoint k v, h⟩ := by
  rw [sideFace, IdealRealization.mkOfPlane_of_mem f h]
  rfl

/-- An *ungluing* of the ideal triangulation `lam`: a labelling `side` of the sides of the faces
of `lam`, the faces being indexed by `F₁` through the bijection `face`, such that two sides with
the same label lie on the same edge of `lam`.  The glued space of `side` is the surface cut open
along the edges of `lam` whose two sides have different labels. -/
structure Ungluing (lam : IdealTriangulation S F E) (F₁ : Type*) (E₁ : Type*) where
  /-- The new label of the side `k` of the face `f`. -/
  side : F₁ → Fin 3 → E₁
  /-- The face of `lam` named by an index. -/
  face : F₁ ≃ F
  /-- The edge of `lam` on which the sides with a given new label lie. -/
  edge : E₁ → E
  /-- The sides with a given new label lie on one edge of `lam`. -/
  side_face : ∀ f k, lam.side (face f) k = edge (side f k)

namespace Ungluing

variable {lam : IdealTriangulation S F E} {F₁ E₁ : Type*} (U : Ungluing lam F₁ E₁)

/-- In an ungluing no label is carried by three sides. -/
theorem sideLeTwo : SideLeTwo U.side := by
  intro p q r hpq hqr
  have h1 : lam.side (U.face p.1) p.2 = lam.side (U.face q.1) q.2 := by
    rw [U.side_face, U.side_face, hpq]
  have h2 : lam.side (U.face q.1) q.2 = lam.side (U.face r.1) r.2 := by
    rw [U.side_face, U.side_face, hqr]
  have key : ∀ a b : F₁ × Fin 3, ((U.face a.1, a.2) : F × Fin 3) = (U.face b.1, b.2) → a = b := by
    rintro ⟨a, i⟩ ⟨b, j⟩ h
    simp only [Prod.mk.injEq] at h
    rw [U.face.injective h.1, h.2]
  rcases lam.side_le_two (U.face p.1, p.2) (U.face q.1, q.2) (U.face r.1, r.2) h1 h2
    with h | h | h
  · exact Or.inl (key _ _ h)
  · exact Or.inr (Or.inl (key _ _ h))
  · exact Or.inr (Or.inr (key _ _ h))

/-- The projection of the glued space of an ungluing onto the surface: a point of a face goes to
the point of the same face of `lam` with the same barycentric coordinates. -/
def proj (z : IdealRealization U.side) : S :=
  lam.toHomeomorph (IdealRealization.map U.face U.face.injective U.edge U.side_face z)

/-- The projection on a point of a face. -/
@[simp]
theorem proj_mk (f : F₁) (x : idealTriangle) :
    U.proj (IdealRealization.mk U.side f x) = lam.faceMap (U.face f) x :=
  rfl

/-- The projection is continuous. -/
theorem continuous_proj : Continuous U.proj :=
  lam.toHomeomorph.continuous.comp (IdealRealization.continuous_map _ _ _ _)

/-- The projection on a point given by a point of the plane of a face. -/
theorem proj_mkOfPlane (f : F₁) (x : Fin 3 → ℝ) :
    U.proj (IdealRealization.mkOfPlane U.side f x) =
      lam.toHomeomorph (IdealRealization.mkOfPlane lam.side (U.face f) x) := by
  by_cases h : x ∈ idealTriangle
  · rw [IdealRealization.mkOfPlane_of_mem f h, IdealRealization.mkOfPlane_of_mem _ h]
    rfl
  · unfold IdealRealization.mkOfPlane
    rw [dif_neg h, dif_neg h]
    rfl

/-- The side `k` of the face `f` is a *new boundary side* of the ungluing: it carries its new
label alone, while in `lam` it is glued to another side. -/
def IsNewSide (f : F₁) (k : Fin 3) : Prop :=
  IdealRealization.IsBoundarySide U.side f k ∧
    ¬ IdealRealization.IsBoundarySide lam.side (U.face f) k

/-- The *new boundary* of the glued space of an ungluing: the points of the new boundary
sides. -/
def newBoundary : Set (IdealRealization U.side) :=
  {z | ∃ (f : F₁) (k : Fin 3) (x : idealTriangle), U.IsNewSide f k ∧
    (x : Fin 3 → ℝ) (k + 2) = 0 ∧ IdealRealization.mk U.side f x = z}

/-- A point of a face lies on the new boundary exactly when it lies on a new boundary side of
that face. -/
theorem mk_mem_newBoundary_iff {f : F₁} {x : idealTriangle} :
    IdealRealization.mk U.side f x ∈ U.newBoundary ↔
      ∃ k, U.IsNewSide f k ∧ (x : Fin 3 → ℝ) (k + 2) = 0 := by
  constructor
  · rintro ⟨g, k, y, hn, hy, h⟩
    rcases (IdealRealization.mk_eq_mk_iff U.sideLeTwo).1 h with ⟨rfl, rfl⟩ | hg
    · exact ⟨k, hn, hy⟩
    · obtain ⟨i, l, hne, hil, hyi, -, -, -⟩ := hg
      obtain rfl : i = k := side_unique y.2 hyi hy
      exact absurd (hn.1 (f, l) hil.symm).symm hne
  · rintro ⟨k, hn, hx⟩
    exact ⟨f, k, x, hn, hx, rfl⟩

/-- The new boundary is closed. -/
theorem isClosed_newBoundary : IsClosed U.newBoundary := by
  rw [← isOpen_compl_iff, IdealRealization.isOpen_iff]
  intro f
  have h : {x : idealTriangle | IdealRealization.mk U.side f x ∈ U.newBoundaryᶜ} =
      ⋂ k : Fin 3, {x : idealTriangle | U.IsNewSide f k → (x : Fin 3 → ℝ) (k + 2) ≠ 0} := by
    ext x
    simp only [mem_compl_iff, mem_ofPred_eq, mk_mem_newBoundary_iff, not_exists, not_and,
      mem_iInter]
  rw [h]
  refine isOpen_iInter_of_finite fun k => ?_
  by_cases hk : U.IsNewSide f k
  · have e : {x : idealTriangle | U.IsNewSide f k → (x : Fin 3 → ℝ) (k + 2) ≠ 0} =
        {x : idealTriangle | (x : Fin 3 → ℝ) (k + 2) ≠ 0} := by
      ext x
      simp [hk]
    rw [e]
    exact isOpen_ne_fun ((continuous_apply _).comp continuous_subtype_val) continuous_const
  · have e : {x : idealTriangle | U.IsNewSide f k → (x : Fin 3 → ℝ) (k + 2) ≠ 0} = univ := by
      ext x
      simp [hk]
    rw [e]
    exact isOpen_univ

/-- Two different points of the glued space with the same projection lie on the new boundary. -/
theorem mem_newBoundary_of_proj_eq {z z' : IdealRealization U.side} (h : U.proj z = U.proj z')
    (hne : z ≠ z') : z ∈ U.newBoundary ∧ z' ∈ U.newBoundary := by
  obtain ⟨f, x, rfl⟩ := IdealRealization.exists_rep z
  obtain ⟨f', x', rfl⟩ := IdealRealization.exists_rep z'
  rw [proj_mk, proj_mk] at h
  rcases lam.faceMap_eq_faceMap_iff.1 h with ⟨hf, rfl⟩ | ⟨k, l, hkl, hs, hx, hx', h1, h2⟩
  · exact absurd (by rw [U.face.injective hf]) hne
  · have hside : U.side f k ≠ U.side f' l := fun hs' =>
      hne (IdealRealization.mk_eq_mk_of_glued ⟨k, l, fun e => hkl (by
        simp only [Prod.mk.injEq] at e ⊢
        exact ⟨congrArg U.face e.1, e.2⟩), hs', hx, hx', h1, h2⟩)
    have key : ∀ (g g' : F₁) (i j : Fin 3), (U.face g, i) ≠ (U.face g', j) →
        lam.side (U.face g) i = lam.side (U.face g') j → U.side g i ≠ U.side g' j →
        U.IsNewSide g i := by
      intro g g' i j hne' hs' hside'
      refine ⟨fun p hp => ?_, fun hb => hne' (hb (U.face g', j) hs'.symm).symm⟩
      have hp' : lam.side (U.face p.1) p.2 = lam.side (U.face g) i := by
        rw [U.side_face, U.side_face, hp]
      rcases lam.side_le_two (U.face p.1, p.2) (U.face g, i) (U.face g', j) hp' hs'
        with e | e | e
      · simp only [Prod.mk.injEq] at e
        exact Prod.ext (U.face.injective e.1) e.2
      · exact absurd e hne'
      · simp only [Prod.mk.injEq] at e
        have hpe : p = (g', j) := Prod.ext (U.face.injective e.1) e.2
        subst hpe
        exact absurd hp.symm hside'
    exact ⟨⟨f, k, x, key f f' k l hkl hs hside, hx, rfl⟩,
      ⟨f', l, x', key f' f l k (fun e => hkl e.symm) hs.symm (fun e => hside e.symm), hx', rfl⟩⟩

/-- A section of the projection: a point of the surface goes to a point of a face over it. -/
def sec (s : S) : IdealRealization U.side :=
  IdealRealization.mk U.side (U.face.symm (lam.exists_faceMap_eq s).choose)
    (lam.exists_faceMap_eq s).choose_spec.choose

/-- The section is a right inverse of the projection. -/
theorem proj_sec (s : S) : U.proj (U.sec s) = s := by
  rw [sec, proj_mk, Equiv.apply_symm_apply]
  exact (lam.exists_faceMap_eq s).choose_spec.choose_spec

/-- The projection is onto. -/
theorem surjective_proj : Function.Surjective U.proj := fun s => ⟨U.sec s, U.proj_sec s⟩

/-- Off the new boundary the section is a left inverse of the projection. -/
theorem sec_proj {z : IdealRealization U.side} (hz : z ∉ U.newBoundary) :
    U.sec (U.proj z) = z := by
  by_contra hne
  exact hz (U.mem_newBoundary_of_proj_eq (U.proj_sec (U.proj z)) hne).2

/-- The projection is a quotient map. -/
theorem isQuotientMap_proj : IsQuotientMap U.proj := by
  refine ⟨.of_isOpen_preimage_iff_isOpen fun s =>
    ⟨fun hs => ?_, fun hs => hs.preimage U.continuous_proj⟩, U.surjective_proj⟩
  rw [lam.isOpen_iff_faceMap]
  intro f
  have h := IdealRealization.isOpen_iff.1 hs (U.face.symm f)
  simpa using h

/-- A subset of the glued space off the new boundary is the full preimage of its image. -/
theorem preimage_image_proj {A : Set (IdealRealization U.side)} (hA : A ⊆ U.newBoundaryᶜ) :
    U.proj ⁻¹' (U.proj '' A) = A := by
  refine Subset.antisymm ?_ (subset_preimage_image _ _)
  rintro z ⟨z', hz', h⟩
  by_contra hz
  have hne : z' ≠ z := fun e => hz (e ▸ hz')
  exact hA hz' (U.mem_newBoundary_of_proj_eq h hne).1

/-- The projection maps open sets off the new boundary to open sets. -/
theorem isOpen_image_proj {A : Set (IdealRealization U.side)} (hA : IsOpen A)
    (hA' : A ⊆ U.newBoundaryᶜ) : IsOpen (U.proj '' A) := by
  rw [← U.isQuotientMap_proj.isOpen_preimage, U.preimage_image_proj hA']
  exact hA

/-- Off the new boundary, the projection of the glued space of an ungluing is a homeomorphism
onto an open subset of the surface. -/
def offBoundary : OpenPartialHomeomorph (IdealRealization U.side) S where
  toFun := U.proj
  invFun := U.sec
  source := U.newBoundaryᶜ
  target := U.proj '' U.newBoundaryᶜ
  map_source' z hz := mem_image_of_mem _ hz
  map_target' := by
    rintro _ ⟨z, hz, rfl⟩
    rw [U.sec_proj hz]
    exact hz
  left_inv' z hz := U.sec_proj hz
  right_inv' s _ := U.proj_sec s
  open_source := U.isClosed_newBoundary.isOpen_compl
  open_target := U.isOpen_image_proj U.isClosed_newBoundary.isOpen_compl Subset.rfl
  continuousOn_toFun := U.continuous_proj.continuousOn
  continuousOn_invFun := by
    refine (continuousOn_open_iff
      (U.isOpen_image_proj U.isClosed_newBoundary.isOpen_compl Subset.rfl)).2 fun t ht => ?_
    have e : U.proj '' U.newBoundaryᶜ ∩ U.sec ⁻¹' t = U.proj '' (U.newBoundaryᶜ ∩ t) := by
      ext s
      constructor
      · rintro ⟨⟨z, hz, rfl⟩, hs⟩
        rw [mem_preimage, U.sec_proj hz] at hs
        exact ⟨z, ⟨hz, hs⟩, rfl⟩
      · rintro ⟨z, ⟨hz, hzt⟩, rfl⟩
        refine ⟨⟨z, hz, rfl⟩, ?_⟩
        rw [mem_preimage, U.sec_proj hz]
        exact hzt
    rw [e]
    exact U.isOpen_image_proj (U.isClosed_newBoundary.isOpen_compl.inter ht) inter_subset_left

/-! ### Around a new boundary side -/

open IdealRealization

/-- Around a new boundary side, the inverse of the chart of the glued space around that side,
followed by the projection, is the face of the surface read in the coordinates adapted to the
side. -/
theorem proj_edgeChart_symm {f : F₁} {k : Fin 3} (hn : U.IsNewSide f k)
    (y : EuclideanHalfSpace 2) :
    U.proj ((edgeChart U.sideLeTwo f k).symm y) = lam.sideFace (U.face f) k y.1 := by
  change U.proj (edgeChartInv U.side f k y.1) = _
  rw [edgeChartInv_of_boundary hn.1, edgeShift_of_boundary hn.1, sub_zero, proj_mkOfPlane]
  rfl

/-- A point near a new boundary side is a point of the face of that side, near the side. -/
theorem exists_of_mem_edgeNhd {f : F₁} {k : Fin 3} (hn : U.IsNewSide f k)
    {z : IdealRealization U.side} (hz : z ∈ edgeNhd U.side (U.side f k)) :
    ∃ x : idealTriangle, NearSide x k ∧ IdealRealization.mk U.side f x = z := by
  obtain ⟨g, x, j, rfl, hj, he⟩ := hz
  have h := hn.1 (g, j) he
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨x, hj, rfl⟩

/-- The chart around a new boundary side, at a point of the face of that side near the side:
the coordinates adapted to the side. -/
theorem edgeChart_mk {f : F₁} {k : Fin 3} (hn : U.IsNewSide f k) {x : idealTriangle}
    (hx : NearSide x k) :
    (edgeChart U.sideLeTwo f k (IdealRealization.mk U.side f x)).1 = sideCoord k x := by
  rw [edgeChart_coe U.sideLeTwo f k ⟨f, x, k, rfl, hx, rfl⟩, edgeChartMap_mk,
    edgeChartFun_self hx, edgeShift_of_boundary hn.1, add_zero]

/-- Near a new boundary side and off the new boundary, the height of the chart around that side
is positive. -/
theorem edgeChart_pos {f : F₁} {k : Fin 3} (hn : U.IsNewSide f k)
    {z : IdealRealization U.side} (hz : z ∈ edgeNhd U.side (U.side f k))
    (hz' : z ∉ U.newBoundary) : 0 < (edgeChart U.sideLeTwo f k z).1 0 := by
  obtain ⟨x, hx, rfl⟩ := U.exists_of_mem_edgeNhd hn hz
  rw [U.edgeChart_mk hn hx, sideCoord_zero]
  refine lt_of_le_of_ne (idealTriangle_nonneg x.2 _) fun h0 => hz' ?_
  exact U.mk_mem_newBoundary_iff.2 ⟨k, hn, h0.symm⟩

/-- The target of the chart around a new boundary side consists of points of
`Surface.edgeRegion`. -/
theorem mem_edgeRegion_of_mem_target {f : F₁} {k : Fin 3} (hn : U.IsNewSide f k)
    {y : EuclideanHalfSpace 2} (hy : y ∈ (edgeChart U.sideLeTwo f k).target) :
    y.1 ∈ edgeRegion := by
  have h : y.1 - edgeShift U.side f k ∈ edgeRegion := hy
  rwa [edgeShift_of_boundary hn.1, sub_zero] at h

/-- A point of the new boundary lies near a new boundary side. -/
theorem exists_isNewSide_of_mem {z : IdealRealization U.side} (hz : z ∈ U.newBoundary) :
    ∃ f k, U.IsNewSide f k ∧ z ∈ edgeNhd U.side (U.side f k) := by
  obtain ⟨f, k, x, hn, hx, rfl⟩ := hz
  exact ⟨f, k, hn, f, x, k, rfl, nearSide_of_side x.2 hx, rfl⟩

end Ungluing

end IdealTriangulation

end Surface
