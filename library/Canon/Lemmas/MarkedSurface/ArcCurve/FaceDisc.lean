/-
The closed faces of an ideal triangulation of a compact surface without its marked points.
-/
import Canon.Lemmas.MarkedSurface.ArcCurve.TriangleDisc
import Canon.Lemmas.Surface.IdealRealization.VertexLimit
import Canon.Lemmas.Surface.IdealTriangulationBoundary

/-!
# The closed faces as images of the closed disc

Let a compact Hausdorff space `S` without a finite set `M` of marked points be cut into ideal
triangles.  The characteristic map of each face, read in the coordinates of the closed disc,
extends continuously to the corners, which go to marked points.

## Main definitions

* `MarkedSurface.discMap T f`: the map of the closed disc onto the closed face `f`.

## Main results

* `MarkedSurface.continuousOn_discMap`, `MarkedSurface.discMap_mem_iff`: continuity, and the
  preimages of the marked points.
* `MarkedSurface.discMap_sideArc_eq_iff`: the identifications off the corners.
* `MarkedSurface.isOpen_image_discMap`: the open faces are open.
-/

open Set Metric Topology Filter Surface Surface.TriangleDisc
open scoped Manifold

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S] {M : Set S}
  {F E : Type*} (T : Surface.IdealTriangulation {x : S // x ∉ M} F E)

omit [CompactSpace S] in
/-- The glued triangles form an open part of the surface. -/
theorem isOpenEmbedding_val_toHomeomorph (hM : M.Finite) :
    IsOpenEmbedding fun z => (T.toHomeomorph z).1 :=
  IsOpenEmbedding.comp hM.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal
    T.toHomeomorph.isOpenEmbedding

omit [CompactSpace S] [T2Space S] in
/-- The glued triangles fill the complement of the marked points. -/
theorem range_val_toHomeomorph : range (fun z => (T.toHomeomorph z).1) = Mᶜ := by
  ext x
  exact ⟨by rintro ⟨z, rfl⟩; exact (T.toHomeomorph z).2,
    fun hx => ⟨T.toHomeomorph.symm ⟨x, hx⟩, by simp⟩⟩

/-- The marked point at the corner `i` of the face `f`: the limit of the characteristic map. -/
noncomputable def cornerPoint (f : F) (i : Fin 3) : S :=
  haveI : Nonempty S :=
    ⟨(T.faceMap f ⟨sideAt i (1 / 2), sideAt_mem i one_half_pos one_half_lt_one⟩).1⟩
  limUnder (comap (fun x : idealTriangle => (x : Fin 3 → ℝ) i) (𝓝 1))
    fun x => (T.faceMap f x).1

/-- The point at a corner is the limit of that corner in the compactification. -/
theorem cornerPoint_eq_cornerLimit (hM : M.Finite) (f : F) (i : Fin 3) :
    cornerPoint T f i = IdealRealization.cornerLimit hM (isOpenEmbedding_val_toHomeomorph T hM)
      (range_val_toHomeomorph T) (f, i) := by
  have := neBot_comap_apply_idealTriangle i
  exact (IdealRealization.tendsto_cornerLimit hM (isOpenEmbedding_val_toHomeomorph T hM)
    (range_val_toHomeomorph T) (f, i)).limUnder_eq

/-- The point at a corner is marked. -/
theorem cornerPoint_mem (hM : M.Finite) (f : F) (i : Fin 3) : cornerPoint T f i ∈ M := by
  rw [cornerPoint_eq_cornerLimit T hM]
  exact IdealRealization.cornerLimit_mem hM (isOpenEmbedding_val_toHomeomorph T hM)
    (range_val_toHomeomorph T) (f, i)

/-- The points of a face near its corner converge to the point at the corner. -/
theorem tendsto_cornerPoint (hM : M.Finite) (f : F) (i : Fin 3) :
    Tendsto (fun x => (T.faceMap f x).1)
      (comap (fun x : idealTriangle => (x : Fin 3 → ℝ) i) (𝓝 1)) (𝓝 (cornerPoint T f i)) := by
  rw [cornerPoint_eq_cornerLimit T hM]
  exact IdealRealization.tendsto_cornerLimit hM (isOpenEmbedding_val_toHomeomorph T hM)
    (range_val_toHomeomorph T) (f, i)

/-- Glued sides have crosswise the same ends. -/
theorem cornerPoint_eq_of_side_eq (hM : M.Finite) {f g : F} {k l : Fin 3} (hne : (f, k) ≠ (g, l))
    (hside : T.side f k = T.side g l) : cornerPoint T f k = cornerPoint T g (l + 1) := by
  rw [cornerPoint_eq_cornerLimit T hM, cornerPoint_eq_cornerLimit T hM]
  exact IdealRealization.cornerLimit_eq_of_side_eq hM (isOpenEmbedding_val_toHomeomorph T hM)
    (range_val_toHomeomorph T) hne hside

open Classical in
/-- The map of the closed disc onto the closed face `f`: the characteristic map off the corners,
the marked limit points at the corners. -/
noncomputable def discMap (f : F) (z : ℂ) : S :=
  if h : coord z ∈ idealTriangle then (T.faceMap f ⟨coord z, h⟩).1
  else cornerPoint T f (if coord z 1 = 1 then 1 else if coord z 2 = 1 then 2 else 0)

variable {T}

omit [CompactSpace S] [T2Space S] in
/-- Off the corners the map is the characteristic map. -/
theorem discMap_eq {f : F} {z : ℂ} (h : coord z ∈ idealTriangle) :
    discMap T f z = (T.faceMap f ⟨coord z, h⟩).1 :=
  dif_pos h

omit [CompactSpace S] [T2Space S] in
/-- The map sends a corner to the marked point there. -/
theorem discMap_corner (f : F) (i : Fin 3) : discMap T f (corner i) = cornerPoint T f i := by
  have h : coord (corner i) ∉ idealTriangle := fun h => h.2 i (by rw [coord_corner, if_pos rfl])
  rw [discMap, dif_neg h]
  congr 1
  fin_cases i <;> simp [coord_corner]

/-- A point of the closed disc goes to a marked point exactly when it is a corner. -/
theorem discMap_mem_iff (hM : M.Finite) {f : F} {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    discMap T f z ∈ M ↔ z ∈ range corner := by
  constructor
  · intro h
    by_contra hne
    rw [discMap_eq (coord_mem_idealTriangle hz hne)] at h
    exact (T.faceMap f _).2 h
  · rintro ⟨i, rfl⟩
    rw [discMap_corner]
    exact cornerPoint_mem T hM f i

/-- The map of a closed face is continuous. -/
theorem continuousOn_discMap (hM : M.Finite) (f : F) :
    ContinuousOn (discMap T f) (closedBall (0 : ℂ) 1) := by
  have hfin : (range corner).Finite := finite_range corner
  have hpunct : ContinuousOn (discMap T f) (closedBall (0 : ℂ) 1 \ range corner) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous fun z : (closedBall (0 : ℂ) 1 \ range corner : Set ℂ) =>
        (T.faceMap f ⟨coord z, coord_mem_idealTriangle z.2.1 z.2.2⟩).1 :=
      continuous_subtype_val.comp ((T.continuous_faceMap f).comp
        ((continuous_coord.comp continuous_subtype_val).subtype_mk _))
    exact hc.congr fun z => (discMap_eq (coord_mem_idealTriangle z.2.1 z.2.2)).symm
  intro z hz
  by_cases hzc : z ∈ range corner
  · obtain ⟨i, rfl⟩ := hzc
    have hV : (range corner \ {corner i})ᶜ ∈ 𝓝 (corner i) :=
      hfin.sdiff.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
    show Tendsto (discMap T f) (𝓝[closedBall 0 1] corner i) (𝓝 (discMap T f (corner i)))
    rw [discMap_corner]
    intro W hW
    obtain ⟨U, hU, hUW⟩ := mem_comap.1 (tendsto_cornerPoint T hM f i hW)
    have hU' : (fun w => coord w i) ⁻¹' U ∈ 𝓝 (corner i) :=
      ((continuous_apply i).comp continuous_coord).continuousAt.preimage_mem_nhds
        (by simpa [coord_corner] using hU)
    refine mem_nhdsWithin_iff_exists_mem_nhds_inter.2 ⟨_, inter_mem hV hU', ?_⟩
    rintro w ⟨⟨hwV, hwU⟩, hw⟩
    show discMap T f w ∈ W
    by_cases hwc : w ∈ range corner
    · have : w = corner i := by
        by_contra h
        exact hwV ⟨hwc, h⟩
      rw [this, discMap_corner]
      exact mem_of_mem_nhds hW
    · rw [discMap_eq (coord_mem_idealTriangle hw hwc)]
      exact hUW hwU
  · have hmem : closedBall (0 : ℂ) 1 \ range corner ∈ 𝓝[closedBall 0 1] z :=
      inter_mem_nhdsWithin _ (hfin.isClosed.isOpen_compl.mem_nhds hzc)
    exact (hpunct z ⟨hz, hzc⟩).mono_of_mem_nhdsWithin hmem

/-- The open disc goes onto the open face, where the map is injective for all faces at once. -/
theorem eq_of_discMap_eq_of_mem_ball (hM : M.Finite) {f g : F} {z w : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hw : w ∈ closedBall (0 : ℂ) 1) (h : discMap T f z = discMap T g w) : f = g ∧ z = w := by
  have hzc : z ∉ range corner := by
    rintro ⟨i, rfl⟩
    rw [mem_ball_zero_iff, norm_corner] at hz
    exact lt_irrefl _ hz
  have hwc : w ∉ range corner := fun hwc =>
    hzc ((discMap_mem_iff hM (ball_subset_closedBall hz)).1 (h ▸ (discMap_mem_iff hM hw).2 hwc))
  rw [discMap_eq (coord_mem_idealTriangle (ball_subset_closedBall hz) hzc),
    discMap_eq (coord_mem_idealTriangle hw hwc)] at h
  obtain ⟨hfg, hx⟩ := T.eq_of_faceMap_eq_of_pos (forall_coord_pos_iff.2 hz) (Subtype.ext h)
  exact ⟨hfg, coord_injective (congrArg Subtype.val hx)⟩

omit [CompactSpace S] [T2Space S] in
/-- The image of a side in the surface. -/
theorem discMap_sideArc (f : F) (k : Fin 3) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    discMap T f (sideArc k t) = (T.faceMap f ⟨sideAt k t, sideAt_mem k h0 h1⟩).1 := by
  rw [discMap_eq (by rw [coord_sideArc]; exact sideAt_mem k h0 h1)]
  congr 2
  exact Subtype.ext (coord_sideArc k t)

omit [CompactSpace S] [T2Space S] in
/-- Two points of open sides have the same image exactly when they are the same point or are
glued. -/
theorem discMap_sideArc_eq_iff {f g : F} {k l : Fin 3} {t s : ℝ} (h0 : 0 < t) (h1 : t < 1)
    (h0' : 0 < s) (h1' : s < 1) :
    discMap T f (sideArc k t) = discMap T g (sideArc l s) ↔
      ((f, k) = (g, l) ∧ t = s) ∨ ((f, k) ≠ (g, l) ∧ T.side f k = T.side g l ∧ s = 1 - t) := by
  rw [discMap_sideArc f k h0 h1, discMap_sideArc g l h0' h1', Subtype.val_inj,
    T.faceMap_eq_faceMap_iff]
  constructor
  · rintro (⟨rfl, hx⟩ | ⟨k', l', hne, hs, hk, hl, e1, e2⟩)
    · have hc : sideArc k t = sideArc l s :=
        congrArg point (congrArg Subtype.val hx)
      obtain ⟨rfl, rfl⟩ := sideArc_eq_sideArc h0 h1 hc
      exact Or.inl ⟨rfl, rfl⟩
    · have hk' : k' = k := by
        by_contra hne'
        have : ¬ (k' + 2 = k + 2) := fun e => hne' (add_right_cancel e)
        simp only [sideAt, if_neg this] at hk
        split_ifs at hk <;> linarith
      have hl' : l' = l := by
        by_contra hne'
        have : ¬ (l' + 2 = l + 2) := fun e => hne' (add_right_cancel e)
        simp only [sideAt, if_neg this] at hl
        split_ifs at hl <;> linarith
      subst hk' hl'
      refine Or.inr ⟨hne, hs, ?_⟩
      simp only [sideAt_self, sideAt_add_one] at e1
      linarith
  · rintro (⟨h, rfl⟩ | ⟨hne, hs, rfl⟩)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨k, l, hne, hs, sideAt_add_two k t, sideAt_add_two l _,
        by simp [sideAt_self, sideAt_add_one], by simp [sideAt_self, sideAt_add_one]⟩

omit [CompactSpace S] [T2Space S] in
/-- A point of an open side lies in the arc of its edge. -/
theorem discMap_sideArc_mem_edgeSet (f : F) (k : Fin 3) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    discMap T f (sideArc k t) ∈ Subtype.val '' T.edgeSet (T.side f k) := by
  rw [discMap_sideArc f k h0 h1]
  exact mem_image_of_mem _ (T.faceMap_mem_edgeSet (sideAt_add_two k t))

omit [CompactSpace S] [T2Space S] in
/-- Every point off the marked points is the image of a point of a closed disc. -/
theorem exists_discMap_eq {x : S} (hx : x ∉ M) :
    ∃ (f : F) (z : ℂ), z ∈ closedBall (0 : ℂ) 1 ∧ z ∉ range corner ∧ discMap T f z = x := by
  obtain ⟨f, y, hy⟩ := T.exists_faceMap_eq ⟨x, hx⟩
  have hs : (y : Fin 3 → ℝ) 0 + (y : Fin 3 → ℝ) 1 + (y : Fin 3 → ℝ) 2 = 1 := by
    rw [← Fin.sum_univ_three]
    exact y.2.1.2
  refine ⟨f, point y, (point_mem y.2).1, (point_mem y.2).2, ?_⟩
  rw [discMap_eq (by rw [coord_point hs]; exact y.2)]
  have : (⟨coord (point y), by rw [coord_point hs]; exact y.2⟩ : idealTriangle) = y :=
    Subtype.ext (coord_point hs)
  rw [this, hy]

omit [CompactSpace S] in
/-- An open face is open in the surface. -/
theorem isOpen_image_discMap (hM : M.Finite) (f : F) {U : Set ℂ} (hU : IsOpen U)
    (hUb : U ⊆ ball (0 : ℂ) 1) :
    IsOpen (discMap T f '' U) := by
  have hpos : ∀ z ∈ U, coord z ∈ idealTriangle := fun z hz =>
    coord_mem_idealTriangle (ball_subset_closedBall (hUb hz)) fun ⟨i, hi⟩ => by
      have := mem_ball_zero_iff.1 (hUb hz)
      rw [← hi, norm_corner] at this
      exact lt_irrefl _ this
  have himg : discMap T f '' U = Subtype.val '' (T.faceMap f '' {x | point x.1 ∈ U}) := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨T.faceMap f ⟨coord z, hpos z hz⟩, ⟨_, ?_, rfl⟩, (discMap_eq (hpos z hz)).symm⟩
      show point (coord z) ∈ U
      rwa [coord_injective (coord_point (coord_sum z))]
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      have hs : (y : Fin 3 → ℝ) 0 + (y : Fin 3 → ℝ) 1 + (y : Fin 3 → ℝ) 2 = 1 := by
        rw [← Fin.sum_univ_three]
        exact y.2.1.2
      refine ⟨point y, hy, ?_⟩
      rw [discMap_eq (by rw [coord_point hs]; exact y.2)]
      exact congrArg (fun u => (T.faceMap f u).1) (Subtype.ext (coord_point hs))
  rw [himg]
  refine hM.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal.isOpenMap _ ?_
  rw [T.isOpen_iff_faceMap]
  intro g
  have key : T.faceMap g ⁻¹' (T.faceMap f '' {x | point x.1 ∈ U}) =
      {y | g = f ∧ point y.1 ∈ U} := by
    ext y
    constructor
    · rintro ⟨x, hx, hxy⟩
      have hs : (x : Fin 3 → ℝ) 0 + (x : Fin 3 → ℝ) 1 + (x : Fin 3 → ℝ) 2 = 1 := by
        rw [← Fin.sum_univ_three]
        exact x.2.1.2
      have hp := forall_coord_pos_iff.2 (hUb hx)
      rw [coord_point hs] at hp
      obtain ⟨rfl, rfl⟩ := T.eq_of_faceMap_eq_of_pos hp hxy
      exact ⟨rfl, hx⟩
    · rintro ⟨rfl, hy⟩
      exact ⟨y, hy, rfl⟩
  change IsOpen (T.faceMap g ⁻¹' (T.faceMap f '' {x | point x.1 ∈ U}))
  rw [key]
  by_cases hgf : g = f
  · simp only [hgf, true_and]
    exact hU.preimage (continuous_point.comp continuous_subtype_val)
  · simp [hgf]

omit [CompactSpace S] in
/-- A point of an open side lies on the boundary of the surface exactly when the side is glued to
no other side. -/
theorem discMap_sideArc_mem_boundary_iff [ChartedSpace (EuclideanHalfSpace 2) S] (hM : M.Finite)
    (f : F)
    (k : Fin 3) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    discMap T f (sideArc k t) ∈ (𝓡∂ 2).boundary S ↔ T.IsBoundaryEdge (T.side f k) := by
  rw [discMap_sideArc f k h0 h1]
  let U : TopologicalSpace.Opens S := ⟨Mᶜ, hM.isClosed.isOpen_compl⟩
  refine (Surface.IdealTriangulation.coe_mem_boundary_iff (U := U) T _).trans ⟨?_, fun h =>
    ⟨_, h, T.faceMap_mem_edgeSet (sideAt_add_two k t)⟩⟩
  rintro ⟨e, he, hx⟩
  by_contra hne
  have hee : e ≠ T.side f k := fun h => hne (h ▸ he)
  exact disjoint_left.1 (T.edgeSet_disjoint hee) hx
    (T.faceMap_mem_edgeSet (sideAt_add_two k t))

end MarkedSurface
