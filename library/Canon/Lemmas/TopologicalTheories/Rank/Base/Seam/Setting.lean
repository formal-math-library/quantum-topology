/-
The two pieces of the glued four-manifold, their seam and the supports of seam classes.
-/
import Canon.Lemmas.Knot.HalfSolvable.Slice.Pieces
import Canon.Lemmas.Knot.HalfSolvable.Slice.SeamRim
import Canon.Lemmas.ChainFactorization.Gluing.GluedManifold
import Canon.Lemmas.Knot.TubeBoundary
import Canon.Lemmas.Knot.Solvable.CapSurgery

/-!
# The seam of `B⁴ ∪ (H × S¹)`

A band `β` of the cut standard surface in the exterior of a knot glues the four-ball to the product
of the standard solid with the circle.  A closed subset of the product which meets its boundary
only inside the open seam has a compact image in the sphere, and with the cone over that image and
the half ball it is a closed subset of the interior of the glued space.

## Main definitions and results

* `FarTopology.Rank.Base.IsSeamGlued β j j₂`: the space is glued from the pieces along the band.
* `FarTopology.Rank.Base.IsAdmissible Z`, `seamImage β Z`, `support β j j₂ Z`.
* `FarTopology.Rank.Base.exists_collapseMap`: a map to the circle off the band.
* `FarTopology.Rank.Base.IsSeamGlued.disjoint_boundary_support`.
-/

open Set Metric Topology BlobComplex
open scoped Manifold

noncomputable section

namespace FarTopology.Rank.Base

open Knot.CappedTube (Sphere₃)
open Knot.SliceBoundary (arcPoint)
open Surface (StandardCut.carrier StandardCut.level)
open Knot.HalfSolvable

/-- The four-ball. -/
abbrev Ball₄ : Set (EuclideanSpace ℝ (Fin 4)) := closedBall 0 1

/-- The sphere in the ball. -/
def ballPoint : C(Sphere₃, Ball₄) :=
  ⟨fun x => ⟨x.1, sphere_subset_closedBall x.2⟩, by fun_prop⟩

/-- The ball without its centre. -/
def punctured : Set Ball₄ := {b | (b : EuclideanSpace ℝ (Fin 4)) ≠ 0}

/-- The direction of a point off the centre. -/
def direction : C(punctured, Sphere₃) :=
  ⟨fun b => ⟨‖(b.1 : EuclideanSpace ℝ (Fin 4))‖⁻¹ • (b.1 : EuclideanSpace ℝ (Fin 4)),
      mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm b.2)⟩,
    Continuous.subtype_mk (((continuous_subtype_val.comp continuous_subtype_val).norm.inv₀
      fun b => norm_ne_zero_iff.2 b.2).smul
        (continuous_subtype_val.comp continuous_subtype_val)) _⟩

/-- The points of norm greater than one half over a set of directions. -/
def coneOver (T : Set Sphere₃) : Set Ball₄ :=
  Subtype.val '' {b : punctured | 1 / 2 < ‖(b.1 : EuclideanSpace ℝ (Fin 4))‖ ∧ direction b ∈ T}

/-- The punctured ball is open. -/
theorem isOpen_punctured : IsOpen punctured :=
  isOpen_ne.preimage continuous_subtype_val

/-- The cone over an open set of directions is open. -/
theorem isOpen_coneOver {T : Set Sphere₃} (hT : IsOpen T) : IsOpen (coneOver T) :=
  isOpen_punctured.isOpenMap_subtype_val _
    ((isOpen_lt continuous_const (continuous_subtype_val.comp continuous_subtype_val).norm).inter
      (hT.preimage direction.continuous))

/-- A cone leaves out the centre. -/
theorem coneOver_subset_punctured {T : Set Sphere₃} : coneOver T ⊆ punctured := by
  rintro _ ⟨b, -, rfl⟩
  exact b.2

/-- The direction of a point of a cone is in its base. -/
theorem direction_mem_of_mem_coneOver {T : Set Sphere₃} {b : Ball₄} (h : b ∈ coneOver T) :
    direction ⟨b, coneOver_subset_punctured h⟩ ∈ T := by
  obtain ⟨b, hb, rfl⟩ := h
  exact hb.2

/-- A point of norm greater than one half with its direction in `T` is in the cone. -/
theorem mem_coneOver {T : Set Sphere₃} (b : punctured)
    (hn : 1 / 2 < ‖(b.1 : EuclideanSpace ℝ (Fin 4))‖) (hd : direction b ∈ T) :
    b.1 ∈ coneOver T :=
  ⟨b, ⟨hn, hd⟩, rfl⟩

/-- A point of the sphere is not the centre of the ball. -/
theorem ballPoint_mem_punctured (x : Sphere₃) : ballPoint x ∈ punctured :=
  ne_zero_of_mem_unit_sphere x

/-- A point of the sphere has norm one in the ball. -/
theorem norm_ballPoint (x : Sphere₃) : ‖(ballPoint x : EuclideanSpace ℝ (Fin 4))‖ = 1 :=
  mem_sphere_zero_iff_norm.1 x.2

/-- A point of the sphere is its own direction. -/
@[simp]
theorem direction_ballPoint (x : Sphere₃) :
    direction ⟨ballPoint x, ballPoint_mem_punctured x⟩ = x :=
  Subtype.ext (by
    show ‖(ballPoint x : EuclideanSpace ℝ (Fin 4))‖⁻¹ • (ballPoint x : EuclideanSpace ℝ (Fin 4))
      = x.1
    rw [norm_ballPoint, inv_one, one_smul]
    rfl)

/-- The cone over `T` meets the sphere in `T`. -/
theorem ballPoint_mem_coneOver_iff {T : Set Sphere₃} {x : Sphere₃} :
    ballPoint x ∈ coneOver T ↔ x ∈ T := by
  refine ⟨fun h => ?_, fun h => mem_coneOver ⟨_, ballPoint_mem_punctured x⟩ ?_ ?_⟩
  · have := direction_mem_of_mem_coneOver h
    rwa [direction_ballPoint] at this
  · rw [norm_ballPoint]
    norm_num
  · rwa [direction_ballPoint]

variable {L : Knot.Link (𝓡 3) Sphere₃ 1} {T : Knot.Tube L} {g : ℕ}
  {β : C(StandardCut.carrier g × ℝ, T.exterior)}

/-- A band as a map to the sphere. -/
def bandSphere (β : C(StandardCut.carrier g × ℝ, T.exterior)) :
    C(StandardCut.carrier g × ℝ, Sphere₃) :=
  ⟨fun q => (β q).1, continuous_subtype_val.comp β.continuous⟩

/-- The band in the solid times the circle. -/
def bandSolid (g : ℕ) :
    C(StandardCut.carrier g × ℝ, Manifold3.smoothHandlebody g × Circle) :=
  ⟨fun q => (⟨q.1.1, Surface.StandardSolid.standard_subset_solid g q.1.2.1⟩, arcPoint q.2),
    ((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk
      (Knot.SliceBoundary.continuous_arcPoint.comp continuous_snd)⟩

/-- The open seam. -/
def seamInterior (g : ℕ) : Set (StandardCut.carrier g × ℝ) :=
  {q | (q.1 : EuclideanSpace ℝ (Fin 3)) 0 < StandardCut.level g ∧ q.2 ∈ Ioo (-1 : ℝ) 1}

/-- A closed subset of the solid times the circle that meets the boundary only in the open
seam. -/
def IsAdmissible (Z : Set (Manifold3.smoothHandlebody g × Circle)) : Prop :=
  IsClosed Z ∧ ∀ y ∈ Z, (y.1 : EuclideanSpace ℝ (Fin 3)) ∈ Surface.standard g →
    y ∈ bandSolid g '' seamInterior g

/-- The image in the sphere of the points of a set in the open seam. -/
def seamImage (β : C(StandardCut.carrier g × ℝ, T.exterior))
    (Z : Set (Manifold3.smoothHandlebody g × Circle)) : Set Sphere₃ :=
  bandSphere β '' (seamInterior g ∩ bandSolid g ⁻¹' Z)

/-- The band in the solid times the circle is injective. -/
theorem injective_bandSolid : Function.Injective (bandSolid g) := fun _ _ h =>
  Prod.ext (Subtype.ext (congrArg
    (fun a : Manifold3.smoothHandlebody g => (a : EuclideanSpace ℝ (Fin 3))) (Prod.ext_iff.1 h).1))
    (Knot.SliceBoundary.isOpenEmbedding_arcPoint.injective (Prod.ext_iff.1 h).2)

/-- An open band embeds in the sphere. -/
theorem isEmbedding_bandSphere (hβ : IsOpenEmbedding β) : IsEmbedding (bandSphere β) :=
  IsEmbedding.subtypeVal.comp hβ.isEmbedding

/-- The open seam is open. -/
theorem isOpen_seamInterior : IsOpen (seamInterior g) :=
  (isOpen_lt (((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val).comp continuous_fst)
    continuous_const).inter (isOpen_Ioo.preimage continuous_snd)

/-- An admissible set meets the band only in the open seam. -/
theorem IsAdmissible.mem_seamInterior {Z : Set (Manifold3.smoothHandlebody g × Circle)}
    (hZ : IsAdmissible Z) {q : StandardCut.carrier g × ℝ} (hq : bandSolid g q ∈ Z) :
    q ∈ seamInterior g := by
  obtain ⟨q', hq', h⟩ := hZ.2 _ hq q.1.2.1
  exact injective_bandSolid h ▸ hq'

/-- The seam image of an admissible set is closed. -/
theorem isClosed_seamImage {Z : Set (Manifold3.smoothHandlebody g × Circle)}
    (hZ : IsAdmissible Z) :
    IsClosed (seamImage β Z) := by
  have := (Surface.StandardCut.isOfType_carrier g).compactSpace
  have h : seamInterior g ∩ bandSolid g ⁻¹' Z =
      (univ ×ˢ Icc (-1 : ℝ) 1) ∩ bandSolid g ⁻¹' Z := Set.ext fun q =>
    ⟨fun hq => ⟨⟨mem_univ _, Ioo_subset_Icc_self hq.1.2⟩, hq.2⟩,
      fun hq => ⟨hZ.mem_seamInterior hq.2, hq.2⟩⟩
  rw [seamImage, h]
  exact (((isCompact_univ.prod isCompact_Icc).inter_right
    (hZ.1.preimage (bandSolid g).continuous)).image (bandSphere β).continuous).isClosed

/-- Disjoint sets have disjoint seam images. -/
theorem disjoint_seamImage (hβ : IsOpenEmbedding β)
    {Z Z' : Set (Manifold3.smoothHandlebody g × Circle)} (h : Disjoint Z Z') :
    Disjoint (seamImage β Z) (seamImage β Z') :=
  (disjoint_image_iff (isEmbedding_bandSphere hβ).injective).2
    ((h.preimage _).mono inter_subset_right inter_subset_right)

/-- The space `W` is glued from the ball and the solid times the circle along the band. -/
structure IsSeamGlued {W : Type} [TopologicalSpace W]
    (β : C(StandardCut.carrier g × ℝ, T.exterior)) (j : C(Ball₄, W))
    (j₂ : C(Manifold3.smoothHandlebody g × Circle, W)) : Prop where
  isOpenEmbedding_band : IsOpenEmbedding β
  exists_rim : ∃ r : TopManifold.boundary 2 (StandardCut.carrier g) ≃ₜ Circle,
    ∀ z s, β (z.1, s) = T.framingTorus (r z, arcPoint s)
  mem_boundary_of_mem_torus : ∀ q, β q ∈ range T.framingTorus →
    q.1 ∈ TopManifold.boundary 2 (StandardCut.carrier g)
  isClosedEmbedding_ball : IsClosedEmbedding j
  isClosedEmbedding_solid : IsClosedEmbedding j₂
  union_range : range j ∪ range j₂ = univ
  seam : ∀ q, q.2 ∈ Icc (-1 : ℝ) 1 → j (ballPoint (bandSphere β q)) = j₂ (bandSolid g q)
  meet : ∀ a b, j a = j₂ b → ∃ q, q.2 ∈ Icc (-1 : ℝ) 1 ∧
    a = ballPoint (bandSphere β q) ∧ b = bandSolid g q

/-- The gluing in the form in which the model gives it. -/
theorem IsSeamGlued.of_model {W : Type} [TopologicalSpace W] {j : C(Ball₄, W)}
    {j₂ : C(Manifold3.smoothHandlebody g × Circle, W)} (hβ : IsOpenEmbedding β)
    (r : TopManifold.boundary 2 (StandardCut.carrier g) ≃ₜ Circle)
    (hrim : ∀ z s, β (z.1, s) = T.framingTorus (r z, arcPoint s))
    (htor : ∀ q, β q ∈ range T.framingTorus →
      q.1 ∈ TopManifold.boundary 2 (StandardCut.carrier g))
    (hj : IsClosedEmbedding j ∧ IsClosedEmbedding j₂ ∧ range j ∪ range j₂ = univ)
    (hglue : ∀ (x : StandardCut.carrier g) (s : Icc (-1 : ℝ) 1),
      j ⟨(β (x, s)).1.1, sphere_subset_closedBall (β (x, s)).1.2⟩ =
        j₂ (⟨x.1, Surface.StandardSolid.standard_subset_solid g x.2.1⟩, arcPoint s))
    (hmeet : ∀ a b, j a = j₂ b → ∃ (x : StandardCut.carrier g) (s : Icc (-1 : ℝ) 1),
      (a : EuclideanSpace ℝ (Fin 4)) = (β (x, s)).1.1 ∧
        (b.1 : EuclideanSpace ℝ (Fin 3)) = x.1 ∧ b.2 = arcPoint s) :
    IsSeamGlued β j j₂ where
  isOpenEmbedding_band := hβ
  exists_rim := ⟨r, hrim⟩
  mem_boundary_of_mem_torus := htor
  isClosedEmbedding_ball := hj.1
  isClosedEmbedding_solid := hj.2.1
  union_range := hj.2.2
  seam q hq := hglue q.1 ⟨q.2, hq⟩
  meet a b h := by
    obtain ⟨x, s, ha, hb, hc⟩ := hmeet a b h
    exact ⟨(x, s), s.2, Subtype.ext ha, Prod.ext (Subtype.ext hb) hc⟩

variable {W : Type} [TopologicalSpace W] {j : C(Ball₄, W)}
  {j₂ : C(Manifold3.smoothHandlebody g × Circle, W)}
  {Z Z' : Set (Manifold3.smoothHandlebody g × Circle)}

/-- **The collapse to the circle**: a self-map of the circle that is constant on the arc of the
seam extends over the glued space, constant on the ball. -/
theorem exists_collapseMap (h : IsSeamGlued β j j₂) (q : C(Circle, Circle))
    (hq : ∀ s ∈ Icc (-1 : ℝ) 1, q (arcPoint s) = 1) :
    ∃ p : C(W, Circle), (∀ b, p (j b) = 1) ∧ ∀ y, p (j₂ y) = q y.2 := by
  set p : W → Circle := Function.extend j₂ (fun y => q y.2) (fun _ => 1)
  have h₂ : ∀ y, p (j₂ y) = q y.2 := fun y =>
    h.isClosedEmbedding_solid.injective.extend_apply _ _ y
  have h₁ : ∀ b, p (j b) = 1 := fun b => by
    by_cases hb : ∃ y, j₂ y = j b
    · obtain ⟨y, hy⟩ := hb
      obtain ⟨x, hx, -, rfl⟩ := h.meet b y hy.symm
      rw [← hy, h₂]
      exact hq _ hx
    · exact Function.extend_apply' _ _ _ hb
  refine ⟨⟨p, continuousOn_univ.1 ?_⟩, h₁, h₂⟩
  rw [← h.union_range]
  refine ContinuousOn.union_of_isClosed ?_ ?_ h.isClosedEmbedding_ball.isClosed_range
    h.isClosedEmbedding_solid.isClosed_range
  · exact continuousOn_const.congr fun x ⟨b, hb⟩ => hb ▸ h₁ b
  · rw [← image_univ]
    exact h.isClosedEmbedding_solid.isEmbedding.isInducing.continuousOn_image_iff.2
      ((q.continuous.comp continuous_snd).continuousOn.congr fun y _ => h₂ y)

/-- The band sends the open seam onto an open subset of the sphere. -/
theorem IsSeamGlued.isOpen_image_seamInterior (h : IsSeamGlued β j j₂) :
    IsOpen (bandSphere β '' seamInterior g) := by
  obtain ⟨U, hU, hUe⟩ := isOpen_induced_iff.1 (h.isOpenEmbedding_band.isOpenMap _
    (isOpen_seamInterior (g := g)))
  have hT : bandSphere β '' seamInterior g = U ∩ T.closedTubeᶜ := by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      refine ⟨hUe.symm.subset (mem_image_of_mem β hq), fun hx => ?_⟩
      rw [T.closedTube_eq] at hx
      rcases hx with hx | hx
      · exact (β q).2 hx
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
        rw [Subsingleton.elim i 0] at hi
        have hr : β q ∈ range T.framingTorus := by
          rw [T.range_framingTorus]
          exact hi
        exact hq.1.ne (mem_boundary_cutCarrier.1 (h.mem_boundary_of_mem_torus q hr))
    · rintro ⟨hx, hxc⟩
      rw [T.closedTube_eq] at hxc
      have hxe : x ∈ T.exterior := fun hx' => hxc (Or.inl hx')
      obtain ⟨q, hq, hqx⟩ := hUe.subset (show (⟨x, hxe⟩ : T.exterior) ∈ Subtype.val ⁻¹' U from hx)
      exact ⟨q, hq, congrArg Subtype.val hqx⟩
  rw [hT]
  exact hU.inter T.isClosed_closedTube.isOpen_compl

/-- The interior points of the two pieces and of the seam are interior points of the glued
space. -/
theorem IsSeamGlued.notMem_boundary [T2Space W] [CompactSpace W] (h : IsSeamGlued β j j₂) :
    (∀ b : Ball₄, ‖(b : EuclideanSpace ℝ (Fin 4))‖ < 1 → j b ∉ TopManifold.boundary 4 W) ∧
      (∀ y, (y.1 : EuclideanSpace ℝ (Fin 3)) ∉ Surface.standard g →
        j₂ y ∉ TopManifold.boundary 4 W) ∧
      ∀ q ∈ seamInterior g, j₂ (bandSolid g q) ∉ TopManifold.boundary 4 W := by
  obtain ⟨r, hrim⟩ := h.exists_rim
  obtain ⟨p, hp⟩ := exists_ballPart β h.isOpenEmbedding_band r hrim h.mem_boundary_of_mem_torus
    (Surface.StandardCut.isOfType_carrier g).isTopologicalManifold
  obtain ⟨p', hp'⟩ := exists_solidPart g
  have : CompactSpace (solidPiece g) := (solidPiece g).compactSpace
  have : CompactSpace ballPiece := ballPiece.compactSpace
  have ha := p.isClosedEmbedding_inclVal
  have hb := p'.isClosedEmbedding_inclVal
  have key : ∀ z : seamPiece g, j (p.inclVal z) = j₂ (p'.inclVal z) := fun z => by
    show j (p.incl z).1 = j₂ (p'.incl z).1
    rw [hp, hp']
    exact h.seam (z.1, z.2) z.2.2
  set F : p.GlueSpace p' → W := GluedSpace.desc j j₂ key
  have hFc : Continuous F := GluedSpace.continuous_desc key j.continuous j₂.continuous
  have hFs : Function.Surjective F := fun x => by
    rcases h.union_range.symm.subset (mem_univ x) with ⟨b, rfl⟩ | ⟨y, rfl⟩
    · exact ⟨GluedSpace.inl _ _ b, rfl⟩
    · exact ⟨GluedSpace.inr _ _ y, rfl⟩
  have hFi : Function.Injective F := GluedSpace.desc_injective key
    h.isClosedEmbedding_ball.injective h.isClosedEmbedding_solid.injective fun a b hab => by
      obtain ⟨q, hq, rfl, rfl⟩ := h.meet a b hab
      refine ⟨(q.1, ⟨q.2, hq⟩), ?_, ?_⟩
      · show _ = (p.incl _).1
        rw [hp]
        rfl
      · show _ = (p'.incl _).1
        rw [hp']
        rfl
  let e : p.GlueSpace p' ≃ₜ W := hFc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F ⟨hFi, hFs⟩)
  have hbd : ∀ x, F x ∈ TopManifold.boundary 4 W → x ∈ p.restsImage p' := fun x hx =>
    (p.isGoodPoint p' x).2.1 ((TopManifold.mem_boundary_iff_of_isOpenEmbedding
      e.isOpenEmbedding x).1 hx)
  refine ⟨fun b hb1 hx => ?_, fun y hy hx => ?_, fun q hq hx => ?_⟩
  · rcases hbd (GluedSpace.inl _ _ b) hx with ⟨a, ha'⟩ | ⟨a, ha'⟩
    · have h1 := mem_boundarySet_ballPiece.1 (p.restIncl a).2
      rw [GluedSpace.inl_injective ha.injective hb.injective ha'] at h1
      exact hb1.ne h1
    · obtain ⟨z, hz, -⟩ := (GluedSpace.inl_eq_inr_iff ha.injective hb.injective).1 ha'.symm
      exact hb1.ne (hz ▸ mem_boundarySet_ballPiece.1 (p.incl z).2)
  · rcases hbd (GluedSpace.inr _ _ y) hx with ⟨a, ha'⟩ | ⟨a, ha'⟩
    · obtain ⟨z, -, hz⟩ := (GluedSpace.inl_eq_inr_iff ha.injective hb.injective).1 ha'
      exact hy (hz ▸ mem_boundarySet_solidPiece.1 (p'.incl z).2)
    · have h1 := mem_boundarySet_solidPiece.1 (p'.restIncl a).2
      rw [GluedSpace.inr_injective ha.injective hb.injective ha'] at h1
      exact hy h1
  · let z : seamPiece g := (q.1, ⟨q.2, Ioo_subset_Icc_self hq.2⟩)
    have hz : z ∉ (seamPiece g).rim := by
      rw [mem_rim_seamPiece, mem_boundary_cutCarrier]
      exact not_or.2 ⟨hq.1.ne, not_or.2 ⟨hq.2.1.ne', hq.2.2.ne⟩⟩
    have hq' : bandSolid g q = p'.inclVal z := by
      show _ = (p'.incl z).1
      rw [hp']
      rfl
    rw [hq', ← key] at hx
    rcases hbd (GluedSpace.inl _ _ (p.inclVal z)) hx with ⟨a, ha'⟩ | ⟨a, ha'⟩
    · exact hz ((p.incl_mem_range_restIncl_iff z).1
        ⟨a, Subtype.ext (GluedSpace.inl_injective ha.injective hb.injective ha')⟩)
    · rw [GluedSpace.inl_seam] at ha'
      exact hz ((p'.incl_mem_range_restIncl_iff z).1
        ⟨a, Subtype.ext (GluedSpace.inr_injective ha.injective hb.injective ha')⟩)

/-- The support of a class of `Z`: the set in the solid piece, the cone over its seam image and
the half ball. -/
def support (β : C(StandardCut.carrier g × ℝ, T.exterior)) (j : C(Ball₄, W))
    (j₂ : C(Manifold3.smoothHandlebody g × Circle, W))
    (Z : Set (Manifold3.smoothHandlebody g × Circle)) : Set W :=
  j₂ '' Z ∪ j '' (coneOver (seamImage β Z)ᶜ)ᶜ

/-- The support of an admissible set is closed. -/
theorem IsSeamGlued.isClosed_support (h : IsSeamGlued β j j₂) (hZ : IsAdmissible Z) :
    IsClosed (support β j j₂ Z) :=
  (h.isClosedEmbedding_solid.isClosedMap _ hZ.1).union (h.isClosedEmbedding_ball.isClosedMap _
    (isOpen_coneOver (isClosed_seamImage hZ).isOpen_compl).isClosed_compl)

/-- The points of the ball in a support. -/
theorem IsSeamGlued.ball_mem_support_iff (h : IsSeamGlued β j j₂) (hZ : IsAdmissible Z)
    (b : Ball₄) : j b ∈ support β j j₂ Z ↔ b ∉ coneOver (seamImage β Z)ᶜ := by
  refine ⟨?_, fun hb => Or.inr ⟨b, hb, rfl⟩⟩
  rintro (⟨y, hy, he⟩ | ⟨b', hb', he⟩)
  · obtain ⟨q, -, rfl, rfl⟩ := h.meet b y he.symm
    rw [ballPoint_mem_coneOver_iff, mem_compl_iff, not_not]
    exact ⟨q, ⟨hZ.mem_seamInterior hy, hy⟩, rfl⟩
  · exact h.isClosedEmbedding_ball.injective he ▸ hb'

/-- The points of the solid in a support. -/
theorem IsSeamGlued.solid_mem_support_iff (h : IsSeamGlued β j j₂)
    (y : Manifold3.smoothHandlebody g × Circle) : j₂ y ∈ support β j j₂ Z ↔ y ∈ Z := by
  refine ⟨?_, fun hy => Or.inl ⟨y, hy, rfl⟩⟩
  rintro (⟨y', hy', he⟩ | ⟨b, hb, he⟩)
  · exact h.isClosedEmbedding_solid.injective he ▸ hy'
  · obtain ⟨q, -, rfl, rfl⟩ := h.meet b y he
    rw [mem_compl_iff, ballPoint_mem_coneOver_iff, mem_compl_iff, not_not] at hb
    obtain ⟨q', ⟨-, hq'⟩, hqq⟩ := hb
    exact (isEmbedding_bandSphere h.isOpenEmbedding_band).injective hqq ▸ hq'

/-- **The supports lie in the interior.** -/
theorem IsSeamGlued.disjoint_boundary_support [T2Space W] [CompactSpace W]
    (h : IsSeamGlued β j j₂) (hZ : IsAdmissible Z) :
    Disjoint (TopManifold.boundary 4 W) (support β j j₂ Z) := by
  obtain ⟨hball, hsolid, hseam⟩ := h.notMem_boundary
  refine disjoint_right.2 ?_
  rintro _ (⟨y, hy, rfl⟩ | ⟨b, hb, rfl⟩)
  · by_cases hy' : (y.1 : EuclideanSpace ℝ (Fin 3)) ∈ Surface.standard g
    · obtain ⟨q, hq, rfl⟩ := hZ.2 y hy hy'
      exact hseam q hq
    · exact hsolid y hy'
  · rcases (mem_closedBall_zero_iff.1 b.2).lt_or_eq with h1 | h1
    · exact hball b h1
    · obtain ⟨x, rfl⟩ : ∃ x, ballPoint x = b :=
        ⟨⟨b.1, mem_sphere_zero_iff_norm.2 h1⟩, rfl⟩
      rw [mem_compl_iff, ballPoint_mem_coneOver_iff, mem_compl_iff, not_not] at hb
      obtain ⟨q, ⟨hq, -⟩, rfl⟩ := hb
      rw [h.seam q (Ioo_subset_Icc_self hq.2)]
      exact hseam q hq

/-- Two supports of disjoint sets meet only in the half ball. -/
theorem IsSeamGlued.mem_half_ball_of_mem_supports (h : IsSeamGlued β j j₂) (hZ : IsAdmissible Z)
    (hZ' : IsAdmissible Z') (hd : Disjoint Z Z') {x : W} (hx : x ∈ support β j j₂ Z)
    (hx' : x ∈ support β j j₂ Z') :
    ∃ b, j b = x ∧ ‖(b : EuclideanSpace ℝ (Fin 4))‖ ≤ 1 / 2 := by
  rcases h.union_range.symm.subset (mem_univ x) with ⟨b, rfl⟩ | ⟨y, rfl⟩
  · refine ⟨b, rfl, le_of_not_gt fun hb => ?_⟩
    have hb0 : b ∈ punctured := fun h0 => by
      rw [h0, norm_zero] at hb
      norm_num at hb
    rw [h.ball_mem_support_iff hZ] at hx
    rw [h.ball_mem_support_iff hZ'] at hx'
    exact disjoint_left.1 (disjoint_seamImage h.isOpenEmbedding_band hd)
      (not_not.1 fun hn => hx (mem_coneOver ⟨b, hb0⟩ hb hn))
      (not_not.1 fun hn => hx' (mem_coneOver ⟨b, hb0⟩ hb hn))
  · rw [h.solid_mem_support_iff] at hx hx'
    exact absurd hx' (disjoint_left.1 hd hx)

end FarTopology.Rank.Base

end
