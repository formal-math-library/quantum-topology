/-
Pictures of ribbon graphs over a surface given by band vectors, and figures given by normals.
-/
import Canon.Bridge.Proofs.Skein.Ribbon.Labels
import Canon.Bridge.Proofs.Skein.Ribbon.ShownPicture
import Canon.Lemmas.Links5.Proofs.SurfaceSkein.Objects
import Canon.Lemmas.RibbonGraph.Surface.Category
import Canon.Other.Proofs.Lemmas.Skein.SkeinDiagram.SlabScale

/-!
# Pictures and figures of ribbon graphs over a surface

The ribbons of a `Canon.SkeinDiagram` are curves with vectors in their bands, those of a
`RibbonGraphB.SurfaceDiagram` are curves with normals of their bands. The points of the first,
with what they carry, are its picture, those of the second its figure. A figure belongs to a
picture when points, directions, colours and coupons are the same and direction, band vector and
normal form positive frames.

## Main definitions and results

* `Links5.SurfaceSkein.IsFigureOf`: a figure belongs to a picture.
* `Links5.SurfaceSkein.isFigureOf_cylinder`: vertical lines belong to each other.
* `Links5.SurfaceSkein.IsFigureOf.union`, `Links5.SurfaceSkein.IsFigureOf.squeeze`: unions of
  figures and their retractions to a half belong to those of the pictures.
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace
open scoped Manifold ContDiff

universe v u w

noncomputable section

namespace Links5.SurfaceSkein

open Canon (SkeinObject SkeinDiagram CouponColour)
open Canon.Skein (RibbonPicture RibbonPoint)
open RibbonGraphB (SurfaceFigure SurfaceBoundary det3 outward level surfaceSqueeze unitSquare)
open FurtherNotions.CouponTurn
open RibbonSkein.OtherBridge (labelArrow squarePoint)

variable {V : Type u} {M : Type w} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]

/-- A tangent vector of `M × ℝ` as a triple, the last number being the change of height. -/
abbrev triple : ((ℝ × ℝ) × ℝ) ≃L[ℝ] ℝ × ℝ × ℝ := ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ

/-- The point `z` of a ribbon with a normal of the band is the point `d` with a vector in the
band: the same place, direction and colour, and direction, band vector and normal are a positive
frame. -/
structure IsSamePoint (d : RibbonPoint V (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (M × ℝ))
    (z : (M × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × V) : Prop where
  proj_eq : d.framed.proj = z.1
  direction_eq : triple d.direction.2 = z.2.1
  colour_eq : d.colour = z.2.2.2
  det3_pos : 0 < det3 z.2.1 (triple d.framed.2) z.2.2.1

variable [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- The squares of the coupons of a picture, coloured by morphisms. -/
def couponsOf (P : RibbonPicture V (CouponColour V) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (M × ℝ)) :
    Set ((unitSquare → M × ℝ) × Arrow V) :=
  (fun c => (c.1 ∘ squarePoint, labelArrow c.2)) '' P.coupons

/-- The figure `F` belongs to the picture `P`: both show the same ribbons, given by normals in the
figure and by vectors of the band in the picture, and the same coupons up to parametrisation. -/
structure IsFigureOf (P : RibbonPicture V (CouponColour V) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (M × ℝ))
    (F : SurfaceFigure M V) : Prop where
  exists_ribbon : ∀ z ∈ F.1, ∃ d ∈ P.ribbons, IsSamePoint d z
  exists_normal : ∀ d ∈ P.ribbons, ∃ z ∈ F.1, IsSamePoint d z
  coupons_eq : forgetParameters (F.1, couponsOf P) = forgetParameters F

omit [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] in
/-- The retraction to a half halves the vertical part of tangent vectors. -/
theorem tangentMap_surfaceSqueeze (top : Bool)
    (d : TangentBundle (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (M × ℝ)) :
    tangentMap (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (surfaceSqueeze top) d =
      ⟨surfaceSqueeze top d.proj, ((d.2 : (ℝ × ℝ) × ℝ).1, (d.2 : (ℝ × ℝ) × ℝ).2 / 2)⟩ := by
  have e : (surfaceSqueeze top : M × ℝ → M × ℝ) =
      SkeinDiagram.slabScale (level top / 2) ((level top + 1) / 2) :=
    funext fun z => Prod.ext rfl (by simp only [surfaceSqueeze, SkeinDiagram.slabScale]; ring)
  rw [e, SkeinDiagram.tangentMap_slabScale]
  refine TotalSpace.ext rfl (heq_of_eq (Prod.ext rfl ?_))
  show ((level top + 1) / 2 - level top / 2) * (d.2 : (ℝ × ℝ) × ℝ).2 = (d.2 : (ℝ × ℝ) × ℝ).2 / 2
  ring

omit [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] in
/-- A point with a band vector and the point with a normal have corresponding images in a half. -/
theorem IsSamePoint.squeeze {d : RibbonPoint V (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (M × ℝ)}
    {z : (M × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × V} (h : IsSamePoint d z) (top : Bool) :
    IsSamePoint (tangentMap _ (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (surfaceSqueeze top) d.framed,
        tangentMap _ (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (surfaceSqueeze top) d.direction, d.colour)
      (surfaceSqueeze top z.1, RibbonGraphB.spaceMapDeriv (surfaceSqueeze top) z.1 z.2.1,
        RibbonGraphB.spaceMapDeriv (surfaceSqueeze top) z.1 z.2.2.1, z.2.2.2) := by
  obtain ⟨⟨q, b⟩, ⟨q', v⟩, c⟩ := d
  obtain ⟨p, v', n, c'⟩ := z
  obtain ⟨rfl, rfl, rfl, h₄⟩ := h
  simp only [tangentMap_surfaceSqueeze, RibbonGraphB.spaceMapDeriv_surfaceSqueeze]
  refine ⟨rfl, rfl, rfl, ?_⟩
  have e : ∀ a b c : ℝ × ℝ × ℝ, det3 (a.1, a.2.1, a.2.2 / 2) (b.1, b.2.1, b.2.2 / 2)
      (c.1, c.2.1, c.2.2 / 2) = det3 a b c / 2 := fun a b c => by
    simp only [det3]
    ring
  exact (half_pos h₄).trans_eq (e _ _ _).symm

omit [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] in
/-- Direction, band vector and normal of a vertical ribbon form a positive frame. -/
theorem det3_normalOf_pos (up : Bool) {f : ℝ × ℝ} (hf : f ≠ 0) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (w : ℝ) : 0 < det3 (0, 0, x * outward up) (f.1, f.2, 0)
      (y * (normalOf up f).1, y * (normalOf up f).2, w) := by
  have h : det3 (0, 0, x * outward up) (f.1, f.2, 0)
      (y * (normalOf up f).1, y * (normalOf up f).2, w) = x * y * (f.1 ^ 2 + f.2 ^ 2) := by
    cases up <;> simp [det3, normalOf, outward] <;> ring
  rw [h]
  have : f.1 ≠ 0 ∨ f.2 ≠ 0 := by
    by_contra! h
    exact hf (Prod.ext h.1 h.2)
  rcases this with h | h <;> positivity

/-- **The vertical lines over an object belong to each other.** -/
theorem isFigureOf_cylinder (X : SkeinObject V 𝓘(ℝ, ℝ × ℝ) M) :
    IsFigureOf (X.column (CouponColour V) (Icc 0 1)) (boundaryOf X).cylinder where
  exists_ribbon := by
    rintro _ ⟨_, ⟨i, rfl⟩, t, ht, x, hx, y, hy, w, rfl⟩
    refine ⟨_, ⟨i, t, ht, x, hx, rfl⟩, rfl, ?_, rfl, ?_⟩
    · show ((0 : ℝ), (0 : ℝ), if X.upward i then x else -x) = (0, 0, x * outward (X.upward i))
      cases X.upward i <;> simp [outward]
    · exact det3_normalOf_pos (X.upward i) (X.framing_ne_zero i) hx hy w
  exists_normal := by
    rintro _ ⟨i, t, ht, r, hr, rfl⟩
    refine ⟨_, ⟨_, ⟨i, rfl⟩, t, ht, r, hr, 1, one_pos, 0, rfl⟩, rfl, ?_, rfl, ?_⟩
    · show ((0 : ℝ), (0 : ℝ), if X.upward i then r else -r) = (0, 0, r * outward (X.upward i))
      cases X.upward i <;> simp [outward]
    · exact det3_normalOf_pos (X.upward i) (X.framing_ne_zero i) hr one_pos 0
  coupons_eq := congrArg (fun A => forgetParameters ((boundaryOf X).cylinder.1, A)) (image_empty _)

namespace IsFigureOf

variable {P P' : RibbonPicture V (CouponColour V) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (M × ℝ)}
  {F F' : SurfaceFigure M V}

/-- The union of two figures belongs to the union of the pictures. -/
theorem union (h : IsFigureOf P F) (h' : IsFigureOf P' F') :
    IsFigureOf (P.union P') (F ⊔ F') where
  exists_ribbon := by
    rintro z (hz | hz)
    · obtain ⟨d, hd, hz⟩ := h.exists_ribbon z hz
      exact ⟨d, .inl hd, hz⟩
    · obtain ⟨d, hd, hz⟩ := h'.exists_ribbon z hz
      exact ⟨d, .inr hd, hz⟩
  exists_normal := by
    rintro d (hd | hd)
    · obtain ⟨z, hz, hd⟩ := h.exists_normal d hd
      exact ⟨z, .inl hz, hd⟩
    · obtain ⟨z, hz, hd⟩ := h'.exists_normal d hd
      exact ⟨z, .inr hz, hd⟩
  coupons_eq := by
    have e : ((F ⊔ F').1, couponsOf (P.union P')) = (F.1, couponsOf P) ⊔ (F'.1, couponsOf P') :=
      Prod.ext rfl (image_union ..)
    rw [e, forgetParameters_sup, h.coupons_eq, h'.coupons_eq, ← forgetParameters_sup]

/-- The retractions of a picture and of its figure to a half belong to each other. -/
theorem squeeze (h : IsFigureOf P F) (top : Bool) :
    IsFigureOf (P.map (surfaceSqueeze top)) (F.mapSpace (surfaceSqueeze top)) where
  exists_ribbon := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨d, hd, hdz⟩ := h.exists_ribbon z hz
    exact ⟨_, ⟨d, hd, rfl⟩, hdz.squeeze top⟩
  exists_normal := by
    rintro _ ⟨d, hd, rfl⟩
    obtain ⟨z, hz, hdz⟩ := h.exists_normal d hd
    exact ⟨_, ⟨z, hz, rfl⟩, hdz.squeeze top⟩
  coupons_eq := by
    have e : ((F.mapSpace (surfaceSqueeze top)).1, couponsOf (P.map (surfaceSqueeze top))) =
        SurfaceFigure.mapSpace (surfaceSqueeze top) (F.1, couponsOf P) :=
      Prod.ext rfl (image_comm fun _ => rfl)
    rw [e, forgetParameters_mapSpace, h.coupons_eq, ← forgetParameters_mapSpace]

end IsFigureOf

end Links5.SurfaceSkein

end
