import Canon.Lemmas.RibbonGraph.MapColours

/-!
# Colours carried along several functors

The colours of a ribbon diagram are carried along functors `G j`, for each ribbon and each coupon
along one of its own. This is a diagram when the functors of a coupon and of a ribbon attached to it
agree on the colour of the ribbon.

## Main definitions

* `RibbonGraphB.MixData`: a functor for each ribbon and each coupon.
* `RibbonGraphB.MixData.diagram`: the diagram with the new colours.
-/

open CategoryTheory MonoidalCategory Set LatticeConjectures.Skein
open scoped ContDiff

universe v u v' u' w

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {V : Type u'} [Category.{v'} V] [MonoidalCategory V] [RightRigidCategory V] {J : Type w}
  {A B : Boundary C} {A' B' : Boundary V}

/-- For each ribbon and each coupon of `D` one of the functors `G j`; they agree where a ribbon is
attached to a coupon, and carry the colours of the free ribbons to those of `A'` and `B'`. -/
structure MixData (G : J → C ⥤ V) (D : Diagram A B) (A' B' : Boundary V) where
  /-- The functor of a ribbon. -/
  ribbon : Fin D.graph.ribbons → J
  /-- The functor of a coupon. -/
  coupon : Fin D.graph.coupons → J
  agree c top : ∀ b ∈ D.graph.legs c top, (G (ribbon b.1)).obj (D.colouring.ribbon b.1) =
    (G (coupon c)).obj (D.colouring.ribbon b.1)
  bottom_pts : ∃ j, A'.pts = mapPt (G j) '' A.pts
  top_pts : ∃ j, B'.pts = mapPt (G j) '' B.pts
  free b (hb : D.graph.IsFree b) j : (G (ribbon b.1)).obj (D.colouring.ribbon b.1) =
    (G j).obj (D.colouring.ribbon b.1)

namespace MixData

variable {G : J → C ⥤ V} {D : Diagram A B} (L : MixData G D A' B')

/-- The new colours of the ribbons. -/
def colour (r : Fin D.graph.ribbons) : V :=
  (G (L.ribbon r)).obj (D.colouring.ribbon r)

/-- The objects at the bases of the coupons. -/
theorem obj_baseColour (hG : ∀ j, IsStrictOnObjects (G j)) (c : Fin D.graph.coupons) (top : Bool) :
    (G (L.coupon c)).obj (D.graph.baseColour D.colouring.ribbon c top) =
      D.graph.baseColour L.colour c top := by
  rw [(hG _).obj_baseColour]
  refine congrArg tensorList (List.map_congr_left fun b hb => ?_)
  have h : L.colour b.1 = ((G (L.coupon c)).obj ∘ D.colouring.ribbon) b.1 := L.agree c top b hb
  rw [legColour, legColour, h]

/-- The new colours. -/
def colouring (hG : ∀ j, IsStrictOnObjects (G j)) : D.graph.Colouring V where
  ribbon := L.colour
  coupon c := eqToHom (L.obj_baseColour hG c false).symm ≫
    (G (L.coupon c)).map (D.colouring.coupon c) ≫ eqToHom (L.obj_baseColour hG c true)

/-- The new colour of a coupon. -/
theorem mk_colouring_coupon (hG : ∀ j, IsStrictOnObjects (G j)) (c : Fin D.graph.coupons) :
    Arrow.mk ((L.colouring hG).coupon c) =
      (G (L.coupon c)).mapArrow.obj (Arrow.mk (D.colouring.coupon c)) :=
  arrow_mk_eqToHom_comp _ _ _

/-- The diagram with the new colours. -/
def diagram (hG : ∀ j, IsStrictOnObjects (G j)) : Diagram A' B' where
  graph := D.graph
  colouring := L.colouring hG
  strand := D.strand
  framing := D.framing
  plaque := D.plaque
  boundary_covered top a ha := by
    cases top
    · obtain ⟨j, hj⟩ := L.bottom_pts
      obtain ⟨a, ha', rfl⟩ := hj.le ha
      exact D.boundary_covered false a ha'
    · obtain ⟨j, hj⟩ := L.top_pts
      obtain ⟨a, ha', rfl⟩ := hj.le ha
      exact D.boundary_covered true a ha'
  plaque_upward := D.plaque_upward
  strand_contDiff := D.strand_contDiff
  framing_contDiff := D.framing_contDiff
  plaque_contDiff := D.plaque_contDiff
  framing_independent := D.framing_independent
  plaque_immersion := D.plaque_immersion
  annular_periodic := D.annular_periodic
  strand_injective := D.strand_injective
  plaque_injective := D.plaque_injective
  strand_plaque := D.strand_plaque
  legs_attached := D.legs_attached
  strand_mem_openCube := D.strand_mem_openCube
  plaque_mem_openCube := D.plaque_mem_openCube
  free_end b hb := by
    obtain ⟨top, a, ha, h1, h2, h3⟩ := D.free_end b hb
    cases top
    · obtain ⟨j, hj⟩ := L.bottom_pts
      exact ⟨false, mapPt (G j) a, hj.ge (mem_image_of_mem _ ha),
        (L.free b hb j).trans (congrArg _ h1), h2, h3⟩
    · obtain ⟨j, hj⟩ := L.top_pts
      exact ⟨true, mapPt (G j) a, hj.ge (mem_image_of_mem _ ha),
        (L.free b hb j).trans (congrArg _ h1), h2, h3⟩

end MixData

end RibbonGraphB

end
