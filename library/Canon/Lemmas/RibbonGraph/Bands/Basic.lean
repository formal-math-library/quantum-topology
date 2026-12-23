/-
The ribbons of a closed ribbon diagram as bands.
-/
import Canon.Lemmas.RibbonGraph.Bands.Strip
import Canon.Lemmas.RibbonGraph.InManifold

/-!
# Ribbons as bands

A ribbon diagram records a ribbon by its core curve and a field of normal vectors.  The ribbon
itself is a band: a surface around the core, which leaves its coupons tangentially across an arc of
a base.

## Main definitions

* `RibbonGraphB.Diagram.IsBands D β`: the maps `β r` draw the ribbons of `D` as bands.
* `RibbonGraphB.Diagram.couponSet D`: the points of the coupons.
* `RibbonGraphB.Diagram.ribbonSurface D β`: the surface formed by the coupons and the bands.

The bands exist (`RibbonGraphB.Diagram.exists_isBands`), and up to homotopy their complement is that
of the cores (`RibbonGraphB.Diagram.IsBands.exists_homotopyEquiv_compl`).
-/

open CategoryTheory MonoidalCategory Set Filter Topology
open scoped ContDiff

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The rectangle `[0, 1] × [-1, 1]`, the domain of a band, with its core `[0, 1] × {0}`. -/
def bandSquare : Set (ℝ × ℝ) :=
  Icc 0 1 ×ˢ Icc (-1) 1

theorem isCompact_bandSquare : IsCompact bandSquare :=
  isCompact_Icc.prod isCompact_Icc

namespace Diagram

variable {D : Diagram (Boundary.empty : Boundary C) Boundary.empty}
  {β : Fin D.graph.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ}

/-- The maps `β r` draw the ribbons of the closed diagram `D` as bands.

The band of the ribbon `r` is the image of the rectangle `[0, 1] × [-1, 1]` under the smooth
immersion `β r`, which has period `1` along an annulus.  Its core is the curve of the diagram, and
the framing vector is on its front side.  Distinct parameters give distinct points, except the
two ends of an annulus.  A band meets a coupon only where a base of it is attached to a base of the
coupon.  There the base of the band is an arc of the base of the coupon, and the band leaves the
coupon across this arc and is tangent to it, so that both together are a surface of class `C¹`. -/
structure IsBands (D : Diagram (Boundary.empty : Boundary C) Boundary.empty)
    (β : Fin D.graph.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ) : Prop where
  contDiff (r : Fin D.graph.ribbons) : ContDiff ℝ ∞ (β r)
  immersion (r : Fin D.graph.ribbons) (q : ℝ × ℝ) (hq : q ∈ bandSquare) :
    Function.Injective (fderiv ℝ (β r) q)
  periodic (r : Fin D.graph.ribbons) (hr : D.graph.annular r = true) (s : ℝ) :
    Function.Periodic (fun t => β r (t, s)) 1
  core (r : Fin D.graph.ribbons) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : β r (t, 0) = D.strand r t
  front (r : Fin D.graph.ribbons) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < det3 (fderiv ℝ (β r) (t, 0) (1, 0)) (fderiv ℝ (β r) (t, 0) (0, 1)) (D.framing r t)
  injective (r r' : Fin D.graph.ribbons) (q q' : ℝ × ℝ) (hq : q ∈ bandSquare)
    (hq' : q' ∈ bandSquare) (h : β r q = β r' q') :
    r = r' ∧ (q = q' ∨ D.graph.annular r = true ∧ |q.1 - q'.1| = 1 ∧ q.2 = q'.2)
  meets (r : Fin D.graph.ribbons) (c : Fin D.graph.coupons) (q q' : ℝ × ℝ) (hq : q ∈ bandSquare)
    (hq' : q' ∈ unitSquare) (h : β r q = D.plaque c q') :
    ∃ e top, (r, e) ∈ D.graph.legs c top ∧ q.1 = level e ∧ q'.2 = level top
  attached (r : Fin D.graph.ribbons) (e : Bool) (c : Fin D.graph.coupons) (top : Bool)
    (h : (r, e) ∈ D.graph.legs c top) : ∃ (x : ℝ → ℝ) (w : ℝ → ℝ × ℝ),
      ContDiff ℝ ∞ x ∧ ContDiff ℝ ∞ w ∧ ∀ s ∈ Icc (-1 : ℝ) 1, x s ∈ Ioo (0 : ℝ) 1 ∧
        β r (level e, s) = D.plaque c (x s, level top) ∧ 0 < outward top * (w s).2 ∧
        -outward e • fderiv ℝ (β r) (level e, s) (1, 0) =
          fderiv ℝ (D.plaque c) (x s, level top) (w s)

/-- Both ends of a ribbon of a closed diagram that is no annulus are attached to coupons. -/
theorem exists_mem_legs (D : Diagram (Boundary.empty : Boundary C) Boundary.empty)
    {r : Fin D.graph.ribbons} (hr : D.graph.annular r = false) (e : Bool) :
    ∃ c top, (r, e) ∈ D.graph.legs c top := by
  by_contra! h
  obtain ⟨top, a, ha, -⟩ := D.free_end (r, e) ⟨hr, h⟩
  simp [Boundary.empty_pts] at ha

/-- The points of the coupons of a diagram. -/
def couponSet (D : Diagram (Boundary.empty : Boundary C) Boundary.empty) : Set (ℝ × ℝ × ℝ) :=
  ⋃ c, D.plaque c '' unitSquare

/-- The points of the surface formed by the coupons of a diagram and the bands `β r`. -/
def ribbonSurface (D : Diagram (Boundary.empty : Boundary C) Boundary.empty)
    (β : Fin D.graph.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ) : Set (ℝ × ℝ × ℝ) :=
  D.couponSet ∪ ⋃ r, β r '' bandSquare

theorem isCompact_couponSet (D : Diagram (Boundary.empty : Boundary C) Boundary.empty) :
    IsCompact D.couponSet :=
  isCompact_iUnion fun c =>
    (isCompact_Icc.prod isCompact_Icc).image (D.plaque_contDiff c).continuous

/-- Near a point of a coupon there is no other coupon. -/
theorem eventually_mem_couponSet_iff (D : Diagram (Boundary.empty : Boundary C) Boundary.empty)
    (k : Fin D.graph.coupons) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    ∀ᶠ p in 𝓝 (D.plaque k q), p ∈ D.couponSet ↔ p ∈ D.plaque k '' unitSquare := by
  have h1 : ∀ᶠ p in 𝓝 (D.plaque k q), ∀ k', p ∈ D.plaque k' '' unitSquare → k' = k := by
    refine eventually_all.2 fun k' => ?_
    by_cases hk : k' = k
    · exact .of_forall fun _ _ => hk
    · have h2 : IsClosed (D.plaque k' '' unitSquare) := ((isCompact_Icc.prod isCompact_Icc).image
        (D.plaque_contDiff k').continuous).isClosed
      filter_upwards [h2.isOpen_compl.mem_nhds fun ⟨q', hq', h3⟩ =>
        hk (D.plaque_injective k' k q' q hq' hq h3).1] with p hp hp'
      exact (hp hp').elim
  filter_upwards [h1] with p h1
  refine ⟨fun hp => ?_, fun hp => mem_iUnion.2 ⟨k, hp⟩⟩
  obtain ⟨k', hk'⟩ := mem_iUnion.1 hp
  exact h1 k' hk' ▸ hk'

end Diagram

end RibbonGraphB
