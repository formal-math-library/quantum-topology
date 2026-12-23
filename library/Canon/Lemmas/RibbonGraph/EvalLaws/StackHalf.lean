/-
A ribbon diagram as a half of a stack that is parametrised as the diagram near the coupons.
-/
import Canon.Lemmas.RibbonGraph.Stacks
import Canon.Lemmas.RibbonGraph.Tail.Splice

/-!
# The halves of a stack

The stack of two ribbon diagrams is given by its figure only: the squares of its coupons outside
the unit square and the parametrisations of its ribbons are arbitrary. To cut a stack along
tails that come from tails of the two diagrams, one needs a stack whose coupons are the retracted
squares of the coupons of the two diagrams for all parameters, and whose ribbons are, near every
base attached to a coupon and on both sides of it, the retracted ribbons of the two diagrams
with their parametrisations.

* `RibbonGraphB.Diagram.CouponMap`: the coupons of a diagram, moved by a map of space, are
  coupons of another diagram, with the ribbons attached to them near their bases.
* `RibbonGraphB.Diagram.CouponMap.leg`: the leg of the large diagram that is a leg of the part.
* `RibbonGraphB.Diagram.HalfOf`: a diagram, retracted to a half of the cube, is a part of
  another diagram, with the same squares and the same ribbons near the coupons.
* `RibbonGraphB.Diagram.CouponCopy`: the coupons of a diagram are coupons of another diagram.
* `RibbonGraphB.Diagram.StackFrame`: a stack with its two halves.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A₁ B₁ A B E : Boundary C}

/-- `D.CouponMap f L H`: the coupons of the diagram `D`, moved by the map `f` of space, are
coupons of the diagram `H`, with the ribbons attached to them near their bases. Every coupon of
`D` is a coupon of `H`, with the square `f ∘ D.plaque c` for all parameters, the same colour and
the same numbers of attached ribbons, and near a base attached to such a coupon, on both sides
of the base, the ribbon of `H` is the image under `f` of the ribbon of `D` with the same
parameter, its framing is the image under `L` of the framing, and the ribbon has the same colour
and direction. -/
structure CouponMap (D : Diagram A₁ B₁) (f L : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (H : Diagram A B) where
  /-- The coupon of `H` that is a given coupon of `D`. -/
  coupon : Fin D.graph.coupons → Fin H.graph.coupons
  coupon_injective : Function.Injective coupon
  plaque_eq : ∀ c q, H.plaque (coupon c) q = f (D.plaque c q)
  arrow_eq : ∀ c, Arrow.mk (H.colouring.coupon (coupon c)) = Arrow.mk (D.colouring.coupon c)
  length_legs : ∀ c top, (H.graph.legs (coupon c) top).length = (D.graph.legs c top).length
  legPath_eq : ∀ ℓ : D.graph.Leg,
    H.legPath ⟨coupon ℓ.coupon, ℓ.top, Fin.cast (length_legs ℓ.coupon ℓ.top).symm ℓ.idx⟩
      =ᶠ[𝓝 0] fun t => f (D.legPath ℓ t)
  legFramePath_eq : ∀ ℓ : D.graph.Leg,
    H.legFramePath ⟨coupon ℓ.coupon, ℓ.top, Fin.cast (length_legs ℓ.coupon ℓ.top).symm ℓ.idx⟩
      =ᶠ[𝓝 0] fun t => L (D.legFramePath ℓ t)
  colour_eq : ∀ ℓ : D.graph.Leg,
    H.colouring.ribbon (H.graph.legEnd
      ⟨coupon ℓ.coupon, ℓ.top, Fin.cast (length_legs ℓ.coupon ℓ.top).symm ℓ.idx⟩).1 =
        D.colouring.ribbon (D.graph.legEnd ℓ).1
  upward_eq : ∀ ℓ : D.graph.Leg,
    H.graph.upward (H.graph.legEnd
      ⟨coupon ℓ.coupon, ℓ.top, Fin.cast (length_legs ℓ.coupon ℓ.top).symm ℓ.idx⟩) false =
        D.graph.upward (D.graph.legEnd ℓ) false

namespace CouponMap

variable {D : Diagram A₁ B₁} {f L : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {H : Diagram A B}
  (h : D.CouponMap f L H)

/-- The leg of the large diagram that is a given leg of the part. -/
def leg (ℓ : D.graph.Leg) : H.graph.Leg :=
  ⟨h.coupon ℓ.coupon, ℓ.top, Fin.cast (h.length_legs ℓ.coupon ℓ.top).symm ℓ.idx⟩

/-- The leg `h.leg ℓ` of the large diagram is attached to the coupon `h.coupon ℓ.coupon`. -/
@[simp] theorem leg_coupon (ℓ : D.graph.Leg) : (h.leg ℓ).coupon = h.coupon ℓ.coupon := rfl

/-- The leg `h.leg ℓ` of the large diagram is on the same side of its coupon as `ℓ`. -/
@[simp] theorem leg_top (ℓ : D.graph.Leg) : (h.leg ℓ).top = ℓ.top := rfl

/-- The leg `h.leg ℓ` of the large diagram has the same index as `ℓ`. -/
@[simp] theorem leg_idx (ℓ : D.graph.Leg) : ((h.leg ℓ).idx : ℕ) = ℓ.idx := rfl

/-- Every leg of the large diagram at a coupon of the part is a leg of the part. -/
theorem exists_leg_eq {ℓ' : H.graph.Leg} {c : Fin D.graph.coupons} (hc : ℓ'.coupon = h.coupon c) :
    ∃ ℓ : D.graph.Leg, ℓ.coupon = c ∧ h.leg ℓ = ℓ' := by
  obtain ⟨c', top, i⟩ := ℓ'
  obtain rfl : c' = h.coupon c := hc
  exact ⟨⟨c, top, Fin.cast (h.length_legs c top) i⟩, rfl, rfl⟩

end CouponMap

/-- `D.HalfOf side H`: the diagram `D`, retracted to the lower half of the cube (`side = false`)
or to the upper half (`side = true`), is a part of the diagram `H`: its retracted coupons are
coupons of `H`, with the retracted ribbons attached to them near their bases. -/
abbrev HalfOf (D : Diagram A₁ B₁) (side : Bool) (H : Diagram A B) :=
  D.CouponMap (squeeze side) squeezeL H

/-- `D.CouponCopy H`: the coupons of the diagram `D` are coupons of the diagram `H`, with the
same squares for all parameters and the same ribbons attached to them near their bases. -/
abbrev CouponCopy (D : Diagram A₁ B₁) (H : Diagram A B) :=
  D.CouponMap id id H

/-- A stack with its two halves: the lower diagram `F` and the upper diagram `G` are parts of
`H`, retracted to the two halves of the cube, and every coupon of `H` is a coupon of exactly one
of them. -/
structure StackFrame (F : Diagram A B) (G : Diagram B E) (H : Diagram A E) where
  /-- The lower diagram as a part of the stack. -/
  lower : F.HalfOf false H
  /-- The upper diagram as a part of the stack. -/
  upper : G.HalfOf true H
  coupon_ne : ∀ c c', lower.coupon c ≠ upper.coupon c'
  exists_coupon : ∀ c', (∃ c, lower.coupon c = c') ∨ ∃ c, upper.coupon c = c'

end Diagram

end RibbonGraphB

end
