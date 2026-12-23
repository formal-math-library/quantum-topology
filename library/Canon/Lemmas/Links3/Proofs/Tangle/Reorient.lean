/-
Reversal of chosen components of a sliced diagram: the two forms agree.
-/
import Canon.Lemmas.Links3.Proofs.Tangle.SlicedTangle
import Canon.Other.Proofs.Lemmas.Knot.Tangle.StrandReversal
import Canon.Published3.Tangle.Reorient

/-!
# Reversal of components in sliced diagrams

`Canon.SlicedTangle.redirect g s` reverses the strands of the colours chosen by `s` and gives all
strands new colours by `g`.  Without the new colours it is `Published3.SlicedTangle.reorient s`, and
with them it is this reversal followed by the change of colours.

## Main results

* `Published3.Links.slicedTangleEquiv_redirect`: the reversals agree.
* `Published3.Links.redirect_eq_colourStrands`: the general case is the reversal, recoloured.
-/

namespace Published3.Links

universe u u'

variable {κ : Type u} {κ' : Type u'}

open Canon.SlicedTangle (NoCoupon)

/-- Without coupons there are no names of coupons. -/
local instance isEmpty_couponName : IsEmpty (CouponName (NoCoupon κ)) :=
  ⟨fun k => k.2.2.elim⟩

/-- The two reversals of an end agree. -/
theorem redirectEnd_id (s : κ → Bool) (a : TangleEnd κ) :
    Canon.SlicedTangle.redirectEnd id s a = a.reorient s := by
  obtain ⟨c, b⟩ := a
  cases h : s c <;> simp [Canon.SlicedTangle.redirectEnd, TangleEnd.reorient, TangleEnd.flip, h]

/-- The two reversals of a simple tangle agree. -/
theorem simpleEquiv_redirect (s : κ → Bool) (x : Canon.SlicedTangle.Slice κ (NoCoupon κ)) :
    (simpleEquiv (x.redirect id s) : SimpleTangle κ (CouponName (NoCoupon κ))) =
      (simpleEquiv x).reorient s := by
  have h : Canon.SlicedTangle.redirectEnd id s = TangleEnd.reorient s :=
    funext (redirectEnd_id s)
  obtain ⟨l, g, r⟩ := x
  cases g with
  | coupon box => exact box.elim
  | cap a =>
    refine Prod.ext (congrArg (List.map · l) h) (Prod.ext ?_ (congrArg (List.map · r) h))
    show Diagram.Layered.Piece.cap (Canon.SlicedTangle.redirectEnd id s a).flip =
      Diagram.Layered.Piece.cap (TangleEnd.reorient s (TangleEnd.flip a))
    rw [h, TangleEnd.reorient_flip]
    rfl
  | cup a =>
    refine Prod.ext (congrArg (List.map · l) h) (Prod.ext ?_ (congrArg (List.map · r) h))
    show Diagram.Layered.Piece.cup (Canon.SlicedTangle.redirectEnd id s a) =
      Diagram.Layered.Piece.cup (TangleEnd.reorient s a)
    rw [h]
  | crossing a b o =>
    refine Prod.ext (congrArg (List.map · l) h) (Prod.ext ?_ (congrArg (List.map · r) h))
    show Diagram.Layered.Piece.cross (Canon.SlicedTangle.redirectEnd id s a)
        (Canon.SlicedTangle.redirectEnd id s b) o =
      Diagram.Layered.Piece.cross (TangleEnd.reorient s a) (TangleEnd.reorient s b) o
    rw [h]

/-- **The two reversals agree**: on a diagram without coupons and without ends, reversing the
strands of the chosen colours and keeping all colours is the published reversal. -/
theorem slicedTangleEquiv_redirect (s : κ → Bool)
    (d : Canon.SlicedTangle κ (NoCoupon κ) [] []) :
    slicedTangleEquiv (d.redirect id s) = (slicedTangleEquiv d).reorient s := by
  refine Subtype.ext ?_
  show (d.slices.map _).map _ = (d.slices.map _).map _
  rw [List.map_map, List.map_map]
  exact List.map_congr_left fun x _ => simpleEquiv_redirect s x

/-- With new colours `g` the reversal of the proofs is the reversal without new colours, followed by
the change of colours. -/
theorem redirect_eq_colourStrands (g : κ → κ') (s : κ → Bool)
    (d : Canon.SlicedTangle κ (NoCoupon κ) [] []) :
    d.redirect g s = (d.redirect id s).colourStrands g := by
  refine Canon.SlicedTangle.ext ?_
  show d.slices.map _ = (d.slices.map _).map _
  rw [List.map_map]
  refine List.map_congr_left fun x _ => ?_
  obtain ⟨l, x, r⟩ := x
  cases x with
  | coupon box => exact box.elim
  | _ => simp [Canon.SlicedTangle.Slice.colourStrands, Canon.SlicedTangle.Slice.redirect,
      Canon.SlicedTangle.Generator.colourStrands, Canon.SlicedTangle.Generator.redirect,
      Canon.SlicedTangle.redirectEnd]

end Published3.Links
