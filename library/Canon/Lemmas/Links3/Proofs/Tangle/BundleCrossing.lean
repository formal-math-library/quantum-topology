import Canon.Lemmas.Links3.Proofs.Tangle.CouponIsotopy
import Canon.Other.Proofs.Knot.Tangle.SlicedWord
import Canon.Published3.Tangle.BundleCrossing

/-!
# The crossing of two bundles of strands

The word of the proofs that carries one bundle of parallel strands across another one is the
official crossing of the two bundles, under the correspondence of the simple tangles.
-/

open Diagram.Layered

namespace Published3.Links

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- **The word of the crossing of two bundles** is the official one. -/
theorem map_simpleEquiv_braidWord (o : Bool) (s t : List (TangleEnd κ)) :
    (Canon.SlicedTangle.braidWord (Coupon := Coupon) o s t).map simpleEquiv =
      (SlicedTangle.bundleCrossing o s t :
        SlicedTangle (fun k : CouponName Coupon => k.1) (fun k => k.2.1) _ _).1 := by
  change _ = SlicedTangle.crossingWord o s t
  induction s with
  | nil => rfl
  | cons a s ih =>
    rw [Canon.SlicedTangle.braidWord, SlicedTangle.crossingWord, ← ih,
      ← CouponIsotopy.map_passRight (Coupon := Coupon), List.map_append, List.map_map, List.map_map,
      List.map_map, List.map_map]
    rfl

end Published3.Links
