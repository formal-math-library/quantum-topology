import Canon.Lemmas.Links3.Proofs.Tangle.SlicedTangle
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CouponPairs
import Canon.Published3.Tangle.NestedArcs

/-!
# Nested minima and maxima

The nested minima and the nested maxima of `Canon.SlicedTangle` are the official nested cups and
caps.  The row that names them stands on the right of the dual row for the minima and on the left of
it for the maxima, the opposite of the official convention, so the official tangles are taken for
the dual row.

## Main results

* `Published3.Links.slicedTangleEquiv_nestedMinima`: nested minima are nested cups.
* `Published3.Links.slicedTangleEquiv_nestedMaxima`: nested maxima are nested caps.
-/

open Diagram.Layered

namespace Published3.Links

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- Vertical strands beside a simple tangle. -/
theorem simpleEquiv_whisker (x : Canon.SlicedTangle.Slice κ Coupon) (p q : List (TangleEnd κ)) :
    simpleEquiv (x.whisker p q) = Layer.whisker p q (simpleEquiv x) :=
  rfl

/-- The slices of nested minima. -/
theorem map_simpleEquiv_cupsWord (s : List (TangleEnd κ)) :
    (Canon.SlicedTangle.cupsWord s : List (Canon.SlicedTangle.Slice κ Coupon)).map simpleEquiv =
      SlicedTangle.cupsWord s := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    rw [Canon.SlicedTangle.cupsWord, SlicedTangle.cupsWord, ← ih, List.map_cons, List.map_map,
      List.map_map]
    rfl

/-- The last of the nested caps is the outermost one. -/
theorem capsWord_append_singleton {K : Type*} (s : List (TangleEnd κ)) (a : TangleEnd κ) :
    (SlicedTangle.capsWord (s ++ [a]) : List (SimpleTangle κ K)) =
      (SlicedTangle.capsWord s).map (Layer.whisker [a.flip] [a]) ++ [([], .cap a, [])] := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    rw [List.cons_append, SlicedTangle.capsWord, ih, SlicedTangle.capsWord]
    simp [Layer.whisker, dualEnds]

/-- The slices of nested maxima. -/
theorem map_simpleEquiv_capsWord (s : List (TangleEnd κ)) :
    (Canon.SlicedTangle.capsWord s : List (Canon.SlicedTangle.Slice κ Coupon)).map simpleEquiv =
      SlicedTangle.capsWord (dualEnds s) := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    rw [Canon.SlicedTangle.capsWord, dualEnds_cons, capsWord_append_singleton, ← ih,
      List.map_append, List.map_map, List.map_map, TangleEnd.flip_flip]
    rfl

/-- **Nested minima are nested cups**, taken for the dual row. -/
theorem slicedTangleEquiv_nestedMinima (s : List (TangleEnd κ)) :
    slicedTangleEquiv (Canon.SlicedTangle.nestedMinima (Coupon := Coupon) s) =
      (SlicedTangle.nestedCups (dualEnds s)).copy rfl (by rw [dualEnds_dualEnds]; rfl) :=
  Subtype.ext (map_simpleEquiv_cupsWord _)

/-- **Nested maxima are nested caps**, taken for the dual row. -/
theorem slicedTangleEquiv_nestedMaxima (s : List (TangleEnd κ)) :
    slicedTangleEquiv (Canon.SlicedTangle.nestedMaxima (Coupon := Coupon) s) =
      (SlicedTangle.nestedCaps (dualEnds s)).copy (by rw [dualEnds_dualEnds]; rfl) rfl :=
  Subtype.ext (map_simpleEquiv_capsWord s)

end Published3.Links
