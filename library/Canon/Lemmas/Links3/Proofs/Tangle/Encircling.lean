import Canon.Lemmas.Links3.Proofs.Tangle.BundleCrossing
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ChainMail.Bundles
import Canon.Published3.Tangle.Encircling

/-!
# A circle round a bundle of strands

The meridian circle of a bundle of strands in the chain-mail words is the official encircled bundle
whose circle has the linking number one with the upward strands, under the correspondence of the
sliced diagrams.
-/

open Diagram.Layered

namespace Published3.Links.Encircling

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- **The meridian of a bundle of strands** is the official circle round the bundle. -/
theorem slicedTangleEquiv_meridian (s : List (TangleEnd κ)) (δ : κ) :
    slicedTangleEquiv (Canon.ChainMail.meridian (Coupon := Coupon) s δ) =
      SlicedTangle.encircling true s δ := by
  have h (s t : List (TangleEnd κ)) :
      SlicedTangle.crossingWord true s t =
        (Canon.SlicedTangle.braidWord (Coupon := Coupon) true s t).map simpleEquiv :=
    (map_simpleEquiv_braidWord true s t).symm
  refine Subtype.ext ?_
  change List.map simpleEquiv (⟨s ++ [], .cup (δ, true), []⟩ ::
      ((Canon.SlicedTangle.braidWord true s [(δ, true)]).map (·.whisker [] [(δ, false)]) ++
        ((Canon.SlicedTangle.braidWord true [(δ, true)] s).map (·.whisker [] [(δ, false)]) ++
          [⟨s ++ [], .cap (δ, true), []⟩]))) = SlicedTangle.encirclingWord true s δ
  simp only [SlicedTangle.encirclingWord, h, List.map_cons, List.map_append, List.map_map,
    List.append_assoc, List.append_nil]
  rfl

end Published3.Links.Encircling
