/-
A circle around a bundle of strands, drawn by its two arms.
-/
import Canon.Lemmas.Links3.Proofs.Tangle.BundleCrossing
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Encircling.Diagram
import Canon.Published3.Tangle.Encircling

/-!
# A circle around a bundle, drawn by its two arms

Some proofs draw a circle around a bundle of strands with its minimum on the left of the bundle and
its maximum on the right, so that the two arms of the circle pass the bundle on its two sides.  The
official circle has both on the right, and one of its arms goes round the bundle.  The two diagrams
are isotopic.

## Main results

* `Published3.Links.EncirclingArms.isotopic_encircling`: the isotopy.
-/

namespace Published3.Links.EncirclingArms

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- **A circle around a bundle of strands**, drawn by its two arms, is isotopic to the official one,
for both linking numbers. -/
theorem isotopic_encircling (o : Bool) (s : List (TangleEnd κ)) (δ : κ) :
    (slicedTangleEquiv
      (Canon.SlicedTangle.encircling o s δ : Canon.SlicedTangle κ Coupon s s)).Isotopic
        (SlicedTangle.encircling o s δ) := by
  obtain ⟨h, h', e⟩ := Canon.SlicedTangle.wordIsotopic_encirclingWord (Coupon := Coupon) o s δ
  have hc (s t : List (TangleEnd κ)) : SlicedTangle.crossingWord o s t =
      (Canon.SlicedTangle.braidWord (Coupon := Coupon) o s t).map simpleEquiv :=
    (map_simpleEquiv_braidWord o s t).symm
  have h1 := CouponIsotopy.isotopic_iff.1 e
  rwa [show slicedTangleEquiv ⟨_, h'⟩ = SlicedTangle.encircling o s δ from Subtype.ext <| by
    change List.map simpleEquiv _ = SlicedTangle.encirclingWord o s δ
    simp only [SlicedTangle.encirclingWord, hc, List.map_cons, List.map_append, List.map_map,
      List.append_assoc]
    rfl] at h1

end Published3.Links.EncirclingArms
