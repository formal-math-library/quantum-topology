import Canon.Lemmas.Soergel.EulerHomfly
import Canon.Soergel.EulerCharacteristic

/-!
# The Euler characteristic of triply graded homology as a function on braids

The proof of the relation with the HOMFLY-PT polynomial uses a function `Soergel.braidEuler` on the
braids with any number of strands, which chooses a word of each braid.  At every word of a braid it
is the official Euler characteristic `Soergel.braidEulerCharacteristic`.

## Main results

* `Published3.Links.BraidEuler.braidEuler_eq`: the two functions agree.
-/

open Braid Soergel

namespace Published3.Links.BraidEuler

/-- **Euler characteristic of a braid.** For every word `w` of a braid `β`, the value at `β` of the
function on braids is the official Euler characteristic of the word `w`. -/
theorem braidEuler_eq {n : ℕ} {β : BraidGroup n} {w : List (Fin (n - 1) × Bool)}
    (h : BraidGroup.mk n (FreeGroup.mk w) = β) :
    braidEuler ⟨n, β⟩ = braidEulerCharacteristic n w :=
  h ▸ braidEuler_mk w

end Published3.Links.BraidEuler
