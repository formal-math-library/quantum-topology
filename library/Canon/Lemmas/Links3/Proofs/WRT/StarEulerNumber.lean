import Canon.Bridge.Proofs.WRT.StarSurgery.Inertia
import Canon.Published3.Plumbing.StarEulerNumber

/-!
# The Euler number of a star

The proofs about surgery on a star with a centre of framing `0` add the inverses of the continued
fractions of the framings along its arms.  This is the official orbifold Euler number of the star
with the opposite framings, which is plumbed to the manifold with the opposite orientation.
-/

namespace Published3.Links.StarEulerNumber

open Plumbing

/-- The continuants of a chain are the numerator and the denominator of its continued fraction. -/
theorem chainPair_eq : ∀ c : List ℤ,
    chainPair c = (Canon.chainMatrix c 0 0, Canon.chainMatrix c 1 0)
  | [] => by simp [chainPair, Canon.chainMatrix]
  | a :: c => by
    obtain ⟨h₀, h₁, -, -⟩ := WRT.chainMatrix_cons a c
    rw [chainPair, chainPair_eq c, h₀, h₁]

/-- **The Euler number of a star.** -/
theorem starEuler_eq (cs : List (List ℤ)) : WRT.starEuler cs = starEulerNumber 0 cs := by
  simp [WRT.starEuler, starEulerNumber, chainFraction, chainPair_eq]

end Published3.Links.StarEulerNumber
