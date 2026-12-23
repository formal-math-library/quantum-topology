import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovEulerCharacteristic
import Canon.Other.Proofs.KnotPolynomial.KhovanovBracket

/-!
# The Euler characteristic is the unnormalised Jones polynomial

This holds over every Noetherian domain, with ranks for dimensions, and so over every field.
-/

namespace Canon.LinkHomology

open LaurentPolynomial

/-- If boundaries are cycles, the graded Euler characteristic of Khovanov homology over a
Noetherian domain is the unnormalised Jones polynomial of the diagram. -/
theorem finsum_finrank_eq_unnormalizedJones (k : Type*) [CommRing k] [IsDomain k]
    [IsNoetherianRing k] {D : LinkDiagram}
    (h : ∀ i j, khovanovBoundaries k D i j ≤ khovanovCycles k D i j) :
    (∑ᶠ ij : ℤ × ℤ, C ((ij.1.negOnePow : ℤ) *
        Module.finrank k (khovanovHomology k D ij.1 ij.2)) * T ij.2 : ℤ[T;T⁻¹]) =
      D.unnormalizedJones := by
  rw [finsum_finrank_eq_sum_generators k h, sum_generators_eq_sum_states,
    LinkDiagram.unnormalizedJones, UnorientedDiagram.khovanovBracket, Finset.mul_sum]
  refine Finset.sum_congr rfl fun B _ => ?_
  have hsign : (C ((((B.card : ℤ) - D.numNegative).negOnePow : ℤˣ) : ℤ) : ℤ[T;T⁻¹]) =
      (-1) ^ D.numNegative * (-1) ^ B.card := by
    rw [Int.negOnePow_sub]
    simp [Int.negOnePow_def, mul_comm]
  rw [hsign, add_sub_assoc, T_add]
  ring

/-- If boundaries are cycles, the graded Euler characteristic of Khovanov homology is the
unnormalised Jones polynomial of the diagram, the empty diagram included. -/
theorem khovanovEulerChar_eq_unnormalizedJones (k : Type*) [Field k] {D : LinkDiagram}
    (h : ∀ i j, khovanovBoundaries k D i j ≤ khovanovCycles k D i j) :
    khovanovEulerChar k D = D.unnormalizedJones :=
  finsum_finrank_eq_unnormalizedJones k h

end Canon.LinkHomology
