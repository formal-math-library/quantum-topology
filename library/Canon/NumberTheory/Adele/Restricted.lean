import Canon.NumberTheory.LocalField.Classification
import Canon.Topology.Algebra.RestrictedProduct.Basic

open scoped RestrictedProduct

noncomputable section

/-- **Restricted product** `∏'_{i ∈ I} (A_i, B_i)` of a family of sets `A_i` with respect to
subsets `B_i ⊆ A_i` specified (`B i = some B_i`) for all but finitely many `i`: the tuples
`(a_i) ∈ ∏_i A_i` with `a_i ∈ B_i` for all but finitely many `i`, with no condition imposed at
the indices `i` where `B i = none`. It is Mathlib's `Πʳ i, [A i, B_i]` with `B_i := A_i` at the
unspecified indices. The definition does not need the unspecified indices to be finite in number.
Original citation: Poonen, Rational Points on Varieties, §0.7.
See more: Sutherland, 18.785 Number theory I, Lecture 25 (Fall 2025), Definition 25.1; Remark 25.2;
Sharifi, Algebraic Number Theory, Definition 10.1.1; Stein, Algebraic Number Theory, a Computational
Approach, Definition 18.2.1.
Catalogue: nt-con-restricted-product-2. -/
abbrev PartialRestrictedProduct {ι : Type*} (A : ι → Type*) (B : ∀ i, Option (Set (A i))) :
    Type _ :=
  Πʳ i, [A i, (B i).getD Set.univ]

namespace GlobalField

open AbsoluteValue

variable (K : Type*) [Field K]

/-- **Adèle ring** `𝔸_K = ∏'_{v ∈ Ω_K} (K_v, O_v)` of a global field `K`: the restricted product,
over all places `v` of `K`, of the completions `K_v` relative to the subrings `O_v` (the closed
unit ball of `K_v` at a nonarchimedean place, `K_v` itself at an archimedean one), with
componentwise ring operations and the restricted-product topology, in which `∏_v O_v` is open
and carries its product topology.
Original citation: Poonen, Rational Points on Varieties, §1.1.3.
See more: Sharifi, Algebraic Number Theory, Definition 13.2.1.
See more: Getz–Hahn, An Introduction to Automorphic Representations, Definition 1.5.
Catalogue: nt-def-adele-ring. -/
abbrev AdeleRing : Type _ :=
  Πʳ v : Place K, [v.Completion, v.completionIntegers]

/-- **Prime-to-`S` adèle ring** `𝔸^S = ∏'_{v ∉ S} (K_v, O_v)` of a global field `K`, for a finite
set `S` of places: the restricted product of the completions `K_v` relative to the subrings `O_v`
over the places not in `S`, so that `𝔸_K = (∏_{v ∈ S} K_v) × 𝔸^S`.
Original citation: Poonen, Rational Points on Varieties, §2.6.4.5.
See more: Rapinchuk, Tralle, On almost strong approximation in reductive algebraic groups,
arXiv:2503.00696, §1; Sharifi, Algebraic Number Theory, Definition 10.2.1.
Catalogue: nt-con-prime-to-s-adeles. -/
abbrev AdeleRingAwayFrom (S : Finset (Place K)) : Type _ :=
  RestrictedProduct.awayFrom (fun v : Place K => v.Completion) (fun v => v.completionIntegers)
    (S : Set (Place K))

end GlobalField
