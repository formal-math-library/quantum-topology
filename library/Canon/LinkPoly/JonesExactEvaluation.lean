import Canon.Complexity.Encoding
import Canon.Diagram.RecordCode
import Canon.LinkPoly.Jones

/-!
# The problem of evaluating the Jones polynomial exactly at an algebraic number

Fix a number field `K`, a basis of `K` over `ℚ` and a nonzero element `s` of `K`, and put
`t = s ^ 2`. The problem of evaluating the Jones polynomial at `t` takes the word of the
planar-diagram code of an oriented link diagram with at least one component
(`Diagram.PD.recordCode`), and asks for the number `V(s)`: the value of the Jones polynomial of
the diagram with `s` substituted for `t ^ (1 / 2)`, written by its coordinates in the basis.

* `LinkPoly.jonesExactEvaluation b s`: the problem, as the set of the pairs of an input word and
  its required output word.
-/

namespace LinkPoly

open Computability

/-- The problem of evaluating the Jones polynomial exactly at the point `t = s ^ 2`, where `s` is
an invertible element of a number field `K` and the chosen value of `t ^ (1 / 2)`, and `b` is a
basis of `K` over `ℚ` with `d` members. It is given as the set of all pairs of an input word and
the output word required for it. An instance is an oriented link diagram `D` with at least one
component, written as the word `Diagram.PD.recordCode` of its planar-diagram code: the number of
crossings, the record of each crossing (its four edge labels and its sign), and the components
without crossings. The required output is the number `V(s)` of `K` obtained from the Jones
polynomial `V` of `D`, a Laurent polynomial in `t ^ (1 / 2)` with integer coefficients, by
substituting `s` for `t ^ (1 / 2)`. This number is written by its rational coordinates
`c 1, …, c d` in the basis, `V(s) = c 1 * b 1 + … + c d * b d`, as the word
`Complexity.coordinateCode`: the binary code of the list of the numerators and denominators of
the coordinates. Two diagrams with the same word differ by a renumbering of the ends at their
crossings and in the directions of the components without crossings, so they have the same
output. A word that writes no oriented diagram with a component is no instance, and occurs in
no pair.

The field `K` may be any commutative algebra over `ℚ` with a finite basis; a number field inside
the complex numbers that contains `s`, with a basis over `ℚ`, is a case.

See more: ohtsuki-problems-invariants p.11
Convention: the problem is the set of its pairs (input word, required output word); the point t is s ^ 2; the code of a diagram names its edges as Diagram.PD.recordCode does; each coordinate is written as its numerator then its denominator, in lowest terms. -/
noncomputable def jonesExactEvaluation {K : Type*} [CommRing K] [Algebra ℚ K] {d : ℕ}
    (b : Module.Basis (Fin d) ℚ K) (s : Kˣ) : Set (List Γ' × List Γ') :=
  Set.range fun x : {x : Σ D : Diagram.PD, D.Orientation // 0 < x.1.numComponentsB} =>
    (x.1.1.recordCode x.1.2,
      Complexity.coordinateCode b
        (LaurentPolynomial.eval₂ (Int.castRingHom K) s (jones x.1.1 x.1.2)))

end LinkPoly
