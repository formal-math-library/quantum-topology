/-
The skein relation of quantum sl(n) for functions of oriented link diagrams.
-/
import Canon.Diagram.Skein
import Mathlib.Algebra.Ring.Units

/-!
# The skein relation of quantum `sl(n)`

The link invariant of quantum `sl(n)`, with every component coloured by the defining
representation, is governed by one relation between its values on three oriented diagrams that
differ at a crossing.  This file states the relation for a function on oriented link diagrams
with values in a commutative ring.

## Main definitions

* `LinkPoly.IsQuantumSlNSkein n q f`: the function `f` satisfies
  `q ^ n * f D₋ - q⁻¹ ^ n * f D₊ = (q - q⁻¹) * f D₀` on every skein triple.
-/

namespace LinkPoly

open Diagram

/-- The function `f` on oriented link diagrams, with values in a commutative ring `R` with a unit
`q`, satisfies the skein relation of quantum `sl(n)`:
`q ^ n * f D₋ - q⁻¹ ^ n * f D₊ = (q - q⁻¹) * f D₀` for every skein triple.  Here `D₊`, `D₋` and
`D₀` are the same outside one crossing; with both strands at the crossing pointing up, the
strand from lower left to upper right passes over the other in `D₊` (a positive crossing) and
under it in `D₋`, and in `D₀` the crossing is replaced by two arcs that do not cross, one on the
left and one on the right.

See more: khovanov-sl3-link-homology p.2
See more: khovanov-sl3-link-homology p.2
Convention: the diagrams are codes of oriented link diagrams without labels, a component labelled by the dual of the defining representation being read as the same component with its direction reversed; the values lie in any commutative ring with a unit `q`, the source's ring being the integer Laurent polynomials in `q`. -/
def IsQuantumSlNSkein {R : Type*} [CommRing R] (n : ℕ) (q : Rˣ)
    (f : (Σ D : PD, D.Orientation) → R) : Prop :=
  ∀ Dp Dm D0 : Σ D : PD, D.Orientation, PD.IsSkeinTriple Dp Dm D0 →
    (q : R) ^ n * f Dm - ((q⁻¹ : Rˣ) : R) ^ n * f Dp = ((q : R) - ((q⁻¹ : Rˣ) : R)) * f D0

end LinkPoly
