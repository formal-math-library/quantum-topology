/-
The relations that characterise the HOMFLY-PT polynomial of oriented link diagrams.
-/
import Canon.Diagram.Skein
import Mathlib.Algebra.Ring.Units

/-!
# The HOMFLY-PT relations

The HOMFLY-PT polynomial is the invariant of oriented links that takes the value `1` on the unknot
and satisfies the skein relation `a P(L₊) - a⁻¹ P(L₋) = z P(L₀)`.  This file states these
relations for a function on oriented link diagrams with values in any commutative ring, so that
the same predicate serves for the polynomial in `a` and `z` and for its specialisations, such as
the Conway polynomial (`a = 1`) and the Jones polynomial (`a = t⁻¹`,
`z = t ^ (1 / 2) - t ^ (-1 / 2)`).

## Main definitions

* `LinkPoly.IsHomflyPT a z P`: the function `P` on oriented diagrams is invariant under the
  Reidemeister moves, is `1` on the round circle and satisfies the skein relation with the
  parameters `a` and `z`.
* `LinkPoly.HomflySkein a z P`: the skein relation alone.
-/

namespace LinkPoly

open Diagram

/-- The function `P` on oriented diagrams satisfies the skein relation
`a * P L₊ - a⁻¹ * P L₋ = z * P L₀` for all skein triples `(L₊, L₋, L₀)` of diagrams.  The
hypothesis `Diagram.IsPlanarPairing` says that `L₊` is drawn in the plane, which holds for every
code `Diagram.PD`. -/
def HomflySkein {R : Type*} [CommRing R] (a : Rˣ) (z : R)
    (P : (Σ D : PD, D.Orientation) → R) : Prop :=
  ∀ Dp Dm D0 : Σ D : PD, D.Orientation, IsPlanarPairing Dp.1.edge → PD.IsSkeinTriple Dp Dm D0 →
    (a : R) * P Dp - ((a⁻¹ : Rˣ) : R) * P Dm = z * P D0

/-- The function `P` on oriented link diagrams, with values in a commutative ring `R`, satisfies
the relations of the HOMFLY-PT polynomial with the parameters `a`, a unit of `R`, and `z`: it
takes the same value on two diagrams in the plane that differ by a relabelling or by one
Reidemeister move, whatever the directions of the strands, so that it is an invariant of oriented
links; it takes the value `1` on the diagram of the unknot without crossings; and
`a * P L₊ - a⁻¹ * P L₋ = z * P L₀` for every skein triple `(L₊, L₋, L₀)`.

The first and the third relation carry the hypothesis that the diagrams are drawn in the plane
(`Diagram.IsPlanarPairing` of their arcs), which holds for every code `Diagram.PD`.  The value of
`P` on the empty diagram is free.

The ring is arbitrary.  For the Laurent polynomials in `a` and `z` over the integers, with the two
variables as the parameters, such a function exists and its values on the non-empty link
diagrams are determined: this is the HOMFLY-PT polynomial.  Other rings and parameters serve for
its specialisations.

See more: cdm-vassiliev-book p.57
See more: przytycki-skein-modules-handbook p.12
See more: ohtsuki-problems-invariants p.18
Convention: the relation is `a P(L₊) - a⁻¹ P(L₋) = z P(L₀)` (`a = v⁻¹` in sources with `v⁻¹ P(L₊)`); `a`, `z` and the values of `P` lie in any commutative ring, the sources' polynomial being the case of the integer Laurent polynomials in `a` and `z`, where `P` exists and is unique on non-empty link diagrams. -/
structure IsHomflyPT {R : Type*} [CommRing R] (a : Rˣ) (z : R)
    (P : (Σ D : PD, D.Orientation) → R) : Prop where
  /-- Diagrams in the plane that differ by a relabelling or by one Reidemeister move have the
  same value. -/
  invariant : ∀ D D' : Σ D : PD, D.Orientation,
    IsPlanarPairing D.1.edge → IsPlanarPairing D'.1.edge →
    (PD.IsoCarrying D.1 D'.1 D.2.out D'.2.out ∨ ∃ τ, PD.IsOrientedReidemeisterMove τ D D') →
      P D = P D'
  /-- The round circle, with either direction, has the value `1`. -/
  unknot : ∀ D : Σ D : PD, D.Orientation, D.1.numCrossings = 0 → D.1.loops = 1 → P D = 1
  /-- The skein relation. -/
  skein : HomflySkein a z P

end LinkPoly
