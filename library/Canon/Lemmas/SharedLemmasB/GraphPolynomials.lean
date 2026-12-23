/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KLR.Algebra
import Canon.RepresentationTheory.Categorification.KLR.Algebra

/-!
# The polynomials of a graph in the rings of Khovanov and Lauda

The relations of the rings `R(ν)` of a simple graph are given by a matrix of polynomials in two
variables, over every commutative ring or over the integers.  The two matrices agree.

## Main results

* `SharedLemmasB.graphDatum_eq_map_klrQ`
-/

namespace SharedLemmasB

/-- The matrix of a graph over a commutative ring is the integral one with its coefficients
extended. -/
theorem graphDatum_eq_map_klrQ {I k : Type*} [CommRing k] (G : SimpleGraph I) (i j : I) :
    KLRAlgebra.graphDatum G i j = MvPolynomial.map (Int.castRingHom k) (G.klrQ i j) := by
  unfold KLRAlgebra.graphDatum SimpleGraph.klrQ
  split_ifs <;> simp

end SharedLemmasB
