/-
Special values of the Jones polynomial: statements.
-/
import Canon.LinkPoly.Jones
import Canon.Diagram.Presents
import Canon.Knot.LinkingNumber
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Special values of the Jones polynomial

The value of the Jones polynomial of a link at `t = 1` and at a primitive cube root of unity, and
the formula of Murakami for its first derivative at `t = 1`.

The Jones polynomial is a Laurent polynomial in `t ^ (1 / 2)`, attached to every oriented diagram
of the link; the statements are made for all oriented diagrams of a link in `ℝ³`.  Every link in
`ℝ³` has an oriented diagram (`Diagram.PD.exists_isDiagramOf`), so they concern every link.
-/

open scoped Manifold

namespace LinkPoly

/-- Let `L` be an oriented link in `ℝ³` with `n ≥ 1` components, and let `V` be its Jones
polynomial, computed from any oriented diagram `(P, o)` of `L`; it is a Laurent polynomial in
`t ^ (1 / 2)`.  The value of `V` at `t = 1`, where `t ^ (1 / 2) = 1`, is `(-2) ^ (n - 1)`, and the
value of `V` at `t = exp (2 π i / 3)`, where `t ^ (1 / 2) = exp (4 π i / 3)`, is `1`.

Catalogue: qt-thm-special-values-of-the-jones-polynomial
First proved or stated (we believe): Jones (1985), A polynomial invariant for knots via von Neumann algebras [t=1, cube root for knots]; Lickorish, Millett (1986), Some evaluations of link polynomials [link cube root, recorded as known]. -/
theorem eval_jones_one_and_cubeRoot {n : ℕ} (hn : 1 ≤ n)
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (P : Diagram.PD) (o : P.Orientation)
    (hP : P.IsDiagramOf o L) :
    LaurentPolynomial.eval₂ (Int.castRingHom ℂ) 1 (jones P o) = (-2) ^ (n - 1) ∧
      LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
        (Units.mk0 (Complex.exp (4 * Real.pi * Complex.I / 3)) (Complex.exp_ne_zero _))
        (jones P o) = 1 :=
  sorry

/-- Let `L` be an oriented link in `ℝ³` with `n ≥ 1` components, and let `V` be its Jones
polynomial, computed from any oriented diagram `(P, o)` of `L`, with coefficient `a k` at
`t ^ (k / 2)`.  The derivative at `t = 1` of the function `t ↦ ∑ k, a k * t ^ (k / 2)` of a
positive real variable is `-3 * (-2) ^ (n - 2)` times the total linking number of `L`, the sum of
the linking numbers of the pairs of distinct components of `L`.  In particular this derivative
vanishes for a knot.

Catalogue: qt-thm-newst-068
First proved or stated (we believe): Jones (1985), A polynomial invariant for knots via von Neumann algebras (knot case); Murakami (1986), On derivatives of the Jones polynomial (links). -/
theorem deriv_jones_one {n : ℕ} (hn : 1 ≤ n)
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (P : Diagram.PD) (o : P.Orientation)
    (hP : P.IsDiagramOf o L) :
    deriv (fun t : ℝ => ∑ k ∈ (jones P o).coeff.support,
        ((jones P o).coeff k : ℝ) * t ^ ((k : ℝ) / 2)) 1 =
        -3 * (-2 : ℝ) ^ ((n : ℤ) - 2) * L.totalLinkingNumber ∧
      (n = 1 → deriv (fun t : ℝ => ∑ k ∈ (jones P o).coeff.support,
        ((jones P o).coeff k : ℝ) * t ^ ((k : ℝ) / 2)) 1 = 0) :=
  sorry

end LinkPoly
