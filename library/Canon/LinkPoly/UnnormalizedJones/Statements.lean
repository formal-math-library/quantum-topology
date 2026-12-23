/-
Invariance of the unnormalized Jones polynomial and its relation to the Jones polynomial:
statements.
-/
import Canon.Knot.Standard
import Canon.Diagram.Presents
import Canon.Diagram.Skein
import Canon.LinkPoly.Jones
import Canon.LinkPoly.UnnormalizedJones

/-!
# The unnormalized Jones polynomial is a link invariant

The scaled Kauffman bracket `K(D) = (-1) ^ x * q ^ (y - 2 * x) * ⟨D⟩` of a diagram of an oriented
link in `ℝ³` depends only on the link, and for a link with at least one component it is
`q + q⁻¹` times the Jones polynomial of the link with `-q` put for `t ^ (1 / 2)`.

The Jones polynomial `V(L)` of a link is read off a diagram, so a statement about `V(L)` and
`K(L)` is a statement about any two diagrams of the link, one used for each of them.
-/

open scoped Manifold

open LaurentPolynomial

namespace LinkPoly

/-- **Invariance of the scaled Kauffman bracket.**  Let `L` be an oriented link in `ℝ³` and let
`D₁`, `D₂` be two diagrams of `L`, any two.

1. The unnormalized Jones polynomials `K(D₁)` and `K(D₂)`, that is the Kauffman brackets in the
   variable `q` scaled by `(-1) ^ x * q ^ (y - 2 * x)` with `x` negative and `y` positive
   crossings, are equal; so `K` is an invariant `K(L)` of the link.
2. If `L` has at least one component, then `K(L) = (q + q⁻¹) * V(L)` with `-q` put for
   `t ^ (1 / 2)` in the Jones polynomial `V(L)`; here `K(L)` is computed from the diagram `D₁` and
   `V(L)` from the diagram `D₂`.
3. `V` is the Jones polynomial: for every skein triple of oriented diagrams
   `t⁻¹ V(L₊) - t V(L₋) = (t ^ (1 / 2) - t ^ (-1 / 2)) V(L₀)`, and `V = 1` on every diagram of
   the unknot.

Catalogue: qt-thm-invariance-of-the-kauffman-bracket-under-reidemeister-moves

First proved or stated (we believe): Kauffman (1987), State models and the Jones polynomial; Jones (1985), A polynomial invariant for knots via von Neumann algebras (skein relation).
See more: bar-natan-khovanov-2002 p.3

Convention: the unit `u` is `-q`, and `LaurentPolynomial.eval₂ (Int.castRingHom _) u` is the substitution of `-q` for the variable `t ^ (1 / 2)` of the Jones polynomial; the Jones polynomial of a link is that of any of its diagrams. -/
theorem unnormalizedJones_eq_of_isDiagramOf :
    (∀ (n : ℕ) (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
        (D₁ D₂ : Diagram.PD) (o₁ : D₁.Orientation) (o₂ : D₂.Orientation),
        D₁.IsDiagramOf o₁ L → D₂.IsDiagramOf o₂ L →
        unnormalizedJones D₁ o₁ = unnormalizedJones D₂ o₂) ∧
      (∀ (n : ℕ) (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
        (D₁ D₂ : Diagram.PD) (o₁ : D₁.Orientation) (o₂ : D₂.Orientation) (u : ℤ[T;T⁻¹]ˣ),
        0 < n → (u : ℤ[T;T⁻¹]) = -T 1 → D₁.IsDiagramOf o₁ L → D₂.IsDiagramOf o₂ L →
        unnormalizedJones D₁ o₁ =
          (T 1 + T (-1)) * eval₂ (Int.castRingHom ℤ[T;T⁻¹]) u (jones D₂ o₂)) ∧
      (∀ P M Z : Σ D : Diagram.PD, D.Orientation, Diagram.PD.IsSkeinTriple P M Z →
        T (-2) * jones P.1 P.2 - T 2 * jones M.1 M.2 = (T 1 - T (-1)) * jones Z.1 Z.2) ∧
      ∀ (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOf o Knot.unknot → jones D o = 1 := sorry

/-- **The Jones polynomial from the scaled Kauffman bracket.**  Let `L` be an oriented link in
`ℝ³` with at least one component, `V(L)` its Jones polynomial, computed from a diagram `D'`, and
`K(L)` its unnormalized Jones polynomial `(-1) ^ n₋ * q ^ (n₊ - 2 * n₋) * ⟨D⟩`, computed from a
diagram `D`.  Then `V(L)` with `-q` put for `t ^ (1 / 2)` is the quotient of `K(L)` by
`q + q⁻¹`: its product with `q + q⁻¹` is `K(L)`.

Catalogue: qt-prop-jones-polynomial-via-the-kauffman-bracket

First proved or stated (we believe): Kauffman (1987), State models and the Jones polynomial.
See more: bar-natan-khovanov-2002 p.3

Convention: the unit `u` is `-q`, and `LaurentPolynomial.eval₂ (Int.castRingHom _) u` is the substitution of `-q` for the variable `t ^ (1 / 2)`; the quotient by `q + q⁻¹` is stated as a product, which determines it because Laurent polynomials over `ℤ` have no zero divisors. -/
theorem eval₂_jones_mul_eq_unnormalizedJones
    (n : ℕ) (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (D D' : Diagram.PD) (o : D.Orientation) (o' : D'.Orientation) (u : ℤ[T;T⁻¹]ˣ)
    (hn : 0 < n) (hu : (u : ℤ[T;T⁻¹]) = -T 1) (hD : D.IsDiagramOf o L) (hD' : D'.IsDiagramOf o' L) :
    eval₂ (Int.castRingHom ℤ[T;T⁻¹]) u (jones D' o') * (T 1 + T (-1)) = unnormalizedJones D o := sorry

end LinkPoly
