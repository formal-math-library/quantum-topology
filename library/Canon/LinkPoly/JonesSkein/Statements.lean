/-
The skein characterization of the Jones polynomial: statement.
-/
import Canon.Knot.Standard
import Canon.Diagram.Presents
import Canon.Diagram.Skein
import Canon.LinkPoly.Jones

/-!
# The skein characterization of the Jones polynomial

The Jones polynomial of an oriented link in `ℝ³` is read off any oriented diagram of the link.  It
satisfies the skein relation `t⁻¹ J(L₊) - t J(L₋) = (t ^ (1 / 2) - t ^ (-1 / 2)) J(L₀)`, it is
`1` on the unknot, and these two properties determine it among the invariants of oriented links
with at least one component.
-/

open scoped Manifold

open LaurentPolynomial

namespace LinkPoly

/-- **The skein characterization of the Jones polynomial.**  The Jones polynomial `J` of an
oriented link in `ℝ³` is computed from an oriented diagram of the link, and is a Laurent
polynomial with integer coefficients in `t ^ (1 / 2)`.

* Every oriented link in `ℝ³` has an oriented diagram, and oriented diagrams of isotopic links
  have the same Jones polynomial.  So `J(L)` is defined for every link `L`, by any diagram of
  `L`, and is an isotopy invariant.
* (i) For every skein triple of oriented diagrams `L₊`, `L₋`, `L₀`, which are the same outside
  one crossing, positive in `L₊`, negative in `L₋` and smoothed along the orientation in `L₀`,
  `t⁻¹ J(L₊) - t J(L₋) = (t ^ (1 / 2) - t ^ (-1 / 2)) J(L₀)`.
* (ii) `J = 1` for the unknot, whatever diagram of it is used.
* (iii) Let `f` assign a Laurent polynomial to every oriented link in `ℝ³` with at least one
  component, the same one to isotopic links.  If
  `t⁻¹ f(L₊) - t f(L₋) = (t ^ (1 / 2) - t ^ (-1 / 2)) f(L₀)` whenever `L₊`, `L₋`, `L₀` are links
  with diagrams that form a skein triple, and `f` is `1` on the unknot, then `f(L) = J(L)` for
  every oriented link `L` with at least one component.

Catalogue: qt-lem-jones-skein-relation

First proved or stated (we believe): Jones (1985), A polynomial invariant for knots via von Neumann algebras; Kauffman (1987), State models and the Jones polynomial (bracket form).
See more: cdm-vassiliev-book p.48
See more: ohtsuki-problems-invariants p.8

Convention: the variable `T` is `t ^ (1 / 2)`, so `T (-2)` is `t⁻¹` and `T 2` is `t`; `f n` is `f` on the links with `n + 1` components, so `f` lives on the links with at least one component. -/
theorem jones_skein_characterization :
    (∀ (n : ℕ) (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n),
        ∃ (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOf o L) ∧
      (∀ (n : ℕ) (L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (D D' : Diagram.PD)
        (o : D.Orientation) (o' : D'.Orientation), L.IsotopicB L' →
        D.IsDiagramOf o L → D'.IsDiagramOf o' L' → jones D o = jones D' o') ∧
      (∀ P M Z : Σ D : Diagram.PD, D.Orientation, Diagram.PD.IsSkeinTriple P M Z →
        T (-2) * jones P.1 P.2 - T 2 * jones M.1 M.2 = (T 1 - T (-1)) * jones Z.1 Z.2) ∧
      (∀ (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOf o Knot.unknot → jones D o = 1) ∧
      ∀ f : (n : ℕ) → Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1) → ℤ[T;T⁻¹],
        (∀ (n : ℕ) (L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)),
          L.IsotopicB L' → f n L = f n L') →
        (∀ P M Z : Σ D : Diagram.PD, D.Orientation, Diagram.PD.IsSkeinTriple P M Z →
          ∀ (n m : ℕ) (Lp Lm : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1))
            (L0 : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (m + 1)),
            P.1.IsDiagramOf P.2 Lp → M.1.IsDiagramOf M.2 Lm → Z.1.IsDiagramOf Z.2 L0 →
            T (-2) * f n Lp - T 2 * f n Lm = (T 1 - T (-1)) * f m L0) →
        f 0 Knot.unknot = 1 →
        ∀ (n : ℕ) (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)) (D : Diagram.PD)
          (o : D.Orientation), D.IsDiagramOf o L → f n L = jones D o := sorry

end LinkPoly
