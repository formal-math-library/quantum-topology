import Canon.MelvinMorton.Symbol
import Canon.Jacobi.Primitive
import Canon.Jacobi.WheelDiagram

/-!
# The weight systems `S_MM` and `S_A` on the primitive space: statement

The two weight systems of the Melvin–Morton conjecture vanish on the connected closed diagrams
of degree `n` with fewer than `n` legs, and take the values `2` and `-2` on the wheels with an
even number of spokes.
-/

namespace MelvinMorton

/-- Let `S_MM` be the symbol of the highest order part of the coloured Jones polynomial and `S_A`
the symbol of the Alexander–Conway power series, both as linear functionals on the space of
closed diagrams over `ℚ`. (1) For every `n ≥ 1`, both vanish on the subspace `P_n^(n-1)` spanned
by the connected closed diagrams of degree `n` with at most `n - 1` legs. (2) For every `m ≥ 1`,
on the wheel `w_(2m)` with `2m` spokes, `S_MM` takes the value `2` and `S_A` the value `-2`.

Catalogue: qt-thm-smm-and-sa-vanish-below-top-degree-and-agree-up-to-sign-on-w
First proved or stated (we believe): Vaintrob (1997), Melvin-Morton conjecture and primitive Feynman diagrams; Chmutov (1998), A proof of the Melvin-Morton conjecture and Feynman diagrams. -/
theorem highestOrderSymbol_alexanderConwaySymbol_primitive_closedWheel :
    (∀ n : ℕ, 1 ≤ n → ∀ p ∈ Jacobi.primitiveFiltration ℚ n (n - 1),
      highestOrderSymbol p = 0 ∧ alexanderConwaySymbol p = 0) ∧
    ∀ m : ℕ, 1 ≤ m →
      highestOrderSymbol (Jacobi.closedWheel ℚ (2 * m)) = 2 ∧
        alexanderConwaySymbol (Jacobi.closedWheel ℚ (2 * m)) = -2 :=
  sorry

end MelvinMorton
