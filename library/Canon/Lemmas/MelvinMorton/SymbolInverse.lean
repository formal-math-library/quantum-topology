import Canon.MelvinMorton.Symbol
import Canon.Lemmas.Vassiliev.InverseSymbol

/-!
# The symbol of the inverse of a power series invariant, as a symbol of a series

The symbol of an invariant `MM` with `MM * A = 1` is the inverse, for the convolution product,
of the symbol of `A` (`Vassiliev.isSymbolAt_convInverse`); here this is said with
`Vassiliev.IsSeriesSymbol`.
-/

open scoped Manifold

namespace Vassiliev

open Knot Jacobi

variable {R : Type*} [CommRing R]

/-- **The symbol of the inverse.** Let `A` and `MM` be power series invariants of knots in `ℝ³`
with `MM * A = 1`, the coefficient of `hⁿ` in `A` being a Vassiliev invariant of order at most
`n` for every `n`, and let the linear functional `W` on the space of closed diagrams, with value
`1` on the empty diagram, be the symbol of `A`. Then the inverse of `W` for the convolution
product is the symbol of `MM`. -/
theorem isSeriesSymbol_convInverse
    (A MM : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → PowerSeries R)
    (W : ClosedSpace R →ₗ[R] R)
    (hW : ∀ D : TangleDiagram Unit, Fintype.card D.V + Fintype.card D.L = 0 →
      W (TangleSpace.of R _ D) = 1)
    (hA : IsSeriesSymbol R A W)
    (hV : ∀ n, Link.IsVassilievOfOrderLE n fun K => PowerSeries.coeff n (A K))
    (hMM : ∀ K, MM K * A K = 1) :
    IsSeriesSymbol R MM (convInverse W) :=
  isSymbolAt_convInverse A MM W hW hA hV hMM

end Vassiliev
