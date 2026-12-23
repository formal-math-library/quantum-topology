import Canon.MelvinMorton.Symbol
import Canon.Lemmas.Jacobi.ChordSpan
import Canon.Lemmas.Vassiliev.SymbolUnique

/-!
# The symbol of a power series invariant of knots is unique

A linear functional on the space of closed diagrams that has the values of the symbol of a power
series invariant on chord diagrams is determined by the invariant, and it is the symbol
`Vassiliev.seriesSymbol` of the invariant.
-/

open scoped Manifold

namespace Vassiliev

variable {R : Type*} [CommRing R]
  {f : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → PowerSeries R}
  {S S' : Jacobi.ClosedSpace R →ₗ[R] R}

/-- A power series invariant of knots has at most one symbol on the space of closed diagrams:
chord diagrams span this space, and the value of a symbol at a chord diagram is unique. -/
theorem IsSeriesSymbol.unique (h : IsSeriesSymbol R f S) (h' : IsSeriesSymbol R f S') : S = S' :=
  Jacobi.ClosedSpace.hom_ext_ofChordDiagram fun D => isSymbolAt_unique (h D) (h' D)

/-- A linear functional with the values of the symbol on chord diagrams is the symbol. -/
theorem IsSeriesSymbol.seriesSymbol_eq (h : IsSeriesSymbol R f S) : seriesSymbol f = S := by
  have hex : ∃! S : Jacobi.ClosedSpace R →ₗ[R] R, IsSeriesSymbol R f S :=
    ⟨S, h, fun S' h' => h'.unique h⟩
  rw [seriesSymbol, dif_pos hex]
  exact hex.choose_spec.1.unique h

end Vassiliev
