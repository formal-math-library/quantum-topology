import Canon.Lemmas.MelvinMorton.SymbolValues

/-!
# The weight system `S_MM` from its values on chord diagrams

## Main results

* `MelvinMorton.eq_highestOrderSymbol_iff`: `S_MM` is the linear functional whose values on chord
  diagrams are those of the symbols of the coefficients of `MM`.
-/

namespace MelvinMorton

/-- **`S_MM` is the symbol of the highest order part of the coloured Jones polynomial**: the only
linear functional on closed diagrams whose value on every chord diagram of order `n` is the value of
the symbol of the coefficient of `hⁿ`. -/
theorem eq_highestOrderSymbol_iff (S : Jacobi.ClosedSpace ℚ →ₗ[ℚ] ℚ) :
    S = highestOrderSymbol ↔ ∀ D : ChordDiagram.OnCircles 1, Vassiliev.IsSymbolAt
      (fun K => PowerSeries.coeff D.order (Braid.closureValue highestOrderPart K)) D
      (S (Jacobi.TangleSpace.of ℚ _ (Jacobi.ofChordDiagram D))) := by
  have h := isSeriesSymbol_convInverse_conwayWeight
  rw [← highestOrderSymbol_eq_convInverse] at h
  exact ⟨fun e => e ▸ h, fun hS => Vassiliev.IsSeriesSymbol.unique hS h⟩

end MelvinMorton
