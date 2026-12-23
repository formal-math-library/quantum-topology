import Canon.MelvinMorton.Symbol
import Canon.Lemmas.Jacobi.ConwayWeight
import Canon.Lemmas.Vassiliev.SeriesSymbol
import Canon.Lemmas.MelvinMorton.ClosureValue
import Canon.Lemmas.MelvinMorton.ConwaySymbol
import Canon.Lemmas.Jacobi.ConvInverseConnected
import Canon.Lemmas.MelvinMorton.SymbolInverse

/-!
# The weight systems `S_A` and `S_MM` as explicit functionals

The symbol of the Alexander–Conway power series is the state sum `Jacobi.conwayWeight` on the
space of closed diagrams, and the symbol of the part of highest order of the coloured Jones
polynomial is its inverse for the convolution product; on connected diagrams the second is minus
the first.

## Main results

* `MelvinMorton.isSeriesSymbol_conwayWeight`: the state sum is a symbol of the Alexander–Conway
  power series.
* `MelvinMorton.alexanderConwaySymbol_eq_conwayWeight`: `S_A` is the state sum.
* `MelvinMorton.highestOrderSymbol_eq_convInverse`: `S_MM` is the inverse of the state sum for
  the convolution product.
* `MelvinMorton.highestOrderSymbol_of_mem_primitiveFiltration`: `S_MM = - S_A` on the span of
  the connected diagrams.
-/

open scoped Manifold

namespace MelvinMorton

/-- The state sum `Jacobi.conwayWeight` is a symbol of the Alexander–Conway power series of
knots: on a chord diagram it is `1` or `0` according to whether smoothing all the chords leaves
one circle, which is the symbol of the coefficient of the power series. -/
theorem isSeriesSymbol_conwayWeight :
    Vassiliev.IsSeriesSymbol ℚ
      (Braid.closureValue alexanderConwaySeriesOfWord) (Jacobi.conwayWeight ℚ) := by
  rintro ⟨S, w, hw, rfl⟩
  have h := isSymbolAt_coeff_of_forall_isClosure
    (A := Braid.closureValue alexanderConwaySeriesOfWord)
    (fun _ _ _ _ h => closureValue_alexanderConwaySeries h) hw
  rw [← Jacobi.conwayWeight_ofChordDiagram ℚ hw] at h
  exact h

/-- The weight system `S_A` is the state sum `Jacobi.conwayWeight`. -/
theorem alexanderConwaySymbol_eq_conwayWeight : alexanderConwaySymbol = Jacobi.conwayWeight ℚ := by
  rw [alexanderConwaySymbol_eq_seriesSymbol_closureValue]
  exact isSeriesSymbol_conwayWeight.seriesSymbol_eq

/-- The inverse of the state sum for the convolution product is a symbol of the highest order
part of the coloured Jones polynomial of knots. -/
theorem isSeriesSymbol_convInverse_conwayWeight :
    Vassiliev.IsSeriesSymbol ℚ (Braid.closureValue highestOrderPart)
      (Jacobi.convInverse (Jacobi.conwayWeight ℚ)) :=
  Vassiliev.isSeriesSymbol_convInverse _ _ (Jacobi.conwayWeight ℚ)
    (Jacobi.conwayWeight_of_card_eq_zero ℚ) isSeriesSymbol_conwayWeight
    (isVassilievOfOrderLE_coeff_of_forall_isClosure
      fun _ _ _ _ h => closureValue_alexanderConwaySeries h)
    closureValue_highestOrderPart_mul

/-- The weight system `S_MM` is the inverse of the state sum `Jacobi.conwayWeight` for the
convolution product. -/
theorem highestOrderSymbol_eq_convInverse :
    highestOrderSymbol = Jacobi.convInverse (Jacobi.conwayWeight ℚ) :=
  isSeriesSymbol_convInverse_conwayWeight.seriesSymbol_eq

/-- On the class of a connected closed diagram, `S_MM` is minus the state sum. -/
theorem highestOrderSymbol_of_connected (D : Jacobi.TangleDiagram Unit)
    (hD : D.graph.Connected) :
    highestOrderSymbol (Jacobi.TangleSpace.of ℚ _ D) =
      - Jacobi.conwayWeight ℚ (Jacobi.TangleSpace.of ℚ _ D) := by
  rw [highestOrderSymbol_eq_convInverse]
  exact Jacobi.convInverse_of_connected _ (Jacobi.conwayWeight_of_card_eq_zero ℚ) D hD

/-- On the terms of the primitive filtration, spanned by connected diagrams, `S_MM` is minus the
state sum. -/
theorem highestOrderSymbol_of_mem_primitiveFiltration {n j : ℕ} {p : Jacobi.ClosedSpace ℚ}
    (hp : p ∈ Jacobi.primitiveFiltration ℚ n j) :
    highestOrderSymbol p = - Jacobi.conwayWeight ℚ p := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
  · rintro _ ⟨D, hD, -, -, rfl⟩
    exact highestOrderSymbol_of_connected D hD
  · simp
  · intro x y _ _ hx hy
    rw [map_add, map_add, hx, hy, neg_add]
  · intro c x _ hx
    rw [map_smul, map_smul, hx, smul_neg]

end MelvinMorton
