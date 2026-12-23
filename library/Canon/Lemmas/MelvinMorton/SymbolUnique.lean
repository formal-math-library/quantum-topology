import Canon.Lemmas.MelvinMorton.SymbolValues

/-!
# The weight system `S_A` as the only symbol of the Alexander–Conway power series

The Alexander–Conway power series of knots has exactly one symbol on the space of closed diagrams.

## Main result

* `MelvinMorton.eq_alexanderConwaySymbol_iff`.
-/

open scoped Manifold

namespace MelvinMorton

/-- `MelvinMorton.alexanderConwaySymbol` is the symbol of the Alexander–Conway power series `A` of
knots: it is the only linear functional on closed diagrams whose value on every chord diagram `D`
with `n` chords is the value at `D` of the symbol of the coefficient of `hⁿ` in `A`.  The series
enters through its values on the closures of braid words, and every knot is such a closure. -/
theorem eq_alexanderConwaySymbol_iff
    {A : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → PowerSeries ℚ}
    (hA : ∀ K (n : ℕ) [NeZero n] (w : List (Fin (n - 1) × Bool)),
      Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) K →
        A K = alexanderConwaySeries (Braid.BraidGroup.mk n (FreeGroup.mk w)))
    {S : Jacobi.ClosedSpace ℚ →ₗ[ℚ] ℚ} :
    S = alexanderConwaySymbol ↔ ∀ D : ChordDiagram.OnCircles 1,
      Vassiliev.IsSymbolAt (fun K => PowerSeries.coeff D.order (A K)) D
        (S (Jacobi.TangleSpace.of ℚ _ (Jacobi.ofChordDiagram D))) := by
  have h : Vassiliev.IsSeriesSymbol ℚ A alexanderConwaySymbol := by
    rw [alexanderConwaySymbol_eq_conwayWeight]
    rintro ⟨S, w, hw, rfl⟩
    have h := isSymbolAt_coeff_of_forall_isClosure hA hw
    rwa [← Jacobi.conwayWeight_ofChordDiagram ℚ hw] at h
  exact ⟨fun hS => hS ▸ h, fun hS => Vassiliev.IsSeriesSymbol.unique hS h⟩

end MelvinMorton
