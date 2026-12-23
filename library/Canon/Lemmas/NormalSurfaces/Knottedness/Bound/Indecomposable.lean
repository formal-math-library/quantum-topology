/-
The weight of a best surface is indecomposable.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.BandDisc.BandLemma
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Decomposition
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.KComponent
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Labels.TopLayer

/-!
# Best surfaces have indecomposable weights

The band discs at the frontier of a face of a least labelling either have parallels above or are
shifted layers, so least labellings have no defect between sheets of opposite signs and name no
component of negative linear cost.  So the weight of a best surface is indecomposable.

## Main results

* `PatternedComplex.Pattern.IsBestSurface.isIndecomposable_carrierWeight`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool}

/-- **The weight of a best surface is indecomposable** in a good stage. -/
theorem IsBestSurface.isIndecomposable_carrierWeight (h : P.IsBestSurface s)
    (hG : C.IsGoodStage)
    (hN : P.IsNormal) :
    (carrier hN).IsIndecomposable (carrierWeight hN) := by
  have hbest : ∀ {t}, (t = s ∨ t = fun q => !s q) → P.IsBestSurface t := by
    rintro t (rfl | rfl)
    exacts [h, h.not]
  have hK : ∀ t, (t = s ∨ t = fun q => !s q) → ∀ (ht : P.IsCoorientation t) x₀
      (hx₀ : P.IsInwardGap t x₀),
        2 * ((lakeSegmentCount ht hx₀ : ℤ) - lakeStripCount ht hx₀) + markedSegmentCount ht hx₀ <
          4 * gapEuler ht hx₀ :=
    fun t ht' ht x₀ hx₀ => (hbest ht').lt_gapEuler hG ht hx₀
  have halt : ∀ t, (t = s ∨ t = fun q => !s q) → ∀ A, P.IsBandDisc t A →
      (∀ p, A p → P.HasParallelAbove t p) ∨
        ∀ p, ¬ A p → P.HasParallelAbove t p ∧ t (P.upperMate t p) = t p :=
    fun t ht A hA => (hbest ht).hasParallelAbove_or_of_isBandDisc hG hA
  exact h.isLeast.isIndecomposable_carrierWeight hN hG h.coorientation h.not_isNull
    (fun _ hℓ _ _ hk hpq hne => h.isLeast.labelDefect_eq_zero_of_ne hN h.coorientation
      h.not_isNull hK halt hℓ hk hpq hne)
    fun _ hℓ hw u => h.isLeast.linearCost_component_nonneg hG hN h.coorientation h.not_isNull
      hK halt hℓ hw u

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
