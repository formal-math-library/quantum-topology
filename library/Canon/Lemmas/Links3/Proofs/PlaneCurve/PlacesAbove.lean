import Canon.Lemmas.ClassicalLanglands.CurveField.Descent.Place
import Mathlib.RingTheory.Valuation.Extension

/-!
# Places above a place

A place of a field extension lies over a place of the base, `CurveField.Descent.LiesOver`, exactly
if its valuation extends that of the latter in the sense of Mathlib's `Valuation.HasExtension`.

## Main results

* `Published3.Links.PlacesAbove.hasExtension_iff_liesOver`
-/

namespace Published3.Links.PlacesAbove

open AlgebraicSet CurveField.Descent

variable {k₀ K₀ k K : Type*} [Field k₀] [Field K₀] [Field k] [Field K] [Algebra k₀ K₀]
  [Algebra k K] [Algebra K₀ K]

/-- A place lies over another exactly if its valuation extends the valuation of the other. -/
theorem hasExtension_iff_liesOver (x : Place k K) (P : Place k₀ K₀) :
    P.ring.valuation.HasExtension x.ring.valuation ↔ LiesOver x P := by
  have h : (x.ring.valuation.comap (algebraMap K₀ K)).valuationSubring =
      x.ring.comap (algebraMap K₀ K) :=
    ValuationSubring.ext _ _ fun _ => x.ring.valuation_le_one_iff _
  rw [LiesOver, eq_comm, ← h, ← (Valuation.isEquiv_iff_valuationSubring _ _).trans
    (P.ring.valuationSubring_valuation.congr_left)]
  exact ⟨fun h => h.1, fun h => ⟨h⟩⟩

end Published3.Links.PlacesAbove
