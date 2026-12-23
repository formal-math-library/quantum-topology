/-
Standard zeros of a field in flat charts.
-/
import Canon.Lemmas.Manifold.InteriorFlatChart
import Canon.Lemmas.Manifold.StraightChart
import Canon.Sutured.Diagram

/-!
# Standard zeros

A standard zero of index `k` has a flat chart in which the field is diagonal with `k` negative
signs.  So in every flat chart the derivative of the field at the zero has determinant `(-1) ^ k`,
and an integral curve that tends to the zero ends in a straight segment.

## Main results

* `Sutured.HasStandardZero.exists_flat`: the standard chart.
* `Sutured.HasStandardZero.exists_hasFDerivAt_flatRead`: the derivative in any flat chart.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace Sutured

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {w : ∀ q : M, TangentSpace (𝓡∂ 3) q} {p : M} {k : ℕ}

/-- The flat chart at a standard zero. -/
theorem HasStandardZero.exists_flat (h : HasStandardZero w p k) :
    ∃ Φ : PartialDiffeomorph (𝓡∂ 3) (𝓡 3) M E3 ∞,
      IsDiagonalAt w Φ p fun i => if (i : ℕ) < k then -1 else 1 := by
  obtain ⟨hint, e, he, hpe, hq⟩ := h
  refine ⟨interiorFlatChart e he, fun i => by split_ifs <;> simp, ?_, fun q hqs => ?_⟩
  · rw [interiorFlatChart_source]; exact ⟨hpe, hint⟩
  · rw [interiorFlatChart_source] at hqs
    exact hq q hqs.1

/-- In any flat chart at a standard zero of index `k` the field has a derivative of determinant
`(-1) ^ k`. -/
theorem HasStandardZero.exists_hasFDerivAt_flatRead (h : HasStandardZero w p k) (hk : k ≤ 3)
    (Ψ : PartialDiffeomorph (𝓡∂ 3) (𝓡 3) M E3 ∞) (hp : p ∈ Ψ.source) :
    ∃ G : E3 →L[ℝ] E3, HasFDerivAt (flatRead Ψ w) G (Ψ p) ∧ G.det = (-1) ^ k := by
  obtain ⟨Φ, hΦ⟩ := h.exists_flat
  obtain ⟨G, hG, hdet⟩ := hΦ.exists_hasFDerivAt_read Ψ hp
  refine ⟨G, hG, hdet.trans ?_⟩
  interval_cases k <;> simp [Fin.prod_univ_three]

end Sutured
