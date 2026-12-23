/-
A bound for the total variation of a map of the unit interval.
-/
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Topology.UnitInterval

/-!
# Total variation of maps of the unit interval that do not stretch too much

A map `f` of the unit interval into a space with a distance such that the distance of `f s` and
`f t` is at most `K (t - s)` has total variation at most `K`.

## Main results

* `eVariationOn_univ_le_of_edist_le`: the statement above.
-/

open Set unitInterval

variable {X : Type*} [PseudoEMetricSpace X]

/-- A map `f` of the unit interval with `edist (f t) (f s) ≤ K (t - s)` for `s ≤ t` has total
variation at most `K`. -/
theorem eVariationOn_univ_le_of_edist_le {f : I → X} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ s t : I, s ≤ t → edist (f t) (f s) ≤ ENNReal.ofReal (K * ((t : ℝ) - s))) :
    eVariationOn f univ ≤ ENNReal.ofReal K := by
  refine iSup_le fun p => ?_
  obtain ⟨k, u, hu, -⟩ := p
  calc ∑ i ∈ Finset.range k, edist (f (u (i + 1))) (f (u i))
      ≤ ∑ i ∈ Finset.range k, ENNReal.ofReal (K * ((u (i + 1) : ℝ) - u i)) :=
        Finset.sum_le_sum fun i _ => h _ _ (hu (Nat.le_succ i))
    _ = ENNReal.ofReal (∑ i ∈ Finset.range k, K * ((u (i + 1) : ℝ) - u i)) :=
        (ENNReal.ofReal_sum_of_nonneg fun i _ =>
          mul_nonneg hK (sub_nonneg.2 (hu (Nat.le_succ i)))).symm
    _ = ENNReal.ofReal (K * ((u k : ℝ) - u 0)) := by
        rw [← Finset.mul_sum, Finset.sum_range_sub (fun i => (u i : ℝ))]
    _ ≤ ENNReal.ofReal K :=
        ENNReal.ofReal_le_ofReal (by nlinarith [(u k).2.2, (u 0).2.1])
