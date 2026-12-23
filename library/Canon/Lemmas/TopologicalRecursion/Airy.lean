/-
The invariants of the Airy curve exist.
-/
import Canon.Lemmas.FurtherNotions.TopologicalRecursion.Infinity
import Canon.Lemmas.TopologicalRecursion.Existence

/-!
# The Airy curve

The curve `x = s²`, `y = s` with ramification point `0` and conjugation `s ↦ -s` is a case of the
general existence theorem for the invariants of a spectral curve of genus zero.

## Main results

* `TopologicalRecursion.Airy.isGenusZeroInvariants`: the invariants exist.
-/

noncomputable section

namespace TopologicalRecursion.Airy

open Filter

/-- The invariants of the Airy curve. -/
def invariant : ℕ → (n : ℕ) → (Fin n → ℂ) → ℂ :=
  pointInvariant (fun s => 2 * s) (fun _ => 1) {0} fun _ s => -s

/-- The invariants of the Airy curve exist. -/
theorem isGenusZeroInvariants :
    IsGenusZeroInvariants (fun s => 2 * s) (fun _ => 1) {0} (fun _ s => -s) invariant := by
  refine isGenusZeroInvariants_pointInvariant (fun a _ => by fun_prop) (fun a _ => by fun_prop)
    (fun a ha => ?_) (fun a => ?_) (fun _ _ => one_ne_zero)
    FurtherNotions.not_tendsto_two_mul_cube
  · obtain rfl := Finset.mem_singleton.1 ha
    exact ⟨neg_zero, analyticAt_id.neg, by simp, Eventually.of_forall fun z => by simp,
      by fun_prop, by simp, by simp⟩
  · simpa using fun _ => (by fun_prop : AnalyticAt ℂ (fun s : ℂ => 2 * s) a)

end TopologicalRecursion.Airy
