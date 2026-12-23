/-
The permutations of parallels act on the homology of a cable in one way.
-/
import Canon.Lasagna.CabledKhR
import Canon.Models.StraightBraid

/-!
# The action of the permutations of parallels is unique

Every permutation of equally directed parallels is that of a braid, and every braid has its
cobordism, so that the permutations act on the homology of a cable in at most one way.

## Main results

* `StatementNotions.CabledKhR.braidsActBy_unique`: the uniqueness of the action.
* `StatementNotions.CabledKhR.factorsThroughSymmetricGroups_iff`: there is an action exactly when the
  braid cobordisms act through the symmetric groups.
-/

open scoped Manifold ContDiff DirectSum
open Metric FurtherTheory Lasagna

noncomputable section

namespace StatementNotions.CabledKhR

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {R : Type*} [CommRing R] {N : ℕ} {A : Theory R N} {T : Knot.Tube L}

/-- Braids act through the permutations of the parallels in at most one way. -/
theorem braidsActBy_unique {k : (Fin m → ℕ) × (Fin m → ℕ)}
    {ρ ρ' : (∀ i, Equiv.Perm (Fin (k.1 i)) × Equiv.Perm (Fin (k.2 i))) →*
      ∀ d : ℤ × ℤ, A.space (cable T k) d ≃ₗ[R] A.space (cable T k) d}
    (h : BraidsActBy A T k ρ) (h' : BraidsActBy A T k ρ') : ρ = ρ' := by
  ext σ d v
  obtain ⟨b, rfl⟩ := exists_cableBraid_perm σ
  obtain ⟨E, hE⟩ := exists_diagram_isBraid T b
  exact DirectSum.of_injective (β := fun p => A.space (cable T k) p) d
    ((h b E hE d v).symm.trans (h' b E hE d v))

/-- The braid action factors through the symmetric groups when there is such an action. -/
theorem factorsThroughSymmetricGroups_iff {k : (Fin m → ℕ) × (Fin m → ℕ)} :
    A.FactorsThroughSymmetricGroups T k ↔ ∃! ρ, BraidsActBy A T k ρ :=
  ⟨fun ⟨ρ, h⟩ => ⟨ρ, h, fun _ h' => braidsActBy_unique h' h⟩, fun ⟨ρ, h, _⟩ => ⟨ρ, h⟩⟩

end StatementNotions.CabledKhR

end
