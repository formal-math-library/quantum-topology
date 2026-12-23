/-
The Cartan data of type `A` are those of simple Lie algebras.
-/
import Canon.Lemmas.RootSystem.RootNormTable
import Canon.Lemmas.RootSystem.TypeAFinite
import Canon.QuantumInvariant.WeightForm

/-!
# The Cartan data of type `A` are simple

## Main results

* `QuantumGroup.CartanDatum.isSimple_typeA`: type `A_n`, `n ≥ 1`, is a simple Cartan datum.
-/

namespace QuantumGroup

namespace CartanDatum

/-- Type `A_n`, for `n ≥ 1`, is the Cartan datum of a simple Lie algebra. -/
theorem isSimple_typeA {n : ℕ} (hn : 1 ≤ n) : (typeA n).IsSimple := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact ⟨isFiniteType_typeA (m + 1), isIndecomposable_of_cartan_eq_A rfl, 0, rfl⟩

end CartanDatum

end QuantumGroup
