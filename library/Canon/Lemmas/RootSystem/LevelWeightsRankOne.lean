/-
The dominant weights of a given level of the Cartan datum of type A₁.
-/
import Canon.Lemmas.RootSystem.Highest
import Canon.Lemmas.RootSystem.LevelWeights

/-!
# Weights of a given level in rank one

The weights of level `K` of `sl₂` are the integers `0, …, K`, read as the one coordinate.
-/

namespace QuantumGroup

namespace CartanDatum

/-- A weight is of level `K` for the datum of type `A₁` when its coordinate lies in `[0, K]`. -/
theorem typeA1_mem_levelWeights_iff {K : ℕ} {x : Fin 1 → ℤ} :
    x ∈ (typeA 1).levelWeights K ↔ 0 ≤ x 0 ∧ x 0 ≤ K := by
  have hf : (typeA 1).form ![1] x = x 0 := by simp [form, typeA, ofSymm]
  have hn : (typeA 1).rootNorm ![1] = 2 := by decide
  have hp : (typeA 1).corootPairing (typeA 1).highestRoot x = x 0 := by
    rw [typeA1_highestRoot, corootPairing, hf, hn]
    exact Int.mul_ediv_cancel_left _ two_ne_zero
  rw [mem_levelWeights_iff, hp]
  exact ⟨fun h => ⟨h.2.2.1 0, h.2.2.2⟩,
    fun h => ⟨typeA1_isFiniteType_and_isIndecomposable.1,
      typeA1_isFiniteType_and_isIndecomposable.2,
      fun i => by rw [Subsingleton.elim i 0]; exact h.1, h.2⟩⟩

end CartanDatum

end QuantumGroup
