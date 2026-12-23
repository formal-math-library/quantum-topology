import Canon.Lemmas.Verlinde.Numbers
import Canon.Lemmas.Verlinde.TypeA1

/-!
# Verlinde numbers in genus one

In genus one the Verlinde number of `sl₂` at level `k` is the number `k + 1` of weights of the
level.

## Main results

* `Supplements.BasicLineBundle.number_genus_one`.
-/

namespace Supplements.BasicLineBundle

open QuantumGroup.CartanDatum

/-- In genus one the Verlinde number of `sl₂` at level `k` is `k + 1`. -/
theorem number_genus_one (k : ℕ) : Verlinde.number (typeA 1) k 1 = k + 1 := by
  have hmem (x : Fin 1 → ℤ) : x ∈ Verlinde.levelWeights (typeA 1) k ↔ 0 ≤ x 0 ∧ x 0 ≤ k := by
    rw [Verlinde.levelWeights, QuantumGroup.CartanDatum.levelWeights_eq_alcoveLong,
      dif_pos (Verlinde.TypeA1.alcoveLong_finite _), Set.Finite.mem_toFinset,
      Verlinde.TypeA1.mem_alcoveLong, Verlinde.TypeA1.dualCoxeterNumber_eq]
    push_cast
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
  have h (σ : {σ // σ ∈ Verlinde.levelWeights (typeA 1) k}) :
      (Verlinde.projectorTrace (typeA 1) k σ : ℂ) *
        (Verlinde.projectorTrace (typeA 1) k σ : ℂ)⁻¹ ^ 1 = 1 := by
    rw [pow_one, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2
      (Verlinde.LevelWeights.projectorTrace_pos (typeA 1) k σ.2).ne')]
  rw [Verlinde.LevelWeights.number_eq_sum, Finset.sum_congr rfl fun σ _ => h σ]
  simp [Verlinde.TypeA1.card_eq_of_mem_iff _ k hmem]

end Supplements.BasicLineBundle
