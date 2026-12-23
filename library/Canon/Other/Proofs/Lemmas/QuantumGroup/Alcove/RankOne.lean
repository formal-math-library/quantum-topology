import Canon.Other.Proofs.Lemmas.QuantumGroup.PositiveRoots
import Canon.Other.Proofs.QuantumGroup.Alcove
import Canon.Other.Proofs.QuantumGroup.CartanDatum.Classical

/-!
# The fundamental alcove of `sl₂`

The alcove at `ℓ` consists of the weights `0, …, ℓ - 2`.
-/

namespace Canon.CartanDatum

open Finsupp

/-- A weight is in the alcove of `sl₂` at `ℓ` iff it is dominant and at most `ℓ - 2`. -/
lemma mem_fundamentalAlcove_typeA_one {ℓ : ℕ} {μ : Fin 1 → ℤ} :
    μ ∈ (typeA 1).fundamentalAlcove ℓ ↔ 0 ≤ μ 0 ∧ μ 0 + 2 ≤ ℓ := by
  have hlace : (typeA 1).lacingNumber = 1 := by
    simp [lacingNumber]
  have hshort : (typeA 1).IsHighestShortRoot (single 0 1) := by
    refine ⟨⟨Or.inl (by simp [positiveRoots_A1]), fun γ hγ => ?_⟩, fun γ hγ => ?_⟩
    · rw [positiveRoots_A1, Set.mem_singleton_iff] at hγ
      rw [hγ]
    · rcases hγ.1 with h | h <;> rw [positiveRoots_A1, Set.mem_singleton_iff] at h
      · exact h.le
      · intro i
        obtain rfl : γ = -single 0 1 := by rw [← h, neg_neg]
        fin_cases i
        simp
  have hwall : (typeA 1).IsAlcoveWallRoot ℓ (single 0 1) := by
    rw [IsAlcoveWallRoot, hlace, if_pos (one_dvd ℓ)]
    exact ⟨by simp [positiveRoots_A1],
      fun γ hγ => by rw [positiveRoots_A1, Set.mem_singleton_iff] at hγ; exact hγ.le⟩
  have hwall' : ∀ θ, (typeA 1).IsAlcoveWallRoot ℓ θ → θ = single 0 1 := fun θ h => by
    rw [IsAlcoveWallRoot, hlace, if_pos (one_dvd ℓ), positiveRoots_A1] at h
    exact h.1
  have hshort' : ∀ φ, (typeA 1).IsHighestShortRoot φ → φ = single 0 1 := fun φ h => by
    exact le_antisymm (hshort.2 φ h.1) (h.2 _ hshort.1)
  refine ⟨fun h => ?_, fun h => ⟨fun i => ?_, fun φ θ hφ hθ => ?_⟩⟩
  · have h0 := h.1 0
    have h1 := h.2 _ _ hshort hwall
    simp [weylVector, typeA] at h0 h1
    omega
  · fin_cases i
    simp [weylVector]
    omega
  · rw [hshort' φ hφ, hwall' θ hθ]
    simp [weylVector, typeA]
    omega

end Canon.CartanDatum
