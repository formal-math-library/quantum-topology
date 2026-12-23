import Canon.Other.Proofs.Lemmas.QuantumGroup.Exchange.SectorWord

/-!
# Vectors fixed by the word of a projection on slots

The word of a list of slots is the product of the words of a first part, shifted past the rest, and
of the rest. With all weights given it fixes what its colours and weight projections fix, and with
none it is the product of the colours.

## Main results

* `Canon.WeightRepresentation.slotWord_append`
* `Canon.WeightRepresentation.slotWord_cumulate_apply`
-/

noncomputable section

namespace Canon.WeightRepresentation

variable {I R : Type} {A : Type*} [Ring A]

/-- The word of a list in two parts. -/
theorem slotWord_append (pfx : ℕ → (I → ℤ) → A) (col : R → ℕ → A)
    (σ₂ : List (R × Option (I → ℤ))) : ∀ σ₁ : List (R × Option (I → ℤ)),
    slotWord pfx col (σ₁ ++ σ₂) = slotWord (fun m => pfx (m + σ₂.length))
      (fun r j => col r (j + σ₂.length)) σ₁ * slotWord pfx col σ₂
  | [] => (one_mul _).symm
  | (r, o) :: σ₁ => by
    simp only [List.cons_append, slotWord, slotWord_append pfx col σ₂ σ₁, List.length_append,
      mul_assoc, Nat.add_right_comm _ σ₂.length 1]

variable {K M : Type*} [CommSemiring K] [AddCommGroup M] [Module K M]
  {pfx : ℕ → (I → ℤ) → Module.End K M} {col : R → ℕ → Module.End K M} {v : M}

/-- The word with all weights given fixes what the colours and the projections on the weights of
the first places fix. -/
theorem slotWord_cumulate_apply {base : I → ℤ} : ∀ {τ : List (R × (I → ℤ))},
    (∀ r ρ τ', (r, ρ) :: τ' <:+ τ → col r τ'.length v = v ∧
      pfx (τ'.length + 1) (base + (τ'.map Prod.snd).sum + ρ) v = v) →
    slotWord pfx col (Summands.cumulate base τ) v = v
  | [], _ => rfl
  | (r, ρ) :: τ, h => by
    have hr := h r ρ τ (List.suffix_refl _)
    simp only [Summands.cumulate, slotWord, Summands.length_cumulate, Option.elim_some,
      Module.End.mul_apply]
    rw [slotWord_cumulate_apply fun r' ρ' τ' hs => h r' ρ' τ' (hs.trans (List.suffix_cons _ _)),
      hr.1, hr.2]

end Canon.WeightRepresentation

end
