import Canon.Lemmas.Quantum.NLTS.Expander.Mixing
import Canon.Lemmas.Quantum.NLTS.Tanner.Counting

/-!
# Small-set mixing of left and right translations

A mixing family of group elements gives, acting by left multiplication, and with its inverses
acting by right multiplication, two families of permutations that mix small sets.

## Main results

* `Quantum.NLTS.exists_smallSetMixing_pair`: both families, with arbitrarily small constant.
-/

open Finset QuantumTanner

namespace Quantum.NLTS

/-- For every `ε > 0` and `r₀` there is `r ≥ r₀` such that in arbitrarily large groups there are
`4 r` labels that act on the left, and `4 r` that act on the right, mixing sets of at most `ε |G|`
vertices with constant `4 r ε`. -/
theorem exists_smallSetMixing_pair (ε : ℝ) (hε : 0 < ε) (r₀ : ℕ) :
    ∃ r, r₀ ≤ r ∧ ∀ N : ℕ, ∃ (G : Type) (_ : Group G) (_ : Fintype G) (_ : DecidableEq G),
      N ≤ Fintype.card G ∧ ∃ α β : Fin (4 * r) → G,
        SmallSetMixing (fun a g => α a * g) (ε * Fintype.card G) ((4 * r : ℕ) * ε) ∧
        SmallSetMixing (fun b g => g * β b) (ε * Fintype.card G) ((4 * r : ℕ) * ε) := by
  obtain ⟨r, hr, h⟩ := _root_.NLTS.Expander.exists_mixing_families ε hε r₀
  refine ⟨r, hr, fun N => ?_⟩
  obtain ⟨G, _, _, _, hN, α, hα⟩ := h N
  have key : ∀ P Q : Finset G, (P.card : ℝ) ≤ ε * Fintype.card G →
      (Q.card : ℝ) ≤ ε * Fintype.card G →
      (#((P ×ˢ (univ : Finset (Fin (4 * r)))).filter fun x => α x.2 * x.1 ∈ Q) : ℝ) ≤
        (4 * r : ℕ) * ε * (P.card + Q.card) := by
    intro P Q hP hQ
    refine (hα P Q).trans ?_
    have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
    have h1 : (P.card : ℝ) * Q.card / Fintype.card G ≤ ε * Q.card := by
      rw [div_le_iff₀ hG]
      calc (P.card : ℝ) * Q.card ≤ ε * Fintype.card G * Q.card := by gcongr
        _ = ε * Q.card * Fintype.card G := by ring
    have h2 : Real.sqrt ((P.card : ℝ) * Q.card) ≤ ((P.card : ℝ) + Q.card) / 2 :=
      Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [sq_nonneg ((P.card : ℝ) - Q.card)]⟩
    have h3 : (P.card : ℝ) * Q.card / Fintype.card G ≤ ε * P.card := by
      rw [div_le_iff₀ hG]
      calc (P.card : ℝ) * Q.card ≤ P.card * (ε * Fintype.card G) := by gcongr
        _ = ε * P.card * Fintype.card G := by ring
    rw [mul_assoc ((4 * r : ℕ) : ℝ)]
    gcongr
    nlinarith [mul_le_mul_of_nonneg_left h2 hε.le]
  refine ⟨G, inferInstance, inferInstance, inferInstance, hN, α, fun b => (α b)⁻¹, key,
    fun P Q hP hQ => ?_⟩
  have hcard : ∀ S : Finset G, #(S.map (Equiv.inv G).toEmbedding) = S.card := fun S => card_map _
  have h := key (P.map (Equiv.inv G).toEmbedding) (Q.map (Equiv.inv G).toEmbedding)
    (by rwa [hcard]) (by rwa [hcard])
  rw [hcard, hcard] at h
  refine le_trans (le_of_eq (congrArg Nat.cast ?_)) h
  refine card_equiv ((Equiv.inv G).prodCongr (Equiv.refl (Fin (4 * r)))) fun x => ?_
  simp [Equiv.inv]

end Quantum.NLTS
