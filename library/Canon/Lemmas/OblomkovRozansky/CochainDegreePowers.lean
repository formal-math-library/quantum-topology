/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.FactorisationCech
import Canon.Lemmas.OblomkovRozansky.RationalWeights

/-!
# Weights of degrees next to one

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `OblomkovRozansky.cochainDegree_mul_degreeCharacter_zpow`.
-/

noncomputable section

open MatrixFactorization

namespace OblomkovRozansky

variable {n ℓ : ℕ}

/-- A power of the weight of the differential shifts the degree `t` and the parity. -/
theorem cochainDegree_mul_degreeCharacter_zpow (q t : ℤ) (ε : ZMod 2) (j : ℤ) :
    cochainDegree n ℓ q t ε * MatrixFactorization.degreeCharacter n ℓ (-1) ^ j =
      cochainDegree n ℓ q (t - j) (ε + j) := by
  refine MonoidHom.ext fun x => ?_
  obtain ⟨⟨τ, a, b⟩, u⟩ := x
  refine Units.ext ?_
  have hb : (b : ℂ) ^ (-1 - (t - j)) = (b : ℂ) ^ (-1 - t) * (b : ℂ) ^ j := by
    rw [← zpow_add₀ b.ne_zero]; congr 1; ring
  have hε : (((u : ℤ) : ℂ)) ^ ((ε + (j : ZMod 2)).val + 1) =
      ((u : ℤ) : ℂ) ^ (ε.val + 1) * (((u : ℤ) : ℂ)⁻¹) ^ j := by
    rcases Int.units_eq_one_or u with rfl | rfl
    · simp
    · have hp : Even (((ε + (j : ZMod 2)).val : ℤ) + 1 - ((ε.val : ℤ) + 1 + j)) := by
        rw [even_iff_two_dvd, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl,
          ← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        ring
      have h0 : (-1 : ℂ) ≠ 0 := by norm_num
      obtain ⟨m, hm⟩ := hp
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, inv_neg, inv_one]
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ h0,
        show (((ε + (j : ZMod 2)).val + 1 : ℕ) : ℤ) = ((ε.val + 1 : ℕ) : ℤ) + j + (m + m) by
          push_cast; omega,
        zpow_add₀ h0 (_ + _) (m + m), show (-1 : ℂ) ^ (m + m) = 1 from Even.neg_one_zpow ⟨m, rfl⟩,
        mul_one]
  simp [cochainDegree, MatrixFactorization.degreeCharacter, hb, hε, mul_zpow]
  ring

end OblomkovRozansky

end
