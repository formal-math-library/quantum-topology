/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.Proofs.IsotopyInvariance

/-!
# The homology of a braid under a Markov move

## Main result

* `FurtherTheory.nonempty_unshiftedHypercohomology_markov`: a crossing with a new last strand does
  not change the spaces `ℍ^k(β)`, and the inverse of a crossing raises `k` by one.
-/

open Braid FurtherNotions.OblomkovRozansky

noncomputable section

namespace FurtherTheory

/-- **The Markov move.**  A crossing with a new last strand does not change the spaces `ℍ^k(β)`. An
inverse crossing makes `ℍ^(k+1)` out of `ℍ^k`, moves the parity and takes two from the weight of
`q`, and then `ℍ^0` vanishes. -/
theorem nonempty_unshiftedHypercohomology_markov {m : ℕ} (β : BraidGroup (m + 1)) (ε : ZMod 2)
    (i j : ℤ) :
    (∀ k, Nonempty (unshiftedHypercohomology
      (BraidGroup.inclSucc (m + 1) β * BraidGroup.σ (Fin.last m)) k ε (i, j) ≃ₗ[ℂ]
        unshiftedHypercohomology β k ε (i, j))) ∧
    (∀ k, Nonempty (unshiftedHypercohomology
      (BraidGroup.inclSucc (m + 1) β * (BraidGroup.σ (Fin.last m))⁻¹) (k + 1) (ε + 1)
        (i - 2, j) ≃ₗ[ℂ] unshiftedHypercohomology β k ε (i, j))) ∧
    Subsingleton (unshiftedHypercohomology
      (BraidGroup.inclSucc (m + 1) β * (BraidGroup.σ (Fin.last m))⁻¹) 0 ε (i, j)) := by
  obtain ⟨h1, h2, h3⟩ := nonempty_braidHypercohomology_kink β
  have e1 := BraidGroup.toAdd_exponentSum_inclSucc_mul_σ m β
  have e2 := BraidGroup.toAdd_exponentSum_inclSucc_mul_σ_inv m β
  refine ⟨fun k => ?_, fun k => ?_, ?_⟩
  · have h := nonempty_unshiftedHypercohomology_kink (d := 0) (by simp) (e1.trans (by simp)) h1
      k ε i j
    rw [show i - 2 * ((0 : ℕ) : ℤ) = i by simp, add_zero ε] at h
    exact h.map LinearEquiv.symm
  · have h := nonempty_unshiftedHypercohomology_kink (d := 1) (by simp)
      (e2.trans (by push_cast; ring)) h2 k ε i j
    rw [show i - 2 * ((1 : ℕ) : ℤ) = i - 2 by simp] at h
    exact h.map LinearEquiv.symm
  · obtain ⟨a⟩ := nonempty_weight_equiv (n := m + 1 + 1) (BraidGroup.inclSucc (m + 1) β *
      (BraidGroup.σ (Fin.last m))⁻¹) 0 ε i j
    exact a.toEquiv.subsingleton_congr.2 (h3 0 one_pos _ _ ε)

end FurtherTheory

end
