/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumGroup.GenericParameter
import Canon.Lemmas.SkeinStructure.Interface.PowerSum
import Canon.Lemmas.SkeinStructure.SolidTorus.Triangular

/-!
# The closed curves `A_k` are polynomials in the power sums

In characteristic zero, for a parameter `s` which is not a root of unity, the triangular relation
`[k] P_k = k A_k` modulo the `A_j`, `0 < j < k`, can be solved for `A_k`.

## Main results

* `SkeinStructure.Spanning.windingClosure_mem_adjoin_powerSum`: `A_k` is a polynomial in the
  power sums `P_j`, `j > 0`.
-/

noncomputable section

namespace SkeinStructure.Spanning

open Homfly Homfly.FramedAnnulus

variable {K : Type*} [Field K] [CharZero K] (v s : Kˣ) {z : K}
  (τ : ∀ n, SkeinAlgebra K ((1⁻¹ : Kˣ) : K) z n →ₗ[K] AnnulusAlgebra v s)
  (hτ : ∀ (n : ℕ) (w : List (Fin (n - 1) × Bool)),
    τ n (SkeinAlgebra.ofBraid _ _ (Braid.BraidGroup.mk n (FreeGroup.mk w))) = closure _ _ _ w)
  (htr : ∀ (n : ℕ) (α β : Braid.BraidGroup n),
    τ n (SkeinAlgebra.ofBraid _ _ (α * β)) = τ n (SkeinAlgebra.ofBraid _ _ (β * α)))
  (hblock : ∀ (p m : ℕ) (hp : p ≤ m) (β : Braid.BraidGroup p),
    τ (m + 1) (SkeinAlgebra.ofBraid _ _ (SkeinAlgebra.castBraid (hp.trans (Nat.le_succ m)) β *
      SkeinAlgebra.cycleBraid m p)) =
        τ p (SkeinAlgebra.ofBraid _ _ β) * windingClosure v s ((m - p : ℕ) + 1 : ℕ))
  (hs : ∀ n : ℤ, s ^ n = 1 → n = 0)

include hτ htr hblock hs in
/-- The curve `A_k` is a polynomial in the power sums, `k > 0`. -/
theorem windingClosure_mem_adjoin_powerSum {k : ℕ} (hk : 0 < k) :
    windingClosure v s (k : ℤ) ∈
      Algebra.adjoin K (Set.range fun j : {j : ℕ // 0 < j} => powerSum v s j) := by
  set A := Algebra.adjoin K (Set.range fun j : {j : ℕ // 0 < j} => powerSum v s j)
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have hlow : Algebra.adjoin K
        (Set.range fun j : Fin (k - 1) => windingClosure v s (((j : ℕ) + 1 : ℕ) : ℤ)) ≤ A := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨j, rfl⟩
      exact ih _ (by omega) (by omega)
    have hP : powerSum v s k ∈ A := Algebra.subset_adjoin ⟨⟨k, hk⟩, rfl⟩
    have hsum := Subalgebra.smul_mem A hP (QuantumGroup.qInt s (k : ℤ))
    rw [powerSum_eq_smul_sum, smul_inv_smul₀ (QuantumGroup.qInt_ne_zero s hs (by omega))] at hsum
    have hkA : (k : K) • windingClosure v s (k : ℤ) ∈ A := by
      have h := sub_mem hsum (hlow (sum_closure_crossingWord_sub_mem v s τ hτ htr hblock k))
      rwa [sub_sub_cancel] at h
    simpa [Nat.cast_ne_zero.2 hk.ne'] using Subalgebra.smul_mem A hkA (k : K)⁻¹

end SkeinStructure.Spanning
