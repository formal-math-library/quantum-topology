/-
The state sum through residues of its indices at the roots of the gluing equation.
-/
import Canon.Lemmas.StateIntegral.Summand

/-!
# The state sum with reduced indices

Where the gluing equation `g(z) = 1` holds at `z = x ^ N = y ^ M`, the summands have the periods `N`
and `M`, so the state sum may be computed with the residues of `k P` modulo `N` and of `k Q`
modulo `M`, at which the summands are the closed products of the source.

## Main results

* `StateIntegral.summand_eq_closed`: the closed form of `g_k(x; q)` for `k ≥ 0`.
* `StateIntegral.stateSum_eq_sum_residues`: the state sum with reduced indices.
-/

noncomputable section

open Complex Finset

namespace StateIntegral

variable {A B M N : ℕ} {P Q : ℤ} {x y q : ℂ}

/-- The summand at a natural number in closed form. -/
theorem summand_eq_closed (k : ℕ) :
    summand A B x q k = (-x) ^ (A * k) * q ^ (A * (k * (k + 1) / 2)) /
      (∏ j ∈ range k, (1 - q ^ (j + 1) * x)) ^ B := by
  rw [summand_natCast]
  induction k with
  | zero => simp
  | succ k ih =>
    have h : (k + 1) * (k + 1 + 1) / 2 = k * (k + 1) / 2 + (k + 1) := by
      rw [show (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) by ring,
        Nat.add_mul_div_left _ _ two_pos]
    rw [prod_range_succ, ih, prod_range_succ, gluingFunction, div_mul_div_comm, mul_pow, h]
    ring

/-- Where `g(x ^ N) = 1` the summand only depends on the index modulo `N`. -/
theorem summand_eq_summand_emod (hq : IsPrimitiveRoot q N) (hN : 0 < N) (hx : x ≠ 0)
    (hx1 : x ^ N ≠ 1) (hg : gluingFunction A B (x ^ N) = 1) (k : ℤ) :
    summand A B x q k = summand A B x q (k % N) := by
  have h := summand_add_mul (A := A) (B := B) hq hN hx hx1 (k % N) (k / N)
  rwa [Int.emod_add_mul_ediv, hg, one_zpow, mul_one] at h

/-- **The state sum with reduced indices**: at a root of the gluing equation it is the sum over
`0 ≤ k < M N` of the products of the closed summands at the residues of `k P` and `k Q`. -/
theorem stateSum_eq_sum_residues (hA : 0 < A) (hB : 0 < B) (hM : 0 < M) (hN : 0 < N)
    (hMN : M.Coprime N) (hz : x ^ N = y ^ M) (hg : gluingFunction A B (x ^ N) = 1) :
    stateSum A B M N P Q x y = ∑ k ∈ range (M * N),
      summand A B x (rootOfUnity M N) ((k * P) % N) *
        summand A B y (rootOfUnity N M) ((k * Q) % M) := by
  have h0 : x ^ N ≠ 0 := fun h => by simp [h, gluingFunction, zero_pow hA.ne'] at hg
  have h1 : x ^ N ≠ 1 := fun h => by simp [h, gluingFunction, zero_pow hB.ne'] at hg
  refine sum_congr rfl fun k _ => ?_
  rw [← summand_eq_summand_emod (isPrimitiveRoot_rootOfUnity hN hMN) hN
      (fun hx => h0 (by rw [hx, zero_pow hN.ne'])) h1 hg,
    ← summand_eq_summand_emod (isPrimitiveRoot_rootOfUnity hM hMN.symm) hM
      (fun hy => h0 (by rw [hz, hy, zero_pow hM.ne'])) (hz ▸ h1) (hz ▸ hg)]

end StateIntegral

end
