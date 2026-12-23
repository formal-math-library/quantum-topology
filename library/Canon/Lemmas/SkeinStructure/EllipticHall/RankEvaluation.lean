/-
The principal specialisation at a rank as the value at the point `t^(-ρ)`.
-/
import Canon.DAHA.TypeA.Operators
import Canon.Lemmas.SkeinStructure.Interface.Macdonald
import Canon.Lemmas.SymmetricFunction.CompleteFunctions
import Canon.Lemmas.SymmetricFunction.PowerSumBasis
import Canon.SymmetricFunction.Macdonald

/-!
# Evaluation in finitely many variables

In `N = n + 1` variables the symmetric functions map to the symmetric Laurent polynomials, `h_k`
to the complete function of the variables.  A function of degree `D` has at `t^(-ρ)` the value of
its principal specialisation at `a = t^N` times `t^(-n D / 2)`.

## Main results

* `SkeinStructure.principalSpecialization_eval_rank`: the comparison of the two evaluations.
-/

noncomputable section

namespace SkeinStructure

open MvPolynomial SymmetricFunction DAHA.TypeA

variable {K : Type*} [Field K] {n : ℕ}

/-- The complete function of the variables at the point `t^(-ρ)`, times `t^(n k / 2)`, is
`∏ (1 - t^(N + i)) / (1 - t^(i + 1))`. -/
theorem rhoScalar_completeHom (v : Kˣ) (hv : ∀ k : ℕ, 0 < k → ((v : K) ^ 2) ^ k ≠ 1) (k : ℕ) :
    (v : K) ^ (n * k) *
        JacobiTrudi.completeHom (fun j : Fin (n + 1) => ((v ^ (2 * (j : ℤ) - n) : Kˣ) : K)) k =
      ∏ i ∈ Finset.range k,
        (1 - ((v : K) ^ 2) ^ (n + 1) * ((v : K) ^ 2) ^ i) *
          (1 - ((v : K) ^ 2) ^ (i + 1))⁻¹ := by
  have hv0 : (v : K) ≠ 0 := v.ne_zero
  have hpts : (fun j : Fin (n + 1) => ((v ^ (2 * (j : ℤ) - n) : Kˣ) : K)) =
      fun a : Fin (n + 1) => ((v ^ (2 * (a : ℤ) + 1 - (n + 1 : ℕ)) : Kˣ) : K) := by
    funext a
    congr 2
    push_cast
    ring
  have hbr : ∀ a : ℕ, ((v ^ (a : ℤ) : Kˣ) : K) - ((v ^ (-(a : ℤ)) : Kˣ) : K) =
      -((v : K) ^ a)⁻¹ * (1 - ((v : K) ^ 2) ^ a) := fun a => by
    simp only [zpow_neg, zpow_natCast, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
    rw [← pow_mul, two_mul, pow_add]
    field_simp
    ring
  have h := JacobiTrudi.completeHom_zpow_mul_prod v (n + 1) k
  rw [← hpts] at h
  simp only [← Nat.cast_add_one, ← Nat.cast_add, hbr] at h
  have hq : ∀ i : ℕ, -((v : K) ^ (n + 1 + i))⁻¹ * (1 - ((v : K) ^ 2) ^ (n + 1 + i)) =
      ((v : K) ^ n)⁻¹ * ((1 - ((v : K) ^ 2) ^ (n + 1) * ((v : K) ^ 2) ^ i) *
        (1 - ((v : K) ^ 2) ^ (i + 1))⁻¹) *
          (-((v : K) ^ (i + 1))⁻¹ * (1 - ((v : K) ^ 2) ^ (i + 1))) := fun i => by
    have := sub_ne_zero.2 (hv (i + 1) i.succ_pos).symm
    rw [← pow_add, show n + 1 + i = n + (i + 1) by omega, pow_add (v : K) n (i + 1)]
    field_simp
  rw [Finset.prod_congr rfl fun i _ => hq i,
    Finset.prod_mul_distrib (f := fun i : ℕ => ((v : K) ^ n)⁻¹ *
      ((1 - ((v : K) ^ 2) ^ (n + 1) * ((v : K) ^ 2) ^ i) * (1 - ((v : K) ^ 2) ^ (i + 1))⁻¹))] at h
  have h' := mul_right_cancel₀ (Finset.prod_ne_zero_iff.2 fun i _ =>
    mul_ne_zero (neg_ne_zero.2 (inv_ne_zero (pow_ne_zero _ hv0)))
      (sub_ne_zero.2 (hv (i + 1) i.succ_pos).symm)) h
  rw [h', Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, inv_pow, ← pow_mul,
    ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hv0), one_mul]

/-- **The principal specialisation at a rank.**  For the map `h_k ↦ h_k(X_1, …, X_N)` the value
at `a = t^N`, `t = v²`, of a function of degree `D` is `v^(n D)` times the value of its image at
`t^(-ρ)`. -/
theorem principalSpecialization_eval_rank (v : Kˣ)
    (hv : ∀ k : ℕ, 0 < k → ((v : K) ^ 2) ^ k ≠ 1) (φ : MvPolynomial ℕ K →ₐ[K] Laurent K n)
    (hφ : ∀ m, φ (X m) =
      JacobiTrudi.completeHom (fun j : Fin (n + 1) => mon (eps j)) (m + 1))
    {f : MvPolynomial ℕ K} {D : ℕ} (hf : IsWeightedHomogeneous partWeight f D) :
    (principalSpecialization ((v : K) ^ 2) (Polynomial.X : Polynomial K) f).eval
        (((v : K) ^ 2) ^ (n + 1)) =
      (v : K) ^ (n * D) * evalRho v (φ f) := by
  have hX : ∀ m, Polynomial.eval (((v : K) ^ 2) ^ (n + 1))
      (principalSpecialization ((v : K) ^ 2) (Polynomial.X : Polynomial K) (X m)) =
        (v : K) ^ (n * partWeight m) * evalRho v (φ (X m)) := fun m => by
    have hρ : ∀ j : Fin (n + 1),
        evalRho v (mon (eps j) : Laurent K n) = ((v ^ (2 * (j : ℤ) - n) : Kˣ) : K) := fun j => by
      simp [evalRho, mon, rhoScalar, eps, Pi.single_apply]
    have hmap := JacobiTrudi.map_completeHom (evalRho v : Laurent K n →ₐ[K] K).toRingHom
      (fun j : Fin (n + 1) => mon (eps j)) (m + 1)
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hρ] at hmap
    rw [hφ, hmap, partWeight, rhoScalar_completeHom v hv]
    simp [principalSpecialization_X, Polynomial.eval_prod]
  classical
  conv_lhs => rw [f.as_sum]
  conv_rhs => rw [f.as_sum]
  simp only [map_sum, Polynomial.eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw : ∑ m ∈ d.support, partWeight m * d m = D := by
    rw [← hf (mem_support_iff.1 hd), Finsupp.weight_apply, Finsupp.sum]
    exact Finset.sum_congr rfl fun m _ => mul_comm _ _
  rw [monomial_eq, Finsupp.prod, ← MvPolynomial.algebraMap_eq, map_mul, map_prod, map_mul,
    map_mul, map_prod, map_prod, AlgHom.commutes, AlgHom.commutes, AlgHom.commutes,
    Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.algebraMap_eq, Polynomial.eval_C,
    ← hw, Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum, mul_left_comm, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun m _ => ?_
  rw [map_pow, Polynomial.eval_pow, hX, mul_pow, ← pow_mul, mul_assoc, map_pow, map_pow]

end SkeinStructure
