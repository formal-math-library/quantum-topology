import Canon.MelvinMorton.UnifiedExpansion
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Cyclotomic.EvenExponential
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Cyclotomic.Symmetry
import Canon.RepresentationTheory.QuantumGroup.SlTwo.Basic

/-!
# Products of quantum integers

The falling products `{a}_n` and `∏ (q ^ i - 1)` of the proofs about Habiro's cyclotomic expansion
are the official products, and the basis `{n + 1 + k}_k {n}_k` of that expansion is the official
polynomial `MelvinMorton.sigma k` at `α² = q ^ (n + 1) + q ^ (-(n + 1)) - 2`, where `q = v ^ 2`.

## Main results

* `Published3.Links.QuantumProducts.qBraceProd_eq`: the products in `v`.
* `Published3.Links.QuantumProducts.cyclotomicProd_eq`: the products in `q`.
* `Published3.Links.QuantumProducts.cutBasis_eq_eval_sigma`: the basis of the expansion.
-/

namespace Published3.Links.QuantumProducts

open Canon

variable {R : Type*} [CommRing R] (v : Rˣ)

/-- **The falling product** `{a}_n = {a} {a - 1} ⋯ {a - n + 1}` is the official one. -/
theorem qBraceProd_eq : qBraceProd v = balancedFallingProd v := rfl

/-- **The product of the numbers `q ^ i - 1`**, `lo ≤ i < hi`, with `q = v ^ 2`, is the official
falling product of length `hi - lo` that begins at `hi - 1`. -/
theorem cyclotomicProd_eq (lo hi : ℕ) :
    cyclotomicProd v lo hi = qFallingProd (v ^ 2) ((hi : ℤ) - 1) (hi - lo) := by
  rw [cyclotomicProd, Finset.prod_Ico_eq_prod_range, ← Finset.prod_range_reflect, qFallingProd]
  refine Finset.prod_congr rfl fun k hk => ?_
  rw [qNum, ← zpow_natCast v 2, ← zpow_mul]
  have := Finset.mem_range.1 hk
  congr 4
  omega

/-- **The basis of the cyclotomic expansion** `{n + 1 + k}_k {n}_k` is the value of the official
polynomial `σₖ` at `q = v ^ 2` and `α² = q ^ (n + 1) + q ^ (-(n + 1)) - 2`. -/
theorem cutBasis_eq_eval_sigma (k n : ℕ) :
    cutBasis v k n = (MelvinMorton.sigma k).eval₂
      (LaurentPolynomial.eval₂ (Int.castRingHom R) (v ^ 2))
      ((((v ^ 2) ^ (n + 1) : Rˣ) : R) + (((v ^ 2) ^ (n + 1))⁻¹ : Rˣ) - 2) := by
  induction k with
  | zero => simp [MelvinMorton.sigma, cutBasis]
  | succ k ih =>
    have hs : MelvinMorton.sigma (k + 1) = MelvinMorton.sigma k * _ := Finset.prod_range_succ _ _
    have hp : ∀ m : ℕ, qSymmPow v (2 * ((m : ℤ) + 1)) =
        (((v ^ 2) ^ (m + 1) : Rˣ) : R) + (((v ^ 2) ^ (m + 1))⁻¹ : Rˣ) := fun m => by
      rw [qSymmPow, zpow_neg, ← pow_mul, ← zpow_natCast v (2 * (m + 1))]
      push_cast
      rfl
    rw [cutBasis_succ, ih, hs, Polynomial.eval₂_mul, hp, hp]
    congr 1
    have h2 : LaurentPolynomial.eval₂ (Int.castRingHom R) (v ^ 2) 2 = 2 := map_ofNat _ 2
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, map_sub, map_add, h2,
      LaurentPolynomial.eval₂_T, LaurentPolynomial.eval₂_T, zpow_neg, zpow_natCast]
    ring

end Published3.Links.QuantumProducts
