/-
The products of complete functions in each degree.
-/
import Canon.Lemmas.SymmetricFunction.PowerSumBasis
import Mathlib.Analysis.Complex.Basic

/-!
# Products of complete functions

A homogeneous symmetric function is an integral combination of products of complete functions of
its degree; the factors are indexed here by distinct non-zero complex numbers, as the slopes of
the test germs are.

## Main statement

* `SkeinStructure.PlaneCurve.apply_eq_of_forall_prod_complete`.
-/

open SymmetricFunction (complete partWeight)

noncomputable section

namespace SkeinStructure.PlaneCurve

/-- Additive maps agreeing on the products of complete functions of degree `n` agree in that
degree. -/
theorem apply_eq_of_forall_prod_complete {A : Type*} [AddCommGroup A] {n : ℕ}
    (L L' : MvPolynomial ℕ ℤ →+ A)
    (h : ∀ (T : Finset ℂ) (k : ℂ → ℕ), (0 : ℂ) ∉ T → ∑ c ∈ T, k c = n →
      L (∏ c ∈ T, complete ℤ (k c)) = L' (∏ c ∈ T, complete ℤ (k c)))
    {f : MvPolynomial ℕ ℤ} (hf : f.IsWeightedHomogeneous partWeight n) : L f = L' f := by
  classical
  rw [f.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw : Finsupp.weight partWeight d = n := hf (MvPolynomial.mem_support_iff.1 hd)
  set r := MvPolynomial.coeff d f
  rw [show MvPolynomial.monomial d r = r • MvPolynomial.monomial d (1 : ℤ) by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one], map_zsmul, map_zsmul]
  congr 1
  let ι := Σ m : {m // m ∈ d.support}, Fin (d m)
  let e : ι → ℂ := fun i => ((Fintype.equivFin ι i : ℕ) : ℂ) + 1
  have he : Function.Injective e := fun i j hij =>
    (Fintype.equivFin ι).injective (Fin.ext (by exact_mod_cast add_right_cancel hij))
  let k : ℂ → ℕ := Function.extend e (fun i => i.1.1 + 1) 0
  have hk : ∀ i, k (e i) = i.1.1 + 1 := fun i => he.extend_apply _ _ i
  have := h (Finset.univ.image e) k
    (by simp [e, Nat.cast_add_one_ne_zero]) (by
      rw [Finset.sum_image he.injOn, ← hw, Finsupp.weight_apply, Finsupp.sum,
        ← Finset.sum_coe_sort d.support, Fintype.sum_sigma]
      simp [hk, partWeight])
  rw [Finset.prod_image he.injOn] at this
  suffices hp : ∏ i : ι, complete ℤ (k (e i) : ℤ) = MvPolynomial.monomial d (1 : ℤ) by
    rwa [hp] at this
  rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod, Fintype.prod_sigma,
    ← Finset.prod_coe_sort d.support]
  refine Finset.prod_congr rfl fun m _ => ?_
  simp only [hk, complete, Nat.cast_add, Nat.cast_one]
  rw [if_neg (by omega), if_neg (by omega), Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp

end SkeinStructure.PlaneCurve

end
