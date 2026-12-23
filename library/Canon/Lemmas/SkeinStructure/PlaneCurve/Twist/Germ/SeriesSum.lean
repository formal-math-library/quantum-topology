/-
The series of a germ from a binomial expression of its Euler characteristics.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Germ

/-!
# The series of a germ by numbers of generators

When the Euler characteristics of the nested schemes over the colength `l` are sums of binomial
coefficients, as they are with `k` running through the numbers of generators of the ideals, the
series of the germ in degree `l` is the same sum of the powers `(1 - A) ^ k`.

## Main results

* `SkeinStructure.PlaneCurve.coeff_germSeries_eq_sum`: the series in degree `l`.
-/

open AlgebraicTopology
open _root_.PlaneCurve (convergentSeries nestedHilbertSpace)

noncomputable section

namespace SkeinStructure.PlaneCurve

/-- In degree `l` the series of a germ is the binomial sum with the weights `c k`. -/
theorem coeff_germSeries_eq_sum {f : convergentSeries} {l D : ℕ} {c : ℕ → ℤ}
    (h : ∀ m, eulerCharacteristic (nestedHilbertSpace f l m) =
      ∑ k ∈ Finset.range (D + 1), c k * (k.choose m : ℤ)) :
    PowerSeries.coeff l (germSeries f) =
      ∑ k ∈ Finset.range (D + 1), c k • (1 - Polynomial.X : Polynomial ℤ) ^ k := by
  have hzero : ∀ m, D < m → eulerCharacteristic (nestedHilbertSpace f l m) = 0 := fun m hm => by
    rw [h]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Nat.choose_eq_zero_of_lt (by have := Finset.mem_range.1 hk; omega)]
    simp
  rw [germSeries, PowerSeries.coeff_mk,
    finsum_eq_sum_of_support_subset _ (s := Finset.range (D + 1)) fun m hm => ?_]
  · simp only [h, Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [← Finset.smul_sum]
    congr 1
    rw [sub_eq_add_neg, add_comm (1 : Polynomial ℤ), add_pow,
      ← Finset.sum_subset (Finset.range_mono (Finset.mem_range.1 hk)) fun m _ hm => ?_]
    · refine Finset.sum_congr rfl fun m _ => ?_
      simp [mul_comm]
    · rw [Finset.mem_range, not_lt] at hm
      simp [Nat.choose_eq_zero_of_lt hm]
  · simp only [Function.mem_support, Finset.coe_range, Set.mem_Iio] at hm ⊢
    by_contra h'
    exact hm (by rw [hzero m (by omega), zero_smul])

end SkeinStructure.PlaneCurve

end
