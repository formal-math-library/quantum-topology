/-
Habiro's form of the integral Melvin–Morton expansion.
-/
import Canon.Lemmas.MelvinMorton.IntegralExpansion

/-!
# Lemmas on Habiro's form of the integral Melvin–Morton expansion

Habiro writes the coloured Jones polynomials of a knot as
`J N = ∑ n < N, aₙ(q) * ∏ j ∈ {1, …, n}, (q ^ N + q ^ (-N) - q ^ j - q ^ (-j))` with Laurent
polynomials `aₙ(q)` that do not depend on `N`.  The sum of the series `aₙ(q) * σₙ` in `q - 1` and
`α²`, where `σₙ = ∏ j ∈ {1, …, n}, (α² - (q ^ j + q ^ (-j) - 2))`, is then the integral
Melvin–Morton expansion of the family.

* `MelvinMorton.cyclotomicProd`: the series `σₙ`.
* `MelvinMorton.cyclotomicSeries`: the sum of the series `aₙ(q) * σₙ`.
* `MelvinMorton.specialize_eq_of_partial_sums`: the value of the sum at
  `α² = q ^ N + q ^ (-N) - 2`.
* `MelvinMorton.coeff_zero_eq_of_partial_sums`: the part of the sum that is free of `q - 1`.
-/

namespace MelvinMorton

open PowerSeries

/-- The series `σₙ = ∏ j ∈ {1, …, n}, (α² - (q ^ j + q ^ (-j) - 2))` in the variables `q - 1` and
`α²`; with `α² = t + t⁻¹ - 2` it is the product of the `t + t⁻¹ - q ^ j - q ^ (-j)`. -/
noncomputable def cyclotomicProd (n : ℕ) : PowerSeries (PowerSeries ℤ) :=
  ∏ j ∈ Finset.range n,
    (PowerSeries.C X - PowerSeries.map (PowerSeries.C (R := ℤ)) (alphaSq (j + 1)))

/-- The partial sum `∑ n < M, aₙ(q) * σₙ`, a series in `q - 1` and `α²`. -/
noncomputable def cyclotomicPartialSum (a : ℕ → LaurentPolynomial ℤ) (M : ℕ) :
    PowerSeries (PowerSeries ℤ) :=
  ∑ n ∈ Finset.range M,
    PowerSeries.map (PowerSeries.C (R := ℤ)) (expandAtOne (a n)) * cyclotomicProd n

/-- The sum of the series `aₙ(q) * σₙ`: the coefficient of `(q - 1) ^ m * (α²) ^ i` is taken from
the partial sum of the first `m + 2 * i + 1` terms, the other terms do not contribute to it. -/
noncomputable def cyclotomicSeries (a : ℕ → LaurentPolynomial ℤ) : PowerSeries (PowerSeries ℤ) :=
  PowerSeries.mk fun m => PowerSeries.mk fun i =>
    coeff i (coeff m (cyclotomicPartialSum a (m + 2 * i + 1)))

/-- The product of two double series whose coefficients of weight less than `a`, respectively
`b`, vanish has no coefficient of weight less than `a + b`; the weight of
`(q - 1) ^ m * (α²) ^ n` is `m + 2 * n`. -/
theorem coeff_coeff_mul_of_weight {G H : PowerSeries (PowerSeries ℤ)} {a b : ℕ}
    (hG : ∀ m n, m + 2 * n < a → coeff n (coeff m G) = 0)
    (hH : ∀ m n, m + 2 * n < b → coeff n (coeff m H) = 0) (m n : ℕ) (h : m + 2 * n < a + b) :
    coeff n (coeff m (G * H)) = 0 := by
  rw [coeff_mul, map_sum]
  apply Finset.sum_eq_zero
  rintro ⟨m1, m2⟩ hm
  simp only [Finset.mem_antidiagonal] at hm
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨n1, n2⟩ hn
  simp only [Finset.mem_antidiagonal] at hn
  rcases lt_or_ge (m1 + 2 * n1) a with h1 | h1
  · rw [hG m1 n1 h1, zero_mul]
  · rw [hH m2 n2 (by omega), mul_zero]

/-- The factor `α² - (q ^ j + q ^ (-j) - 2)` has no coefficient of weight less than `2`. -/
theorem coeff_coeff_C_X_sub_of_weight (j m n : ℕ) (h : m + 2 * n < 2) :
    coeff n (coeff m (PowerSeries.C X - PowerSeries.map (PowerSeries.C (R := ℤ)) (alphaSq j))) =
      0 := by
  have hn : n = 0 := by omega
  subst hn
  rw [map_sub, map_sub, coeff_map, coeff_C, coeff_C]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [if_pos rfl, coeff_zero_X, if_pos rfl, coeff_zero_alphaSq, sub_zero]
  · have hm1 : m = 1 := by omega
    subst hm1
    rw [if_neg one_ne_zero, map_zero, if_pos rfl, coeff_one_alphaSq, sub_zero]

/-- The series `σₖ` has no coefficient of weight less than `2 * k`. -/
theorem coeff_coeff_cyclotomicProd_of_weight (k m n : ℕ) (h : m + 2 * n < 2 * k) :
    coeff n (coeff m (cyclotomicProd k)) = 0 := by
  induction k generalizing m n with
  | zero => omega
  | succ k ih =>
    rw [cyclotomicProd, Finset.prod_range_succ, ← cyclotomicProd]
    exact coeff_coeff_mul_of_weight (fun m n h => ih m n h)
      (fun m n h => coeff_coeff_C_X_sub_of_weight (k + 1) m n h) m n (by omega)

/-- A multiple of the series `σₖ` has no coefficient of weight less than `2 * k`. -/
theorem coeff_coeff_mul_cyclotomicProd_of_weight (G : PowerSeries (PowerSeries ℤ)) (k m n : ℕ)
    (h : m + 2 * n < 2 * k) : coeff n (coeff m (G * cyclotomicProd k)) = 0 :=
  coeff_coeff_mul_of_weight (a := 0) (fun _ _ h => absurd h (Nat.not_lt_zero _))
    (fun m n h => coeff_coeff_cyclotomicProd_of_weight k m n h) m n (by omega)

/-- The coefficient of `(q - 1) ^ m * (α²) ^ i` in the partial sum `∑ n < M, aₙ(q) * σₙ` is the
same for all `M` with `m + 2 * i < 2 * M`. -/
theorem coeff_coeff_cyclotomicPartialSum_eq (a : ℕ → LaurentPolynomial ℤ) {M M' m i : ℕ}
    (h : m + 2 * i < 2 * M) (h' : m + 2 * i < 2 * M') :
    coeff i (coeff m (cyclotomicPartialSum a M)) =
      coeff i (coeff m (cyclotomicPartialSum a M')) := by
  have key : ∀ L, m + 2 * i < 2 * L → coeff i (coeff m (cyclotomicPartialSum a L)) =
      ∑ n ∈ Finset.range ((m + 2 * i) / 2 + 1),
        coeff i (coeff m (PowerSeries.map (PowerSeries.C (R := ℤ)) (expandAtOne (a n)) *
          cyclotomicProd n)) := by
    intro L hL
    rw [cyclotomicPartialSum, map_sum, map_sum]
    symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro n _ hn
    rw [Finset.mem_range, not_lt] at hn
    exact coeff_coeff_mul_cyclotomicProd_of_weight _ n m i (by omega)
  rw [key M h, key M' h']

/-- The sum of the series `aₙ(q) * σₙ` agrees with the partial sum `∑ n < M, aₙ(q) * σₙ` in
the coefficients of weight less than `2 * M`. -/
theorem coeff_coeff_cyclotomicSeries (a : ℕ → LaurentPolynomial ℤ) {M m i : ℕ}
    (h : m + 2 * i < 2 * M) :
    coeff i (coeff m (cyclotomicSeries a)) = coeff i (coeff m (cyclotomicPartialSum a M)) := by
  rw [cyclotomicSeries, coeff_mk, coeff_mk]
  exact coeff_coeff_cyclotomicPartialSum_eq a (by omega) h

/-- A double series without coefficients of weight less than `d` has, at
`α² = q ^ N + q ^ (-N) - 2`, no coefficient of `(q - 1) ^ k` for `k < d`. -/
theorem coeff_specialize_eq_zero_of_weight (N : ℕ) {H : PowerSeries (PowerSeries ℤ)} {d : ℕ}
    (hd : ∀ m n, m + 2 * n < d → coeff n (coeff m H) = 0) {k : ℕ} (hk : k < d) :
    coeff k (specialize N H) = 0 := by
  rw [coeff_specialize_of_weight N H k (fun m n h => hd m n (by omega))]
  apply Finset.sum_eq_zero
  rintro ⟨m, l⟩ hp
  simp only [Finset.mem_antidiagonal] at hp
  split_ifs with hl
  · obtain ⟨j, rfl⟩ := hl
    rw [hd m ((j + j) / 2) (by omega), zero_mul]
  · rfl

/-- The value of `σₙ` at `α² = q ^ N + q ^ (-N) - 2`. -/
theorem specialize_cyclotomicProd (N n : ℕ) :
    specialize N (cyclotomicProd n) = ∏ j ∈ Finset.range n, (alphaSq N - alphaSq (j + 1)) := by
  rw [cyclotomicProd, ← specializeHom_apply, map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [map_sub, specializeHom_apply, specializeHom_apply, specialize_C_X, specialize_map_C]

/-- The series `σₙ` vanishes at `α² = q ^ N + q ^ (-N) - 2` when `1 ≤ N ≤ n`. -/
theorem specialize_cyclotomicProd_eq_zero {N n : ℕ} (hN : 1 ≤ N) (hn : N ≤ n) :
    specialize N (cyclotomicProd n) = 0 := by
  rw [specialize_cyclotomicProd]
  apply Finset.prod_eq_zero (Finset.mem_range.mpr (show N - 1 < n by omega))
  rw [Nat.sub_add_cancel hN, sub_self]

/-- The expansion at `q = 1` of the product of the `q ^ N + q ^ (-N) - q ^ j - q ^ (-j)`,
`j = 1, …, n`. -/
theorem expandAtOne_prod_sub (N n : ℕ) :
    expandAtOne (∏ j ∈ Finset.range n,
      (LaurentPolynomial.T (N : ℤ) + LaurentPolynomial.T (-(N : ℤ)) -
        LaurentPolynomial.T ((j + 1 : ℕ) : ℤ) - LaurentPolynomial.T (-((j + 1 : ℕ) : ℤ)))) =
      ∏ j ∈ Finset.range n, (alphaSq N - alphaSq (j + 1)) := by
  rw [map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [alphaSq, alphaSq, ← map_sub]
  congr 1
  ring

/-- The value of a partial sum `∑ n < M, aₙ(q) * σₙ` at `α² = q ^ N + q ^ (-N) - 2`, for
`1 ≤ N ≤ M`: the terms with `n ≥ N` vanish. -/
theorem specialize_cyclotomicPartialSum (a : ℕ → LaurentPolynomial ℤ) {N M : ℕ} (hN : 1 ≤ N)
    (hM : N ≤ M) :
    specialize N (cyclotomicPartialSum a M) = expandAtOne (∑ n ∈ Finset.range N, a n *
      ∏ j ∈ Finset.range n, (LaurentPolynomial.T (N : ℤ) + LaurentPolynomial.T (-(N : ℤ)) -
        LaurentPolynomial.T ((j + 1 : ℕ) : ℤ) - LaurentPolynomial.T (-((j + 1 : ℕ) : ℤ)))) := by
  rw [cyclotomicPartialSum, ← specializeHom_apply, map_sum, map_sum,
    ← Finset.sum_subset (Finset.range_mono hM)]
  · refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_mul, map_mul, specializeHom_apply, specializeHom_apply, specialize_map_C,
      specialize_cyclotomicProd, expandAtOne_prod_sub]
  · intro n _ hn
    rw [Finset.mem_range, not_lt] at hn
    rw [map_mul, specializeHom_apply, specializeHom_apply,
      specialize_cyclotomicProd_eq_zero hN hn, mul_zero]

/-- Habiro's form of the integral expansion: a series `F` in `q - 1` and `α²` that is the limit
of the partial sums `∑ n < M, aₙ(q) * σₙ` (it agrees with the `M`-th partial sum in the
coefficients of weight less than `2 * M`) gives at `α² = q ^ N + q ^ (-N) - 2`, `N ≥ 1`, the
finite sum of the `aₙ(q) * ∏ j ∈ {1, …, n}, (q ^ N + q ^ (-N) - q ^ j - q ^ (-j))` with
`n < N`. -/
theorem specialize_eq_of_partial_sums (a : ℕ → LaurentPolynomial ℤ)
    (F : PowerSeries (PowerSeries ℤ))
    (hF : ∀ M m i, m + 2 * i < 2 * M →
      coeff i (coeff m F) = coeff i (coeff m (cyclotomicPartialSum a M)))
    (N : ℕ) (hN : 1 ≤ N) :
    specialize N F = expandAtOne (∑ n ∈ Finset.range N, a n *
      ∏ j ∈ Finset.range n, (LaurentPolynomial.T (N : ℤ) + LaurentPolynomial.T (-(N : ℤ)) -
        LaurentPolynomial.T ((j + 1 : ℕ) : ℤ) - LaurentPolynomial.T (-((j + 1 : ℕ) : ℤ)))) := by
  ext k
  rw [← specialize_cyclotomicPartialSum a hN (le_max_left N (k + 1))]
  have hdiff : coeff k (specialize N (F - cyclotomicPartialSum a (max N (k + 1)))) = 0 := by
    apply coeff_specialize_eq_zero_of_weight N (d := 2 * max N (k + 1)) _ (by omega)
    intro m i h
    rw [map_sub, map_sub, hF _ m i h, sub_self]
  rw [← specializeHom_apply, map_sub, map_sub, sub_eq_zero, specializeHom_apply,
    specializeHom_apply] at hdiff
  exact hdiff

/-- The part free of `q - 1` of the limit of the partial sums `∑ n < M, aₙ(q) * σₙ` is the
series `∑ n, aₙ(1) * (α²) ^ n`. -/
theorem coeff_zero_eq_of_partial_sums (a : ℕ → LaurentPolynomial ℤ)
    (F : PowerSeries (PowerSeries ℤ))
    (hF : ∀ M m i, m + 2 * i < 2 * M →
      coeff i (coeff m F) = coeff i (coeff m (cyclotomicPartialSum a M))) :
    coeff 0 F = PowerSeries.mk fun i => constantCoeff (expandAtOne (a i)) := by
  ext i
  rw [hF (i + 1) 0 i (by omega), coeff_mk, cyclotomicPartialSum, map_sum, map_sum,
    Finset.sum_eq_single i]
  · rw [coeff_zero_eq_constantCoeff_apply, map_mul, cyclotomicProd, map_prod]
    have h1 : ∀ j : ℕ, constantCoeff (PowerSeries.C (X : PowerSeries ℤ) -
        PowerSeries.map (PowerSeries.C (R := ℤ)) (alphaSq (j + 1))) = X := by
      intro j
      rw [map_sub, constantCoeff_C, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
        coeff_zero_alphaSq, map_zero, sub_zero]
    rw [Finset.prod_congr rfl (fun j _ => h1 j), Finset.prod_const, Finset.card_range,
      ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      coeff_C_mul, coeff_X_pow_self, mul_one]
  · intro n _ hn
    rw [coeff_zero_eq_constantCoeff_apply, map_mul, cyclotomicProd, map_prod]
    have h1 : ∀ j : ℕ, constantCoeff (PowerSeries.C (X : PowerSeries ℤ) -
        PowerSeries.map (PowerSeries.C (R := ℤ)) (alphaSq (j + 1))) = X := by
      intro j
      rw [map_sub, constantCoeff_C, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
        coeff_zero_alphaSq, map_zero, sub_zero]
    rw [Finset.prod_congr rfl (fun j _ => h1 j), Finset.prod_const, Finset.card_range,
      ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      coeff_C_mul, coeff_X_pow, if_neg (Ne.symm hn), mul_zero]
  · intro hi
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self i)) hi

end MelvinMorton
