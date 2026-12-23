/-
Tests for the `z`-expansion of the reduced coloured Jones polynomials of a knot.
-/
import Canon.MelvinMorton.ZExpansion
import Canon.MelvinMorton.ReducedExpansion.Sanity
import Canon.Lemmas.MelvinMorton.ReducedExpansionValues
import Canon.Lemmas.MelvinMorton.ZSeries

/-!
# Tests for `MelvinMorton.zExpansion`

* The series `S(z) = 2 log(√(1 + z²/4) + z/2)` and `B(h) = h / log(1 + h)`: first coefficients,
  `S'(z)² (1 + z²/4) = 1`, `log(1 + h) B(h) = h`, and `N h = S(z) B(h)` at
  `z = (1 + h)^{N/2} - (1 + h)^{-N/2}`.
* `coeff_zLogSeries`: every coefficient of `S(z)`.
* `coeff_zExpansion_of_odd`: `V^{(n)}(K, z)` has even powers of `z` only.
* `coeff_zero_zExpansion`, `coeff_two_zExpansion_zero`, `coeff_two_zExpansion_one`: the first
  coefficients `d_0^{(n)} = D_{0,n}`, `d_1^{(0)} = D_{1,2}` and `d_1^{(1)} = D_{1,2} + D_{1,3}`.
* `zExpansion_zero`: the first line `V^{(0)}(K, z) = ∑ₘ D_{m,2m} S(z)^{2m}`.
* `sum_coeff_subst_zExpansion`: putting `z = q^{N/2} - q^{-N/2}` in `∑ₙ V^{(n)}(K, z) hⁿ` gives
  the Melvin–Morton expansion `∑ D_{m,n}(K) N^{2m} hⁿ`.
-/

namespace MelvinMorton.ZExpansionSanity

open scoped Manifold

open PowerSeries

/-! ### The series `2 log(√(1 + z²/4) + z/2)` and `h / log(1 + h)` -/

theorem constantCoeff_zLogSeries : constantCoeff zLogSeries = 0 :=
  constantCoeff_zLog constantCoeff_subst_binomialSeries_half

/-- `2 log(√(1 + z²/4) + z/2) = z + ⋯`, the leading term of `N h`. -/
theorem coeff_one_zLogSeries : coeff 1 zLogSeries = 1 :=
  coeff_one_zLog subst_binomialSeries_half_mul_self constantCoeff_subst_binomialSeries_half

/-- The next term: `2 log(√(1 + z²/4) + z/2) = z - z³/24 + ⋯`. -/
theorem coeff_three_zLogSeries : coeff 3 zLogSeries = -(1 / 24) :=
  coeff_three_zLog subst_binomialSeries_half_mul_self constantCoeff_subst_binomialSeries_half

/-- `2 log(√(1 + z²/4) + z/2)` is an odd series in `z`. -/
theorem rescale_neg_one_zLogSeries : rescale (-1 : ℚ) zLogSeries = -zLogSeries :=
  rescale_neg_one_zLog subst_binomialSeries_half_mul_self constantCoeff_subst_binomialSeries_half

theorem coeff_zLogSeries_of_even {l : ℕ} (hl : Even l) : coeff l zLogSeries = 0 :=
  coeff_zLog_of_even subst_binomialSeries_half_mul_self constantCoeff_subst_binomialSeries_half hl

/-- The derivative of `2 log(√(1 + z²/4) + z/2)` is `1 / √(1 + z²/4)`: its square times
`1 + z²/4` is `1`. -/
theorem derivative_zLogSeries_sq :
    (d⁄dX ℚ zLogSeries) ^ 2 * (1 + (1 / 4 : ℚ) • (X : ℚ⟦X⟧) ^ 2) = 1 := by
  rw [← subst_binomialSeries_half_mul_self, zLogSeries, sq, mul_mul_mul_comm,
    derivative_zLog_mul subst_binomialSeries_half_mul_self
      constantCoeff_subst_binomialSeries_half, one_mul]

/-- At `z = q^{N/2} - q^{-N/2}`, `q = 1 + h`, the series `2 log(√(1 + z²/4) + z/2)` is
`N log q`. -/
theorem subst_zLogSeries (N : ℕ) :
    PowerSeries.subst
        (PowerSeries.binomialSeries ℚ ((N : ℚ) / 2) - PowerSeries.binomialSeries ℚ (-((N : ℚ) / 2)))
        zLogSeries = (N : ℚ⟦X⟧) * log ℚ :=
  subst_zLog subst_binomialSeries_half_mul_self constantCoeff_subst_binomialSeries_half N

/-- `h / log(1 + h)` times `log(1 + h)` is `h`. -/
theorem log_mul_hOverLog : log ℚ * hOverLog = X :=
  log_mul_inv_mk_coeff_succ_log

/-- `h / log(1 + h) = 1 + h/2 + ⋯`. -/
theorem coeff_zero_hOverLog : coeff 0 hOverLog = 1 := by
  rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_eq_one_of_log_mul log_mul_hOverLog]

theorem coeff_one_hOverLog : coeff 1 hOverLog = 1 / 2 :=
  coeff_one_eq_half_of_log_mul log_mul_hOverLog

/-- The change of variable: `N h = 2 log(√(1 + z²/4) + z/2) · h / log(1 + h)` at
`z = q^{N/2} - q^{-N/2}`, `q = 1 + h`. -/
theorem subst_zLogSeries_mul_hOverLog (N : ℕ) :
    PowerSeries.subst
        (PowerSeries.binomialSeries ℚ ((N : ℚ) / 2) - PowerSeries.binomialSeries ℚ (-((N : ℚ) / 2)))
        zLogSeries * hOverLog = (N : ℚ⟦X⟧) * X := by
  rw [subst_zLogSeries, mul_assoc, log_mul_hOverLog]

/-! ### The first coefficients of `V^{(n)}(K, z)` -/

variable (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)

theorem coeff_lineSeries (m j : ℕ) :
    coeff j (lineSeries K m) = reducedExpansionCoeff K m (j + 2 * m) := by
  rw [lineSeries, coeff_mk]

/-- `V^{(n)}(K, z)` is a power series in `z²`: the odd powers of `z` do not occur. -/
theorem coeff_zExpansion_of_odd (n : ℕ) {l : ℕ} (hl : Odd l) : coeff l (zExpansion K n) = 0 :=
  coeff_subst_zLog_sq_of_odd subst_binomialSeries_half_mul_self
    constantCoeff_subst_binomialSeries_half _ hl

/-- `d_0^{(n)}(K) = D_{0,n}(K)`. -/
theorem coeff_zero_zExpansion (n : ℕ) :
    coeff 0 (zExpansion K n) = reducedExpansionCoeff K 0 n := by
  have h0 : constantCoeff (zLogSeries ^ 2) = 0 := by
    rw [map_pow, constantCoeff_zLogSeries]
    norm_num
  rw [zExpansion, coeff_zero_subst h0, coeff_mk, mul_zero, pow_zero, mul_one, coeff_lineSeries,
    mul_zero, add_zero]

/-- `d_1^{(n)}(K)` is the coefficient of `hⁿ` in `(∑ⱼ D_{1,j+2}(K) hʲ) (h / log(1 + h))²`. -/
theorem coeff_two_zExpansion (n : ℕ) :
    coeff 2 (zExpansion K n) = coeff n (lineSeries K 1 * hOverLog ^ 2) := by
  rw [zExpansion, coeff_two_subst_sq constantCoeff_zLogSeries, coeff_one_zLogSeries, one_pow,
    mul_one, coeff_mk, mul_one]

/-- `d_1^{(0)}(K) = D_{1,2}(K)`. -/
theorem coeff_two_zExpansion_zero :
    coeff 2 (zExpansion K 0) = reducedExpansionCoeff K 1 2 := by
  rw [coeff_two_zExpansion, coeff_zero_eq_constantCoeff_apply, map_mul,
    constantCoeff_pow_of_log_mul log_mul_hOverLog, mul_one, ← coeff_zero_eq_constantCoeff_apply,
    coeff_lineSeries]

/-- `d_1^{(1)}(K) = D_{1,2}(K) + D_{1,3}(K)`. -/
theorem coeff_two_zExpansion_one :
    coeff 2 (zExpansion K 1) = reducedExpansionCoeff K 1 2 + reducedExpansionCoeff K 1 3 := by
  rw [coeff_two_zExpansion, coeff_one_mul, coeff_lineSeries, coeff_lineSeries,
    coeff_one_pow_of_log_mul log_mul_hOverLog, coeff_zero_eq_constantCoeff_apply (hOverLog ^ 2),
    constantCoeff_pow_of_log_mul log_mul_hOverLog]
  norm_num

/-- The first line of the expansion: `V^{(0)}(K, z) = ∑ₘ D_{m,2m}(K) S(z)^{2m}` with
`S(z) = 2 log(√(1 + z²/4) + z/2)`, the diagonal Melvin–Morton coefficients. -/
theorem zExpansion_zero :
    zExpansion K 0 = PowerSeries.subst (zLogSeries ^ 2)
      (PowerSeries.mk fun m => reducedExpansionCoeff K m (2 * m)) := by
  rw [zExpansion]
  congr 1
  ext m
  rw [coeff_mk, coeff_mk, coeff_zero_eq_constantCoeff_apply, map_mul,
    constantCoeff_pow_of_log_mul log_mul_hOverLog, mul_one, ← coeff_zero_eq_constantCoeff_apply,
    coeff_lineSeries, zero_add]

/-! ### The expansion gives back the Melvin–Morton expansion -/

/-- Putting `z = q^{N/2} - q^{-N/2}`, `q = 1 + h`, in `∑ₙ V^{(n)}(K, z) hⁿ` gives the
Melvin–Morton expansion `∑ D_{m,n}(K) N^{2m} hⁿ`: the coefficients of `hᵏ` agree. -/
theorem sum_coeff_subst_zExpansion (N k : ℕ) :
    ∑ n ∈ Finset.range (k + 1), coeff (k - n)
        (PowerSeries.subst
          (PowerSeries.binomialSeries ℚ ((N : ℚ) / 2) -
            PowerSeries.binomialSeries ℚ (-((N : ℚ) / 2)))
          (zExpansion K n)) =
      ∑ m ∈ Finset.range (k / 2 + 1), (N : ℚ) ^ (2 * m) * reducedExpansionCoeff K m k := by
  have h := sum_coeff_subst_subst_zLog_sq subst_binomialSeries_half_mul_self
    constantCoeff_subst_binomialSeries_half log_mul_hOverLog (lineSeries K) N k
  rw [show (∑ m ∈ Finset.range (k / 2 + 1), (N : ℚ) ^ (2 * m) * reducedExpansionCoeff K m k) =
    ∑ m ∈ Finset.range (k / 2 + 1), (N : ℚ) ^ (2 * m) * coeff (k - 2 * m) (lineSeries K m) from
      Finset.sum_congr rfl fun m hm => by
        rw [coeff_lineSeries, Nat.sub_add_cancel (by have := Finset.mem_range.mp hm; omega)]]
  exact h

/-- **The expansion gives back the coloured Jones polynomials.** Let `V` be the reduced coloured
Jones polynomial of the knot `K` for a colour `N ≥ 1` as a Laurent polynomial in `q`, so that `V`
with `T⁴` in place of `q` is `ColoredJones.ofLink K N`. Then `V = ∑ₙ V^{(n)}(K, z) hⁿ` at
`z = q^{N/2} - q^{-N/2}` and `q = 1 + h`: the coefficient of `hᵏ` in `V` is the sum over
`n ≤ k` of the coefficient of `h^{k-n}` in `V^{(n)}(K, (1 + h)^{N/2} - (1 + h)^{-N/2})`. -/
theorem coeff_expandAtOne_eq_sum_zExpansion (N k : ℕ) (hN : 1 ≤ N) {V : LaurentPolynomial ℤ}
    (hV : AddMonoidAlgebra.mapDomain (fun k : ℤ => 4 * k) V = ColoredJones.ofLink K N) :
    ((coeff k (expandAtOne V) : ℤ) : ℚ) =
      ∑ n ∈ Finset.range (k + 1), coeff (k - n)
        (PowerSeries.subst
          (PowerSeries.binomialSeries ℚ ((N : ℚ) / 2) -
            PowerSeries.binomialSeries ℚ (-((N : ℚ) / 2)))
          (zExpansion K n)) := by
  rw [sum_coeff_subst_zExpansion, ReducedExpansionSanity.coeff_expandAtOne_eq_sum K k N hN hV]
  exact Finset.sum_congr rfl fun m _ => mul_comm _ _

/-! ### Invariance, the unknot and the trefoils -/

/-- Isotopic knots of the 3-sphere have the same `z`-expansion. -/
theorem zExpansion_eq_of_isotopic
    {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : K.IsotopicB K') (n : ℕ) : zExpansion K n = zExpansion K' n := by
  have hl : lineSeries K = lineSeries K' := by
    funext m
    ext j
    rw [coeff_lineSeries, coeff_lineSeries, ReducedExpansionSanity.eq_of_isotopic h]
  rw [zExpansion, zExpansion, hl]

/-- Every knot has `d_0^{(0)} = 1`: the series `V^{(0)}(K, z)` begins with `1`. -/
theorem coeff_zero_zExpansion_zero : coeff 0 (zExpansion K 0) = 1 := by
  rw [coeff_zero_zExpansion, ReducedExpansionSanity.zero_zero]

/-- Every knot has `d_0^{(1)} = 0`. -/
theorem coeff_zero_zExpansion_one : coeff 0 (zExpansion K 1) = 0 := by
  rw [coeff_zero_zExpansion, ReducedExpansionSanity.zero_one]

/-- The unknot: `V^{(0)}(z) = 1` and `V^{(n)}(z) = 0` for `n ≥ 1`. -/
theorem zExpansion_unknot (n : ℕ) :
    zExpansion Knot.unknot.toSphere n = if n = 0 then 1 else 0 := by
  have h0 : HasSubst (zLogSeries ^ 2) :=
    HasSubst.of_constantCoeff_zero' (by rw [map_pow, constantCoeff_zLogSeries]; norm_num)
  have hl : ∀ m : ℕ, lineSeries Knot.unknot.toSphere m = if m = 0 then 1 else 0 := by
    intro m
    ext j
    rw [coeff_lineSeries, reducedExpansionCoeff_unknot]
    by_cases hm : m = 0
    · subst hm
      rw [if_pos rfl, coeff_one]
      simp
    · rw [if_neg hm, map_zero, if_neg fun h => hm h.1]
  have hA : (PowerSeries.mk fun m => coeff n (lineSeries Knot.unknot.toSphere m *
      hOverLog ^ (2 * m)) : ℚ⟦X⟧) = if n = 0 then 1 else 0 := by
    ext m
    rw [coeff_mk, hl]
    by_cases hm : m = 0
    · subst hm
      rw [if_pos rfl, mul_zero, pow_zero, mul_one, coeff_one]
      split_ifs <;> simp
    · rw [if_neg hm, zero_mul, map_zero]
      split_ifs
      · rw [coeff_one, if_neg hm]
      · rw [map_zero]
  rw [zExpansion, hA, ← coe_substAlgHom h0]
  split_ifs
  · rw [map_one]
  · rw [map_zero]

/-- The right-handed trefoil: `V^{(0)} = 1 - z² + ⋯`, `V^{(1)} = 2 z² + ⋯`, `V^{(2)} = 1 + ⋯` and
`V^{(3)} = -3 + ⋯`. The first agrees with `1 / (1 + z²)`, the inverse of the Conway polynomial
of the trefoil. -/
theorem coeff_zExpansion_rightTrefoil :
    (coeff 0 (zExpansion Knot.rightTrefoil.toSphere 0) = 1 ∧
        coeff 2 (zExpansion Knot.rightTrefoil.toSphere 0) = -1) ∧
      (coeff 0 (zExpansion Knot.rightTrefoil.toSphere 1) = 0 ∧
        coeff 2 (zExpansion Knot.rightTrefoil.toSphere 1) = 2) ∧
      coeff 0 (zExpansion Knot.rightTrefoil.toSphere 2) = 1 ∧
        coeff 0 (zExpansion Knot.rightTrefoil.toSphere 3) = -3 := by
  obtain ⟨⟨h02, h12⟩, h03, h13⟩ := reducedExpansionCoeff_rightTrefoil
  rw [coeff_zero_zExpansion_zero, coeff_two_zExpansion_zero, coeff_zero_zExpansion_one,
    coeff_two_zExpansion_one, coeff_zero_zExpansion, coeff_zero_zExpansion, h02, h12, h03, h13]
  norm_num

/-- The left-handed trefoil: `V^{(0)} = 1 - z² + ⋯`, `V^{(1)} = -2 z² + ⋯`, `V^{(2)} = 1 + ⋯` and
`V^{(3)} = 1 + ⋯`. -/
theorem coeff_zExpansion_leftTrefoil :
    (coeff 0 (zExpansion Knot.leftTrefoil.toSphere 0) = 1 ∧
        coeff 2 (zExpansion Knot.leftTrefoil.toSphere 0) = -1) ∧
      (coeff 0 (zExpansion Knot.leftTrefoil.toSphere 1) = 0 ∧
        coeff 2 (zExpansion Knot.leftTrefoil.toSphere 1) = -2) ∧
      coeff 0 (zExpansion Knot.leftTrefoil.toSphere 2) = 1 ∧
        coeff 0 (zExpansion Knot.leftTrefoil.toSphere 3) = 1 := by
  obtain ⟨⟨h02, h12⟩, h03, h13⟩ := reducedExpansionCoeff_leftTrefoil
  rw [coeff_zero_zExpansion_zero, coeff_two_zExpansion_zero, coeff_zero_zExpansion_one,
    coeff_two_zExpansion_one, coeff_zero_zExpansion, coeff_zero_zExpansion, h02, h12, h03, h13]
  norm_num

/-- The expansion tells the right-handed trefoil from the unknot, already in the first line
`V^{(0)}`, and from the left-handed trefoil, in the second line `V^{(1)}`. -/
theorem zExpansion_rightTrefoil_ne :
    zExpansion Knot.rightTrefoil.toSphere 0 ≠ zExpansion Knot.unknot.toSphere 0 ∧
      zExpansion Knot.rightTrefoil.toSphere 1 ≠ zExpansion Knot.leftTrefoil.toSphere 1 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h2 := congrArg (coeff 2) h
    rw [coeff_zExpansion_rightTrefoil.1.2, zExpansion_unknot, if_pos rfl, coeff_one] at h2
    norm_num at h2
  · have h2 := congrArg (coeff 2) h
    rw [coeff_zExpansion_rightTrefoil.2.1.2, coeff_zExpansion_leftTrefoil.2.1.2] at h2
    norm_num at h2

/-! ### The coefficients of `2 log(√(1 + z²/4) + z/2)` -/

/-- The coefficients of `2 log(√(1 + z²/4) + z/2) = 2 arsinh(z/2)`: the coefficient of
`z^{2j+1}` is `(-1)ʲ C(2j, j) / (16ʲ (2j + 1))`, and the even powers of `z` do not occur. The
series `S` with these coefficients has `S(0) = 0`, `S'(0) = 1` and solves
`(4 + z²) S'' + z S' = 0`, hence `S'² (4 + z²) = 4`, as does the series of the definition. -/
theorem coeff_zLogSeries (i : ℕ) : coeff i zLogSeries =
    if Even i then 0 else (-1 : ℚ) ^ (i / 2) * (i / 2).centralBinom / (16 ^ (i / 2) * i) := by
  obtain ⟨S, hS⟩ : ∃ S : ℚ⟦X⟧, S = PowerSeries.mk fun i : ℕ =>
      if Even i then (0 : ℚ)
      else (-1 : ℚ) ^ (i / 2) * (i / 2).centralBinom / (16 ^ (i / 2) * i) :=
    ⟨_, rfl⟩
  have hrec : ∀ n : ℕ,
      4 * ((n + 1) * (n + 2)) * coeff (n + 2) S + (n : ℚ) ^ 2 * coeff n S = 0 := by
    intro n
    rcases Nat.even_or_odd' n with ⟨j, rfl | rfl⟩
    · have h1 : Even (2 * j) := even_two_mul j
      have h2 : Even (2 * j + 2) := by rw [← mul_add_one]; exact even_two_mul _
      simp [hS, coeff_mk, h1, h2]
    · have h1 : ¬ Even (2 * j + 1) := Nat.not_even_two_mul_add_one j
      have h2 : ¬ Even (2 * j + 1 + 2) := by
        rw [show 2 * j + 1 + 2 = 2 * (j + 1) + 1 by ring]; exact Nat.not_even_two_mul_add_one _
      have d1 : (2 * j + 1) / 2 = j := by omega
      have d2 : (2 * j + 1 + 2) / 2 = j + 1 := by omega
      simp only [hS, coeff_mk, h1, h2, if_false, d1, d2]
      have hc : ((j + 1 : ℕ) : ℚ) * ((j + 1).centralBinom : ℚ) =
          2 * (2 * j + 1) * (j.centralBinom : ℚ) := by
        exact_mod_cast Nat.succ_mul_centralBinom_succ j
      push_cast at hc ⊢
      field_simp
      rw [pow_succ, pow_succ]
      linear_combination (-8 * (-1 : ℚ) ^ j * 16 ^ j) * hc
  have hode : (PowerSeries.C (4 : ℚ) + X ^ 2) * d⁄dX ℚ (d⁄dX ℚ S) + X * d⁄dX ℚ S = 0 := by
    ext n
    rcases n with _ | _ | n
    · rw [add_mul, map_add, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
        PowerSeries.coeff_zero_X_mul, if_neg (by norm_num), PowerSeries.coeff_derivative,
        PowerSeries.coeff_derivative]
      have := hrec 0
      norm_num at this ⊢
      linarith
    · have := hrec 1
      simp [add_mul, PowerSeries.coeff_derivative, PowerSeries.coeff_X_pow_mul',
        PowerSeries.coeff_succ_X_mul] at this ⊢
      linarith
    · have := hrec (n + 2)
      simp [add_mul, PowerSeries.coeff_derivative, PowerSeries.coeff_X_pow_mul',
        PowerSeries.coeff_succ_X_mul] at this ⊢
      linear_combination this
  have hS0 : constantCoeff S = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hS, coeff_mk]
    simp
  have hS1 : coeff 1 S = 1 := by
    rw [hS, coeff_mk]
    simp
  have hsq : (d⁄dX ℚ S) ^ 2 * (4 + X ^ 2) = 4 := by
    rw [← map_ofNat PowerSeries.C 4]
    apply PowerSeries.derivative.ext
    · simp only [Derivation.leibniz, derivative_pow, map_add, PowerSeries.derivative_C,
        PowerSeries.derivative_X, smul_eq_mul]
      norm_num
      linear_combination (2 * d⁄dX ℚ S) * hode
    · have h1 : constantCoeff (d⁄dX ℚ S) = 1 := by
        rw [← coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_derivative, hS1]
        simp
      simp [h1]
  have h3 : (d⁄dX ℚ zLogSeries) ^ 2 * (4 + X ^ 2) = 4 := by
    have h4 : (4 : ℚ⟦X⟧) + X ^ 2 = 4 * (1 + (1 / 4 : ℚ) • (X : ℚ⟦X⟧) ^ 2) := by
      rw [mul_add, mul_one, four_mul_quarter_smul]
    rw [h4, mul_left_comm, derivative_zLogSeries_sq, mul_one]
  have hne : (4 : ℚ⟦X⟧) + X ^ 2 ≠ 0 := by
    intro h
    have h5 := congrArg constantCoeff h
    rw [map_add, map_ofNat constantCoeff 4, map_pow, constantCoeff_X, map_zero] at h5
    norm_num at h5
  have hd : (d⁄dX ℚ zLogSeries) ^ 2 = (d⁄dX ℚ S) ^ 2 := mul_right_cancel₀ hne (h3.trans hsq.symm)
  have heq : zLogSeries = S := by
    apply derivative.ext
    · rcases sq_eq_sq_iff_eq_or_eq_neg.mp hd with h | h
      · exact h
      · exfalso
        have h5 := congrArg (coeff 0) h
        rw [map_neg, coeff_derivative, coeff_derivative, coeff_one_zLogSeries, hS1] at h5
        norm_num at h5
    · rw [constantCoeff_zLogSeries, hS0]
  rw [heq, hS, coeff_mk]

end MelvinMorton.ZExpansionSanity
