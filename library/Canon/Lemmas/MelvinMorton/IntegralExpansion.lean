/-
Lemmas on the expansion at `q = 1` and on the substitution `α² = q ^ N + q ^ (-N) - 2`.
-/
import Canon.MelvinMorton.IntegralExpansion
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.PowerSeries.Binomial

/-!
# Lemmas on the integral Melvin–Morton expansion

* `MelvinMorton.expandAtOne_T`: the expansion of `q ^ n` at `q = 1` is the binomial series.
* `MelvinMorton.specializeHom`: the substitution `α² = q ^ N + q ^ (-N) - 2` is a ring
  homomorphism from the series in `q - 1` and `α²` to the series in `q - 1`.
* `MelvinMorton.eq_zero_of_forall_specialize_eq_zero`,
  `MelvinMorton.IsFamilyExpansion.unique`: a series is determined by its values at
  `α² = q ^ N + q ^ (-N) - 2`, `N ≥ 1`.
* `MelvinMorton.IsIntegralExpansion.unique`: a braid word has at most one integral Melvin–Morton
  expansion.
-/

namespace MelvinMorton

open PowerSeries

/-! ### The expansion at `q = 1` -/

/-- The power series behind the unit `onePlusX` is `1 + X`. -/
theorem coe_onePlusX : (onePlusX : PowerSeries ℤ) = 1 + X := rfl

/-- The expansion of `q` at `q = 1` is `1 + X`. -/
theorem expandAtOne_T_one : expandAtOne (LaurentPolynomial.T 1) = 1 + X := by
  simp [expandAtOne, onePlusX]

/-- The expansion of `q ^ n`, for an integer `n`, is the binomial series `(1 + X) ^ n`. -/
theorem expandAtOne_T (n : ℤ) : expandAtOne (LaurentPolynomial.T n) = binomialSeries ℤ n := by
  have h1 : ∀ m : ℕ, expandAtOne (LaurentPolynomial.T (m : ℤ)) = binomialSeries ℤ (m : ℤ) := by
    intro m
    rw [binomialSeries_nat]
    simp [expandAtOne, onePlusX]
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · exact h1 m
  · have h2 : expandAtOne (LaurentPolynomial.T (-(m : ℤ))) *
        expandAtOne (LaurentPolynomial.T (m : ℤ)) = 1 := by
      rw [← map_mul, ← LaurentPolynomial.T_add]; simp
    have h3 : binomialSeries ℤ (-(m : ℤ)) * binomialSeries ℤ (m : ℤ) = 1 := by
      rw [← binomialSeries_add]; simp [binomialSeries_zero]
    rw [h1] at h2
    calc expandAtOne (LaurentPolynomial.T (-(m : ℤ)))
        = expandAtOne (LaurentPolynomial.T (-(m : ℤ))) *
            (binomialSeries ℤ (m : ℤ) * binomialSeries ℤ (-(m : ℤ))) := by
          rw [mul_comm (binomialSeries ℤ (m : ℤ)), h3, mul_one]
      _ = binomialSeries ℤ (-(m : ℤ)) := by rw [← mul_assoc, h2, one_mul]

/-- The coefficient of `X ^ k` in the expansion of `q ^ n` is the binomial coefficient
`n` choose `k`, for every integer `n`. -/
theorem coeff_expandAtOne_T (n : ℤ) (k : ℕ) :
    coeff k (expandAtOne (LaurentPolynomial.T n)) = Ring.choose n k := by
  rw [expandAtOne_T, binomialSeries_coeff]; simp

/-- Every integer power of the unit `1 + X` has constant coefficient `1`. -/
theorem constantCoeff_onePlusX_zpow (n : ℤ) :
    constantCoeff ((onePlusX ^ n : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) = 1 := by
  have h : Units.map (constantCoeff (R := ℤ)).toMonoidHom onePlusX = 1 := by
    ext; simp [onePlusX]
  have key : ((Units.map (constantCoeff (R := ℤ)).toMonoidHom (onePlusX ^ n) : ℤˣ) : ℤ) = 1 := by
    rw [map_zpow, h, one_zpow]; rfl
  exact key

/-- The constant coefficient of the expansion of `p` is the value of `p` at `q = 1`. -/
theorem constantCoeff_expandAtOne (p : LaurentPolynomial ℤ) :
    constantCoeff (expandAtOne p) = LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 p := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | C_mul_T n a =>
    simp only [map_mul, expandAtOne, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T]
    simp [constantCoeff_onePlusX_zpow]

/-! ### The series `q ^ N + q ^ (-N) - 2` -/

/-- The series `q ^ N + q ^ (-N) - 2` has no constant term. -/
theorem constantCoeff_alphaSq (N : ℕ) : constantCoeff (alphaSq N) = 0 := by
  rw [alphaSq, constantCoeff_expandAtOne, map_sub, map_add, LaurentPolynomial.eval₂_T,
    LaurentPolynomial.eval₂_T, map_ofNat]
  simp

/-- The series `q ^ N + q ^ (-N) - 2` may be substituted into power series. -/
theorem hasSubst_alphaSq (N : ℕ) : HasSubst (alphaSq N) :=
  HasSubst.of_constantCoeff_zero' (constantCoeff_alphaSq N)

/-- The coefficients of `q ^ N + q ^ (-N) - 2` in powers of `q - 1`. -/
theorem coeff_alphaSq (N k : ℕ) :
    coeff k (alphaSq N) = Ring.choose (N : ℤ) k + Ring.choose (-(N : ℤ)) k - coeff k 2 := by
  rw [alphaSq, map_sub, map_add, map_sub, map_add, coeff_expandAtOne_T, coeff_expandAtOne_T,
    map_ofNat]

/-! ### The substitution is a ring homomorphism -/

/-- Summing the coefficients of a double series along the antidiagonals is multiplicative. -/
theorem sum_antidiagonal_coeff_coeff_mul {R : Type*} [CommSemiring R]
    (G H : PowerSeries (PowerSeries R)) (k : ℕ) :
    ∑ p ∈ Finset.antidiagonal k, coeff p.2 (coeff p.1 (G * H)) =
      ∑ u ∈ Finset.antidiagonal k, (∑ s ∈ Finset.antidiagonal u.1, coeff s.2 (coeff s.1 G)) *
        (∑ r ∈ Finset.antidiagonal u.2, coeff r.2 (coeff r.1 H)) := by
  simp only [coeff_mul, map_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij'
    (fun x _ => ⟨⟨(x.1.2.1 + x.2.1, x.1.2.2 + x.2.2), (x.1.2.2, x.2.2)⟩, (x.1.2.1, x.2.1)⟩)
    (fun y _ => ⟨⟨(y.2.1 + y.1.2.1, y.2.2 + y.1.2.2), (y.2.1, y.1.2.1)⟩, (y.2.2, y.1.2.2)⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨⟨n, l⟩, ⟨i, j⟩⟩, ⟨a, b⟩⟩ h
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at h ⊢
    exact ⟨⟨by omega, trivial⟩, trivial⟩
  · rintro ⟨⟨⟨u, v⟩, ⟨j, b⟩⟩, ⟨i, a⟩⟩ h
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at h ⊢
    exact ⟨⟨by omega, trivial⟩, trivial⟩
  · rintro ⟨⟨⟨n, l⟩, ⟨i, j⟩⟩, ⟨a, b⟩⟩ h
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    subst h2 h3
    rfl
  · rintro ⟨⟨⟨u, v⟩, ⟨j, b⟩⟩, ⟨i, a⟩⟩ h
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    subst h2 h3
    rfl
  · rintro ⟨⟨⟨n, l⟩, ⟨i, j⟩⟩, ⟨a, b⟩⟩ h
    rfl

/-- The coefficients of `specialize N F`, in terms of the substitution homomorphism. -/
theorem coeff_specialize (N : ℕ) (F : PowerSeries (PowerSeries ℤ)) (k : ℕ) :
    coeff k (specialize N F) = ∑ p ∈ Finset.antidiagonal k,
      coeff p.2 (coeff p.1 (PowerSeries.map (substAlgHom (hasSubst_alphaSq N)).toRingHom F)) := by
  simp [specialize, coe_substAlgHom]

/-- The substitution `α² = q ^ N + q ^ (-N) - 2`, as a ring homomorphism from the power series
in `q - 1` over the power series in `α²` to the power series in `q - 1`. -/
noncomputable def specializeHom (N : ℕ) : PowerSeries (PowerSeries ℤ) →+* PowerSeries ℤ where
  toFun := specialize N
  map_one' := by
    ext k
    rw [coeff_specialize, map_one]
    rcases k with _ | k
    · simp
    · rw [Finset.sum_eq_zero]
      · simp
      · rintro ⟨i, j⟩ h
        simp only [Finset.mem_antidiagonal] at h
        by_cases hi : i = 0
        · subst hi
          have hj : j = k + 1 := by omega
          subst hj
          simp
        · simp [coeff_one, hi]
  map_mul' F G := by
    ext k
    rw [coeff_specialize, map_mul, sum_antidiagonal_coeff_coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [coeff_specialize, coeff_specialize]
  map_zero' := by
    ext k
    rw [coeff_specialize, map_zero]
    simp
  map_add' F G := by
    ext k
    rw [map_add (coeff k), coeff_specialize, coeff_specialize, coeff_specialize, map_add,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_add, map_add]

/-- `specializeHom N` is `specialize N`. -/
theorem specializeHom_apply (N : ℕ) (F : PowerSeries (PowerSeries ℤ)) :
    specializeHom N F = specialize N F := rfl

/-- The substitution fixes the variable `q - 1`. -/
theorem specialize_X (N : ℕ) : specialize N X = X := by
  ext k
  rw [coeff_specialize, map_X]
  simp only [coeff_X]
  by_cases hk : k = 1
  · subst hk
    rw [Finset.sum_eq_single (1, 0)]
    · simp
    · rintro ⟨i, j⟩ h hne
      simp only [Finset.mem_antidiagonal] at h
      have hi : i ≠ 1 := by
        rintro rfl
        apply hne
        have : j = 0 := by omega
        subst this
        rfl
      simp [hi]
    · simp
  · rw [if_neg hk, Finset.sum_eq_zero]
    rintro ⟨i, j⟩ h
    simp only [Finset.mem_antidiagonal] at h
    by_cases hi : i = 1
    · subst hi
      have hj : j ≠ 0 := by omega
      simp [coeff_one, hj]
    · simp [hi]

/-- On a series that does not involve `q - 1`, the substitution is the substitution of
`q ^ N + q ^ (-N) - 2` for the variable. -/
theorem specialize_C (N : ℕ) (f : PowerSeries ℤ) :
    specialize N (PowerSeries.C f) = f.subst (alphaSq N) := by
  ext k
  rw [coeff_specialize, map_C]
  rw [Finset.sum_eq_single (0, k)]
  · simp [coe_substAlgHom]
  · rintro ⟨i, j⟩ h hne
    simp only [Finset.mem_antidiagonal] at h
    have hi : i ≠ 0 := by
      rintro rfl
      apply hne
      have : j = k := by omega
      subst this
      rfl
    simp [coeff_C, hi]
  · simp

/-- The substitution sends the variable `α²` to `q ^ N + q ^ (-N) - 2`. -/
theorem specialize_C_X (N : ℕ) : specialize N (PowerSeries.C X) = alphaSq N := by
  rw [specialize_C, subst_X (hasSubst_alphaSq N)]

/-! ### Uniqueness of the expansion -/

/-- The coefficients of a substitution `f(c)`, for `c` without constant term, as finite sums. -/
theorem coeff_subst_eq_sum_range {c : PowerSeries ℤ} (hc : constantCoeff c = 0)
    (f : PowerSeries ℤ) (l : ℕ) :
    coeff l (f.subst c) = ∑ j ∈ Finset.range (l + 1), coeff j f * coeff l (c ^ j) := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hc)]
  rw [finsum_eq_sum_of_support_subset (s := Finset.range (l + 1))]
  · simp
  · intro j hj
    simp only [Function.mem_support, ne_eq] at hj
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra hlt
    apply hj
    have : coeff l (c ^ j) = 0 := by
      apply coeff_of_lt_order
      have h1 : (j : ℕ∞) ≤ (c ^ j).order := le_order_pow_of_constantCoeff_eq_zero j hc
      exact lt_of_lt_of_le (by exact_mod_cast (by omega : l < j)) h1
    simp [this]

/-- A series without constant and linear term is `X ^ 2` times a series. -/
theorem eq_X_sq_mul {c : PowerSeries ℤ} (h0 : coeff 0 c = 0) (h1 : coeff 1 c = 0) :
    c = X ^ 2 * PowerSeries.mk fun i => coeff (i + 2) c := by
  ext i
  rw [coeff_X_pow_mul']
  rcases i with _ | _ | i
  · simpa using h0
  · simpa using h1
  · simp

/-- The powers of a series `c` without constant and linear term: `c ^ j` has order at least
`2 * j`. -/
theorem coeff_pow_of_lt {c : PowerSeries ℤ} (h0 : coeff 0 c = 0) (h1 : coeff 1 c = 0)
    {l j : ℕ} (h : l < 2 * j) : coeff l (c ^ j) = 0 := by
  rw [eq_X_sq_mul h0 h1, mul_pow, ← pow_mul, coeff_X_pow_mul', if_neg (by omega)]

/-- The powers of a series `c` without constant and linear term: the coefficient of `X ^ (2 * j)`
in `c ^ j` is the `j`-th power of the coefficient of `X ^ 2` in `c`. -/
theorem coeff_pow_two_mul {c : PowerSeries ℤ} (h0 : coeff 0 c = 0) (h1 : coeff 1 c = 0)
    (j : ℕ) : coeff (2 * j) (c ^ j) = coeff 2 c ^ j := by
  conv_lhs => rw [eq_X_sq_mul h0 h1, mul_pow, ← pow_mul, coeff_X_pow_mul', if_pos le_rfl]
  rw [Nat.sub_self, coeff_zero_eq_constantCoeff_apply, map_pow]
  simp



/-- The series `q ^ N + q ^ (-N) - 2` has no constant term. -/
theorem coeff_zero_alphaSq (N : ℕ) : coeff 0 (alphaSq N) = 0 := by
  rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_alphaSq]

/-- The series `q ^ N + q ^ (-N) - 2` has no linear term. -/
theorem coeff_one_alphaSq (N : ℕ) : coeff 1 (alphaSq N) = 0 := by
  rw [coeff_alphaSq, Ring.choose_one_right, Ring.choose_one_right]
  have : coeff 1 (2 : PowerSeries ℤ) = 0 := by
    have h : (2 : PowerSeries ℤ) = PowerSeries.C (2 : ℤ) := by simp
    rw [h, coeff_C]; simp
  rw [this]; ring

/-- The series `q ^ N + q ^ (-N) - 2` begins with `N ^ 2 * X ^ 2`. -/
theorem coeff_two_alphaSq (N : ℕ) : coeff 2 (alphaSq N) = (N : ℤ) ^ 2 := by
  rw [coeff_alphaSq]
  have h2 : coeff 2 (2 : PowerSeries ℤ) = 0 := by
    have h : (2 : PowerSeries ℤ) = PowerSeries.C (2 : ℤ) := by simp
    rw [h, coeff_C]; simp
  have hv := Ring.add_choose_eq (R := ℤ) 2 (Commute.all (N : ℤ) (-(N : ℤ)))
  rw [add_neg_cancel, Ring.choose_zero_succ] at hv
  simp [Finset.Nat.antidiagonal_succ] at hv
  rw [h2]
  linarith



/-- The coefficient of `X ^ d` in `specialize N H`, when every coefficient of `H` of weight less
than `d` vanishes (the weight of `(q - 1) ^ m * (α²) ^ n` being `m + 2 * n`): only the terms of
weight `d` contribute, the term `(q - 1) ^ m * (α²) ^ n` giving `N ^ (2 * n)` times its
coefficient. -/
theorem coeff_specialize_of_weight (N : ℕ) (H : PowerSeries (PowerSeries ℤ)) (d : ℕ)
    (hd : ∀ m n, m + 2 * n < d → coeff n (coeff m H) = 0) :
    coeff d (specialize N H) = ∑ p ∈ Finset.antidiagonal d,
      if Even p.2 then coeff (p.2 / 2) (coeff p.1 H) * (N : ℤ) ^ p.2 else 0 := by
  rw [specialize, coeff_mk]
  refine Finset.sum_congr rfl ?_
  rintro ⟨m, l⟩ hp
  simp only [Finset.mem_antidiagonal] at hp
  simp only
  rw [coeff_subst_eq_sum_range (constantCoeff_alphaSq N)]
  have h0 := coeff_zero_alphaSq N
  have h1 := coeff_one_alphaSq N
  split_ifs with hl
  · obtain ⟨j, rfl⟩ := hl
    rw [Finset.sum_eq_single j]
    · have hjj : j + j = 2 * j := by ring
      have hj2 : 2 * j / 2 = j := by omega
      rw [hjj, coeff_pow_two_mul h0 h1, coeff_two_alphaSq, ← pow_mul, hj2]
    · intro i _ hij
      rcases lt_or_gt_of_ne hij with h | h
      · rw [hd m i (by omega), zero_mul]
      · rw [coeff_pow_of_lt h0 h1 (by omega), mul_zero]
    · intro hj
      exact absurd (Finset.mem_range.mpr (by omega)) hj
  · apply Finset.sum_eq_zero
    intro i _
    rcases lt_or_ge l (2 * i) with h | h
    · rw [coeff_pow_of_lt h0 h1 h, mul_zero]
    · have hne : l ≠ 2 * i := by
        rintro rfl
        exact hl ⟨i, by ring⟩
      rw [hd m i (by omega), zero_mul]

/-- A series in `q - 1` and `α²` that vanishes at `α² = q ^ N + q ^ (-N) - 2` for every `N ≥ 1`
is zero. -/
theorem eq_zero_of_forall_specialize_eq_zero (H : PowerSeries (PowerSeries ℤ))
    (h : ∀ N : ℕ, 1 ≤ N → specialize N H = 0) : H = 0 := by
  by_contra hH
  -- a nonzero coefficient, of least weight
  have hex : ∃ d m n, m + 2 * n = d ∧ coeff n (coeff m H) ≠ 0 := by
    by_contra hno
    apply hH
    ext m n
    by_contra hmn
    exact hno ⟨m + 2 * n, m, n, rfl, by simpa using hmn⟩
  classical
  obtain ⟨m₀, n₀, hmn, hc⟩ := Nat.find_spec hex
  set d := Nat.find hex with hd_def
  have hmin : ∀ m n, m + 2 * n < d → coeff n (coeff m H) = 0 := by
    intro m n hlt
    by_contra hne
    exact Nat.find_min hex hlt ⟨m, n, rfl, hne⟩
  -- the polynomial in `N` given by the coefficient of `X ^ d`
  let P : Polynomial ℤ := ∑ p ∈ Finset.antidiagonal d,
    Polynomial.C (if Even p.2 then coeff (p.2 / 2) (coeff p.1 H) else 0) * Polynomial.X ^ p.2
  have hroot : ∀ N : ℕ, 1 ≤ N → P.IsRoot (N : ℤ) := by
    intro N hN
    have h1 := coeff_specialize_of_weight N H d hmin
    rw [h N hN, map_zero] at h1
    rw [Polynomial.IsRoot, Polynomial.eval_finsetSum]
    refine Eq.trans (Finset.sum_congr rfl fun p _ => ?_) h1.symm
    split_ifs <;> simp
  have hP : P = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.infinite_of_injective_forall_mem (f := fun n : ℕ => ((n + 1 : ℕ) : ℤ))
    · intro a b hab
      simpa using hab
    · intro n
      exact hroot (n + 1) (by omega)
  have hcoeff : P.coeff (2 * n₀) = coeff n₀ (coeff m₀ H) := by
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single (m₀, 2 * n₀)]
    · simp
    · rintro ⟨m, l⟩ hp hne
      simp only [Finset.mem_antidiagonal] at hp
      have : 2 * n₀ ≠ l := by
        rintro rfl
        apply hne
        have : m = m₀ := by omega
        rw [this]
      simp [this]
    · intro hnot
      exact absurd (Finset.mem_antidiagonal.mpr hmn) hnot
  rw [hP, Polynomial.coeff_zero] at hcoeff
  exact hc hcoeff.symm

/-- A family of Laurent polynomials is given back by at most one series in `q - 1` and `α²`. -/
theorem IsFamilyExpansion.unique {J : ℕ → LaurentPolynomial ℤ}
    {F G : PowerSeries (PowerSeries ℤ)} (hF : IsFamilyExpansion J F)
    (hG : IsFamilyExpansion J G) : F = G := by
  rw [← sub_eq_zero]
  apply eq_zero_of_forall_specialize_eq_zero
  intro N hN
  rw [← specializeHom_apply, map_sub, specializeHom_apply, specializeHom_apply, hF N hN, hG N hN,
    sub_self]

/-! ### First coefficients and closed forms -/

/-- The constant coefficient of `specialize N F` is the constant coefficient of `F`. -/
theorem coeff_zero_specialize (N : ℕ) (F : PowerSeries (PowerSeries ℤ)) :
    coeff 0 (specialize N F) = coeff 0 (coeff 0 F) := by
  rw [coeff_specialize_of_weight N F 0 (fun m n h => absurd h (Nat.not_lt_zero _))]
  simp

/-- The coefficient of `X` in `specialize N F` is the coefficient of `q - 1` in `F`: it does not
depend on `N`. -/
theorem coeff_one_specialize (N : ℕ) (F : PowerSeries (PowerSeries ℤ)) :
    coeff 1 (specialize N F) = coeff 0 (coeff 1 F) := by
  rw [specialize, coeff_mk]
  have h1 := coeff_one_alphaSq N
  simp [Finset.Nat.antidiagonal_succ, coeff_subst_eq_sum_range (constantCoeff_alphaSq N),
    Finset.sum_range_succ, h1, coeff_one]

/-- The expansion at `q = 1` of a polynomial `f` is the polynomial `f(X + 1)`. -/
theorem expandAtOne_toLaurent (f : Polynomial ℤ) :
    expandAtOne (Polynomial.toLaurent f) =
      ((f.comp (Polynomial.X + 1) : Polynomial ℤ) : PowerSeries ℤ) := by
  rw [expandAtOne, LaurentPolynomial.eval₂_toLaurent]
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.eval₂_add, hp, hq, Polynomial.add_comp, Polynomial.coe_add]
  | monomial k a =>
    rw [Polynomial.eval₂_monomial, Polynomial.monomial_comp, Polynomial.coe_mul,
      Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_X, Polynomial.coe_one,
      Polynomial.coe_C, coe_onePlusX, add_comm]

/-- The expansion at `q = 1` is injective. -/
theorem expandAtOne_injective : Function.Injective expandAtOne := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  induction p using LaurentPolynomial.induction_on_mul_T with
  | _ f n =>
    rw [map_mul] at hp
    have hu : IsUnit (expandAtOne (LaurentPolynomial.T (-(n : ℤ)))) :=
      (LaurentPolynomial.isUnit_T _).map expandAtOne
    have hf : expandAtOne (Polynomial.toLaurent f) = 0 := (hu.mul_left_eq_zero).mp hp
    rw [expandAtOne_toLaurent] at hf
    have h3 : f.comp (Polynomial.X + 1) = 0 := by exact_mod_cast hf
    have h4 : f = 0 := by
      apply Polynomial.taylor_injective (R := ℤ) 1
      rw [Polynomial.taylor_apply, map_zero]
      simpa using h3
    simp [h4]

/-- The closed form `q ^ N * (q ^ N + q ^ (-N) - 2) = (q ^ N - 1) ^ 2`, in powers of `q - 1`. -/
theorem one_add_X_pow_mul_alphaSq (N : ℕ) :
    (1 + X) ^ N * alphaSq N = ((1 + X) ^ N - 1) ^ 2 := by
  have h : (1 + X : PowerSeries ℤ) ^ N = expandAtOne (LaurentPolynomial.T (N : ℤ)) := by
    rw [← expandAtOne_T_one, ← map_pow, LaurentPolynomial.T_pow, mul_one]
  rw [h, alphaSq, ← map_one expandAtOne, ← map_sub, ← map_pow, ← map_mul]
  congr 1
  have h1 : (LaurentPolynomial.T (N : ℤ) : LaurentPolynomial ℤ) * LaurentPolynomial.T (-(N : ℤ))
      = 1 := by
    rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
  rw [mul_sub, mul_add, h1]
  ring

/-- The substitution on the monomial `(q - 1) ^ m * (α²) ^ n`. -/
theorem specialize_monomial (N m n : ℕ) :
    specialize N (X ^ m * PowerSeries.C (X ^ n)) = X ^ m * alphaSq N ^ n := by
  rw [← specializeHom_apply, map_mul, map_pow, map_pow PowerSeries.C, map_pow,
    specializeHom_apply, specializeHom_apply, specialize_X, specialize_C_X]

/-- Substituting into a constant series gives the constant back. -/
theorem subst_C_int (a : PowerSeries ℤ) (c : ℤ) :
    (PowerSeries.C c : PowerSeries ℤ).subst a = PowerSeries.C c :=
  subst_C c

/-- A series free of `α²` is not changed by the substitution. -/
theorem specialize_map_C (N : ℕ) (g : PowerSeries ℤ) :
    specialize N (PowerSeries.map (PowerSeries.C (R := ℤ)) g) = g := by
  ext k
  rw [specialize, coeff_mk, Finset.sum_eq_single (k, 0)]
  · rw [coeff_map, subst_C_int, coeff_C, if_pos rfl]
  · rintro ⟨i, j⟩ h hne
    simp only [Finset.mem_antidiagonal] at h
    have hj : j ≠ 0 := by
      rintro rfl
      apply hne
      have : i = k := by omega
      rw [this]
    rw [coeff_map, subst_C_int, coeff_C, if_neg hj]
  · intro hnot
    exact absurd (Finset.mem_antidiagonal.mpr (add_zero k)) hnot

/-! ### The expansion of a braid word -/

/-- Replacing `q` by `T⁴` in a Laurent polynomial is injective. -/
theorem mapDomain_four_mul_injective :
    Function.Injective
      (AddMonoidAlgebra.mapDomain (R := ℤ) (fun k : ℤ => 4 * k) :
        LaurentPolynomial ℤ → LaurentPolynomial ℤ) :=
  AddMonoidAlgebra.mapDomain_injective fun a b h => by
    have h4 : (4 : ℤ) ≠ 0 := by norm_num
    exact mul_left_cancel₀ h4 h

/-- Replacing `q` by `T⁴` sends `q ^ n` to `T ^ (4 * n)`. -/
theorem mapDomain_four_mul_T (n : ℤ) :
    AddMonoidAlgebra.mapDomain (fun k : ℤ => 4 * k) (LaurentPolynomial.T n : LaurentPolynomial ℤ) =
      LaurentPolynomial.T (4 * n) :=
  AddMonoidAlgebra.mapDomain_single

/-- Replacing `q` by `T⁴` sends `1` to `1`. -/
theorem mapDomain_four_mul_one :
    AddMonoidAlgebra.mapDomain (fun k : ℤ => 4 * k) (1 : LaurentPolynomial ℤ) = 1 := by
  have h := mapDomain_four_mul_T 0
  rwa [mul_zero, LaurentPolynomial.T_zero] at h

/-- Replacing `q` by `T⁴` is a ring homomorphism. -/
theorem mapDomain_four_mul_eq_mapDomainRingHom (p : LaurentPolynomial ℤ) :
    AddMonoidAlgebra.mapDomain (fun k : ℤ => 4 * k) p =
      AddMonoidAlgebra.mapDomainRingHom ℤ (AddMonoidHom.mulLeft (4 : ℤ)) p :=
  rfl

/-- Replacing `q` by `T⁴` is multiplicative. -/
theorem mapDomain_four_mul_mul (p p' : LaurentPolynomial ℤ) :
    AddMonoidAlgebra.mapDomain (fun k : ℤ => 4 * k) (p * p') =
      AddMonoidAlgebra.mapDomain (fun k : ℤ => 4 * k) p *
        AddMonoidAlgebra.mapDomain (fun k : ℤ => 4 * k) p' := by
  simp only [mapDomain_four_mul_eq_mapDomainRingHom, map_mul]

/-- Replacing `q` by `T⁴` does not change the value at `1`. -/
theorem eval₂_one_mapDomain_four_mul (J : LaurentPolynomial ℤ) :
    LaurentPolynomial.eval₂ (RingHom.id ℤ) 1
        (AddMonoidAlgebra.mapDomain (fun k : ℤ => 4 * k) J) =
      LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 J := by
  induction J using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [AddMonoidAlgebra.mapDomain_add, map_add, map_add, hp, hq]
  | C_mul_T n a =>
    rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.mapDomain_single,
      LaurentPolynomial.single_eq_C_mul_T, LaurentPolynomial.single_eq_C_mul_T, map_mul, map_mul,
      LaurentPolynomial.eval₂_T, LaurentPolynomial.eval₂_T, one_zpow, one_zpow]

/-- A braid word has at most one integral Melvin–Morton expansion. -/
theorem IsIntegralExpansion.unique {m : ℕ} {w : List (Fin (m - 1) × Bool)}
    {F G : PowerSeries (PowerSeries ℤ)} (hF : IsIntegralExpansion m w F)
    (hG : IsIntegralExpansion m w G) : F = G := by
  obtain ⟨J, hJ, hF⟩ := hF
  obtain ⟨J', hJ', hG⟩ := hG
  rw [← sub_eq_zero]
  apply eq_zero_of_forall_specialize_eq_zero
  intro N hN
  have hJJ : J N = J' N := mapDomain_four_mul_injective ((hJ N hN).trans (hJ' N hN).symm)
  rw [← specializeHom_apply, map_sub, specializeHom_apply, specializeHom_apply, hF N hN, hG N hN,
    hJJ, sub_self]

/-- A Laurent polynomial in `T⁴` has no term `T²`. -/
theorem coeff_two_mapDomain_four_mul (J : LaurentPolynomial ℤ) :
    (AddMonoidAlgebra.mapDomain (fun k : ℤ => 4 * k) J).coeff 2 = 0 := by
  change (Finsupp.mapDomain (fun k : ℤ => 4 * k) J.coeff) 2 = 0
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨k, hk⟩
  dsimp only at hk
  omega

end MelvinMorton
