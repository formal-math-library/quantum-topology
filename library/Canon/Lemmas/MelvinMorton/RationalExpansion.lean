/-
From the rational form of the state sum of a braid word to its integral Melvin–Morton
expansion.

Lemma-level file: no notion of the library is defined here.
-/
import Canon.Lemmas.MelvinMorton.IntegralExpansion
import Canon.Lemmas.MelvinMorton.RationalSpecialisation
import Canon.Lemmas.MelvinMorton.WeylSymmetry
import Canon.Lemmas.ColoredJones.Closure
import Canon.Lemmas.Burau.StateSum
import Canon.Lemmas.Burau.Symmetry
import Canon.Lemmas.LaurentPolynomial.ConwayVariable

/-!
# From the rational form of the state sum to the integral Melvin–Morton expansion

Rozansky's rationality theorem for the state sum of a braid word, evaluated at `t = q ^ N`
(`MelvinMorton.exists_forall_X_pow_dvd_normalisedStateSum_sub`), and the symmetry of the state
sum under `t ↦ t⁻¹` at `t = q ^ N` (`MelvinMorton.exists_coeff_normalisedStateSum_inv_eq`) are
turned here into the integral Melvin–Morton expansion of a knot.

* `MelvinMorton.expandAtPow`: the expansion of a Laurent polynomial in `t` at `t = q ^ N`,
  `q = 1 + X`, for an integer `N`.
* `MelvinMorton.ratSeries`: the series `∑ n, Pₙ / d ^ (2 * n + 1) * X ^ n` in `q - 1` and `α²`,
  and its values at `α² = q ^ N + q ^ (-N) - 2`.
* `MelvinMorton.invert_eq_of_forall_diagonalHom_eq`: a sequence of Laurent polynomials whose
  series takes the same values at `t = q ^ N` and `t = q ^ (-N)` for all `N ≥ 1` is symmetric.
* `MelvinMorton.CoeffTendsto`: coefficientwise convergence of a sequence of power series.
* `MelvinMorton.exists_coeffTendsto_normalisedStateSum`: the normalised state sums at
  `t = q ^ N` converge to a series with coefficients `R̂ n / Δ ^ (2 * n + 1)`, and `R̂ 0 = 1`.
* `MelvinMorton.invert_and_specialize_ratSeries`: the numerators are symmetric, and the series
  with the coefficients `P n / d ^ (2 * n + 1)` gives back the state sums at `t = q ^ N`.
* `MelvinMorton.exists_isIntegralExpansion_ratSeries`: a braid word whose permutation is a
  single cycle has the expansion `∑ n, Pₙ / d ^ (2 * n + 1) * X ^ n`, with `P 0 = 1`.
* `MelvinMorton.existsUnique_coeff_mul_pow_of_isCycleOn`,
  `MelvinMorton.existsUnique_coeff_mul_pow_of_isClosure`: Rozansky's rationality theorem for the
  integral Melvin–Morton expansion of such a word, and of a knot.
* `MelvinMorton.coeff_zero_mul_eq_one_of_isCycleOn`: the part free of `q - 1` of the expansion
  is the inverse of the Alexander polynomial.
-/

open scoped Manifold

namespace MelvinMorton

open PowerSeries

/-! ### Summing a double series along the antidiagonals -/

/-- The coefficient of `X ^ k` in `diagonalHom G` is the sum over `n + l = k` of the coefficient
of `X ^ l` in the coefficient of index `n` of `G`. -/
theorem coeff_diagonalHom (G : PowerSeries (PowerSeries ℤ)) (k : ℕ) :
    coeff k (diagonalHom G) = ∑ p ∈ Finset.antidiagonal k, coeff p.2 (coeff p.1 G) := by
  simp [diagonalHom]

/-- `diagonalHom G` is the sum of the series `∑ n, X ^ n * gₙ` in the `X`-adic topology: a
series that agrees with the partial sum of `E` terms modulo `X ^ E` has the coefficients of
`diagonalHom G` below `E`. -/
theorem coeff_eq_coeff_diagonalHom_of_X_pow_dvd {A : PowerSeries ℤ} {g : ℕ → PowerSeries ℤ}
    {E : ℕ} (h : X ^ E ∣ A - ∑ n ∈ Finset.range E, X ^ n * g n) {k : ℕ} (hk : k < E) :
    coeff k A = coeff k (diagonalHom (PowerSeries.mk g)) := by
  rw [X_pow_dvd_iff] at h
  have h1 := h k hk
  rw [map_sub, sub_eq_zero] at h1
  rw [h1, map_sum, coeff_diagonalHom,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff j (coeff i (PowerSeries.mk g)))]
  simp only [coeff_X_pow_mul', coeff_mk]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext n
  simp only [Finset.mem_range, Finset.mem_filter]
  omega

/-- The substitution `α² = q ^ N + q ^ (-N) - 2` is the substitution in every coefficient,
followed by the sum along the antidiagonals. -/
theorem specialize_eq_diagonalHom (N : ℕ) (F : PowerSeries (PowerSeries ℤ)) :
    specialize N F =
      diagonalHom (PowerSeries.map (substAlgHom (hasSubst_alphaSq N)).toRingHom F) := by
  ext k
  rw [coeff_specialize, coeff_diagonalHom]

/-! ### The expansion at `t = q ^ N` -/

/-- The expansion at `q = 1` of a Laurent polynomial in `t`, where `t = q ^ N` for an integer
`N`: the ring homomorphism `ℤ[t, t⁻¹] → ℤ⟦X⟧` sending `t` to `(1 + X) ^ N`. -/
noncomputable def expandAtPow (N : ℤ) : LaurentPolynomial ℤ →+* PowerSeries ℤ :=
  LaurentPolynomial.eval₂ (PowerSeries.C (R := ℤ)) (onePlusX ^ N)

/-- The expansion of `t ^ n` at `t = q ^ N` is `(1 + X) ^ (N * n)`. -/
theorem expandAtPow_T (N n : ℤ) :
    expandAtPow N (LaurentPolynomial.T n) = ((onePlusX ^ (N * n) : (PowerSeries ℤ)ˣ) :
      PowerSeries ℤ) := by
  rw [expandAtPow, LaurentPolynomial.eval₂_T, zpow_mul]

/-- The expansion of a constant is the constant series. -/
theorem expandAtPow_C (N : ℤ) (c : ℤ) :
    expandAtPow N (LaurentPolynomial.C c) = PowerSeries.C c := by
  rw [expandAtPow, LaurentPolynomial.eval₂_C]

/-- The expansion of `q ^ n` at `q = 1` is `(1 + X) ^ n`. -/
theorem expandAtOne_T_eq (n : ℤ) :
    expandAtOne (LaurentPolynomial.T n) = ((onePlusX ^ n : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) := by
  rw [expandAtOne, LaurentPolynomial.eval₂_T]

/-- For `N = 1` the expansion at `t = q ^ N` is the expansion at `q = 1`. -/
theorem expandAtPow_one : expandAtPow 1 = expandAtOne := by
  rw [expandAtPow, zpow_one]
  rfl

/-- The expansion at `t = q ^ (-N)` is the expansion at `t = q ^ N` after `t ↦ t⁻¹`. -/
theorem expandAtPow_neg (N : ℤ) (p : LaurentPolynomial ℤ) :
    expandAtPow (-N) p = expandAtPow N (LaurentPolynomial.invert p) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | C_mul_T n a =>
    rw [map_mul, map_mul, map_mul, LaurentPolynomial.invert_T, LaurentPolynomial.invert_C,
      expandAtPow_T, expandAtPow_T, expandAtPow_C, expandAtPow_C, neg_mul, mul_neg]

/-- The expansion of `t + t⁻¹ - 2` at `t = q ^ N` is the series `q ^ N + q ^ (-N) - 2`. -/
theorem expandAtPow_natCast_alpha (N : ℕ) :
    expandAtPow (N : ℤ) (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) - 2) = alphaSq N := by
  rw [alphaSq, map_sub, map_add, map_sub, map_add, expandAtPow_T, expandAtPow_T,
    expandAtOne_T_eq, expandAtOne_T_eq, mul_one, mul_neg, mul_one, map_ofNat, map_ofNat]

/-- The expansion at `t = q ^ N` of a polynomial in `α² = t + t⁻¹ - 2` is its value at the
series `q ^ N + q ^ (-N) - 2`. -/
theorem expandAtPow_aeval (N : ℕ) (P : Polynomial ℤ) :
    expandAtPow (N : ℤ) (Polynomial.aeval
      (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) - 2 : LaurentPolynomial ℤ) P) =
      Polynomial.aeval (alphaSq N) P := by
  rw [← expandAtPow_natCast_alpha, Polynomial.aeval_def, Polynomial.aeval_def,
    Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext_int _ _

/-- For `N ≥ 1` the expansion of `t - t⁻¹` at `t = q ^ N` is not zero. -/
theorem expandAtPow_T_sub_T_neg_ne_zero (N : ℕ) (hN : 1 ≤ N) :
    expandAtPow (N : ℤ) (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1)) ≠ 0 := by
  intro h
  have h1 := congrArg (coeff 1) h
  rw [map_sub, expandAtPow_T, expandAtPow_T, ← expandAtOne_T_eq, ← expandAtOne_T_eq, map_sub,
    coeff_expandAtOne_T, coeff_expandAtOne_T, Ring.choose_one_right, Ring.choose_one_right,
    map_zero] at h1
  have hN' : (1 : ℤ) ≤ N := by exact_mod_cast hN
  omega

/-! ### Series with coefficients `Pₙ / d ^ (2 * n + 1)` -/

/-- The series `∑ n, Pₙ(α²) / d(α²) ^ (2 * n + 1) * (q - 1) ^ n` in `q - 1` and `α²`, for
polynomials `Pₙ` and a series `dinv`, which stands for the inverse of a polynomial `d`. -/
noncomputable def ratSeries (P : ℕ → Polynomial ℤ) (dinv : PowerSeries ℤ) :
    PowerSeries (PowerSeries ℤ) :=
  PowerSeries.mk fun n => (P n : PowerSeries ℤ) * dinv ^ (2 * n + 1)

/-- The coefficients of `ratSeries P dinv`. -/
theorem coeff_ratSeries (P : ℕ → Polynomial ℤ) (dinv : PowerSeries ℤ) (n : ℕ) :
    coeff n (ratSeries P dinv) = (P n : PowerSeries ℤ) * dinv ^ (2 * n + 1) :=
  coeff_mk _ _

/-- The coefficients of `ratSeries P dinv`, times the powers of `d`, are the polynomials
`Pₙ`. -/
theorem coeff_ratSeries_mul_pow (P : ℕ → Polynomial ℤ) (d : Polynomial ℤ) (dinv : PowerSeries ℤ)
    (hd : (d : PowerSeries ℤ) * dinv = 1) (n : ℕ) :
    coeff n (ratSeries P dinv) * (d : PowerSeries ℤ) ^ (2 * n + 1) = (P n : PowerSeries ℤ) := by
  rw [coeff_ratSeries, mul_assoc, ← mul_pow, mul_comm dinv, hd, one_pow, mul_one]

/-- The value at `α² = q ^ N + q ^ (-N) - 2` of a polynomial in `α²`, seen as a series. -/
theorem subst_alphaSq_coe (N : ℕ) (P : Polynomial ℤ) :
    (P : PowerSeries ℤ).subst (alphaSq N) = expandAtPow (N : ℤ) (Polynomial.aeval
      (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) - 2 : LaurentPolynomial ℤ) P) := by
  rw [subst_coe (hasSubst_alphaSq N), expandAtPow_aeval]

/-- The value at `α² = q ^ N + q ^ (-N) - 2` of the inverse of a polynomial `d` in `α²` is
inverse to the expansion of `d(t + t⁻¹ - 2)` at `t = q ^ N`. -/
theorem expandAtPow_aeval_mul_subst (N : ℕ) (d : Polynomial ℤ) (dinv : PowerSeries ℤ)
    (hd : (d : PowerSeries ℤ) * dinv = 1) :
    expandAtPow (N : ℤ) (Polynomial.aeval
      (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) - 2 : LaurentPolynomial ℤ) d) *
      dinv.subst (alphaSq N) = 1 := by
  have h := congrArg (substAlgHom (hasSubst_alphaSq N)) hd
  rw [map_mul, map_one, coe_substAlgHom, subst_alphaSq_coe] at h
  exact h

/-- The value of `ratSeries P dinv` at `α² = q ^ N + q ^ (-N) - 2`: the sum of the series
`X ^ n * Pₙ(t + t⁻¹ - 2) / d(t + t⁻¹ - 2) ^ (2 * n + 1)` expanded at `t = q ^ N`. -/
theorem specialize_ratSeries (N : ℕ) (P : ℕ → Polynomial ℤ) (dinv : PowerSeries ℤ) :
    specialize N (ratSeries P dinv) = diagonalHom (PowerSeries.mk fun n =>
      expandAtPow (N : ℤ) (Polynomial.aeval
        (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) - 2 : LaurentPolynomial ℤ) (P n)) *
        dinv.subst (alphaSq N) ^ (2 * n + 1)) := by
  rw [specialize_eq_diagonalHom]
  congr 1
  ext1 n
  rw [coeff_map, coeff_mk, coeff_ratSeries]
  change substAlgHom (hasSubst_alphaSq N) _ = _
  rw [map_mul, map_pow, coe_substAlgHom, subst_alphaSq_coe]

/-! ### Symmetry of the numerators -/

/-- A polynomial in `α²` that vanishes as a power series is zero. -/
theorem eq_zero_of_coe_mul_pow_eq_zero (p d : Polynomial ℤ) (dinv : PowerSeries ℤ)
    (hd : (d : PowerSeries ℤ) * dinv = 1) (k : ℕ) (h : (p : PowerSeries ℤ) * dinv ^ k = 0) :
    p = 0 := by
  have h1 : (p : PowerSeries ℤ) = 0 := by
    have h2 := congrArg (fun f => f * (d : PowerSeries ℤ) ^ k) h
    simp only [zero_mul] at h2
    rwa [mul_assoc, ← mul_pow, mul_comm dinv, hd, one_pow, mul_one] at h2
  exact Polynomial.coe_injective ℤ (by rw [h1, Polynomial.coe_zero])

/-- **Symmetry from the two-sided specialisations.**  Let `R̂ n` be Laurent polynomials in `t`
and `d` a polynomial in `α² = t + t⁻¹ - 2` with inverse series `dinv`.  If for every `N ≥ 1`
the series `∑ n, X ^ n * R̂ₙ(t) / d ^ (2 * n + 1)` has the same expansion at `t = q ^ (-N)` as
at `t = q ^ N`, then every `R̂ n` is symmetric under `t ↦ t⁻¹`. -/
theorem invert_eq_of_forall_diagonalHom_eq (Rh : ℕ → LaurentPolynomial ℤ) (d : Polynomial ℤ)
    (dinv : PowerSeries ℤ) (hd : (d : PowerSeries ℤ) * dinv = 1)
    (h : ∀ N : ℕ, 1 ≤ N →
      diagonalHom (PowerSeries.mk fun n => expandAtPow (N : ℤ) (LaurentPolynomial.invert (Rh n)) *
        dinv.subst (alphaSq N) ^ (2 * n + 1)) =
      diagonalHom (PowerSeries.mk fun n => expandAtPow (N : ℤ) (Rh n) *
        dinv.subst (alphaSq N) ^ (2 * n + 1))) (n : ℕ) :
    LaurentPolynomial.invert (Rh n) = Rh n := by
  -- the antisymmetric parts, made symmetric by the factor `t - t⁻¹`
  have hsym : ∀ n, LaurentPolynomial.invert ((LaurentPolynomial.invert (Rh n) - Rh n) *
      (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1))) =
      (LaurentPolynomial.invert (Rh n) - Rh n) *
        (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1)) := by
    intro n
    rw [map_mul, map_sub, map_sub, LaurentPolynomial.invert_T, LaurentPolynomial.invert_T,
      neg_neg]
    rw [LaurentPolynomial.involutive_invert (Rh n)]
    ring
  choose p hp using fun n =>
    LaurentPolynomial.exists_aeval_T_add_T_neg_sub_two_eq_of_invert_eq (hsym n)
  -- the series with these numerators vanishes at every `N ≥ 1`
  have hzero : ratSeries p dinv = 0 := by
    apply eq_zero_of_forall_specialize_eq_zero
    intro N hN
    rw [specialize_ratSeries]
    have hmk : (PowerSeries.mk fun n => expandAtPow (N : ℤ) (Polynomial.aeval
        (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) - 2 : LaurentPolynomial ℤ) (p n)) *
        dinv.subst (alphaSq N) ^ (2 * n + 1)) =
        PowerSeries.C (expandAtPow (N : ℤ) (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1))) *
          ((PowerSeries.mk fun n => expandAtPow (N : ℤ) (LaurentPolynomial.invert (Rh n)) *
            dinv.subst (alphaSq N) ^ (2 * n + 1)) -
          PowerSeries.mk fun n => expandAtPow (N : ℤ) (Rh n) *
            dinv.subst (alphaSq N) ^ (2 * n + 1)) := by
      ext1 n
      rw [coeff_mk, coeff_C_mul]
      simp only [coeff_mk, map_sub, map_mul, hp]
      ring
    rw [hmk, map_mul, diagonalHom.map_sub, h N hN, sub_self, mul_zero]
  -- hence the numerators vanish
  have hpn : p n = 0 := by
    have h1 := congrArg (coeff n) hzero
    rw [coeff_ratSeries, map_zero] at h1
    exact eq_zero_of_coe_mul_pow_eq_zero (p n) d dinv hd _ h1
  have hq := hp n
  rw [hpn, map_zero] at hq
  have h2 := congrArg expandAtOne hq
  rw [map_zero, map_mul] at h2
  have h3 : expandAtOne (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1)) ≠ 0 := by
    have := expandAtPow_T_sub_T_neg_ne_zero 1 le_rfl
    rwa [Nat.cast_one, expandAtPow_one] at this
  have h4 : expandAtOne (LaurentPolynomial.invert (Rh n) - Rh n) = 0 := by
    rcases mul_eq_zero.mp h2.symm with h5 | h5
    · exact h5
    · exact absurd h5 h3
  rw [← map_zero expandAtOne] at h4
  exact sub_eq_zero.mp (expandAtOne_injective h4)

/-! ### Coefficientwise convergence -/

/-- The power series `A M` converge coefficientwise to `B`: for every `E` the coefficients of
`X ^ k`, `k < E`, of `A M` are those of `B` for all large `M`. -/
def CoeffTendsto (A : ℕ → PowerSeries ℤ) (B : PowerSeries ℤ) : Prop :=
  ∀ E : ℕ, ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ k : ℕ, k < E → coeff k (A M) = coeff k B

/-- A coefficientwise limit is unique. -/
theorem CoeffTendsto.unique {A : ℕ → PowerSeries ℤ} {B B' : PowerSeries ℤ}
    (h : CoeffTendsto A B) (h' : CoeffTendsto A B') : B = B' := by
  ext k
  obtain ⟨M₀, hM₀⟩ := h (k + 1)
  obtain ⟨M₁, hM₁⟩ := h' (k + 1)
  rw [← hM₀ (max M₀ M₁) (le_max_left _ _) k (Nat.lt_succ_self k),
    hM₁ (max M₀ M₁) (le_max_right _ _) k (Nat.lt_succ_self k)]

/-- A sequence that is constant from some index on converges coefficientwise. -/
theorem coeffTendsto_of_eq {A : ℕ → PowerSeries ℤ} {B : PowerSeries ℤ} (M₀ : ℕ)
    (h : ∀ M : ℕ, M₀ ≤ M → A M = B) : CoeffTendsto A B :=
  fun _ => ⟨M₀, fun M hM k _ => by rw [h M hM]⟩

/-! ### From the rational form of the state sum to the expansion -/

section Assembly

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- Numerators that give the normalised state sums at every `t = τ` with constant coefficient
`1`, shifted by the powers of `t` of the normalisation, give them at `t = (1 + X) ^ N` over the
Alexander polynomial. -/
theorem coeffTendsto_normalisedStateSum_of_forall_X_pow_dvd (w : List (Crossing ι)) (o : ι)
    (R : ℕ → LaurentPolynomial ℤ)
    (hR : ∀ τ : (PowerSeries ℤ)ˣ, PowerSeries.constantCoeff (τ : PowerSeries ℤ) = 1 →
      ∀ V : PowerSeries ℤ, V * LaurentPolynomial.eval₂ PowerSeries.C τ
          (1 - cutMatrix Burau.tUnit w o).det = 1 →
      ∀ E : ℕ, ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
        (PowerSeries.X : PowerSeries ℤ) ^ E ∣ normalisedStateSum τ onePlusX w o M -
          ∑ n ∈ Finset.range E, PowerSeries.X ^ n *
            (LaurentPolynomial.eval₂ PowerSeries.C τ (R n) * V ^ (2 * n + 1)))
    (N : ℤ) (u : PowerSeries ℤ)
    (hu : expandAtPow N (LaurentPolynomial.T (((Fintype.card ι : ℤ) - 1 - exponentSum w) / 2) *
        (1 - cutMatrix Burau.tUnit w o).det) * u = 1) :
    CoeffTendsto (fun M => normalisedStateSum (onePlusX ^ N) onePlusX w o M)
      (diagonalHom (PowerSeries.mk fun n => expandAtPow N (LaurentPolynomial.T
        ((2 * (n : ℤ) + 1) * (((Fintype.card ι : ℤ) - 1 - exponentSum w) / 2)) * R n) *
          u ^ (2 * n + 1))) := by
  set k : ℤ := ((Fintype.card ι : ℤ) - 1 - exponentSum w) / 2 with hk
  intro E
  have hV : u * expandAtPow N (LaurentPolynomial.T k) *
      LaurentPolynomial.eval₂ PowerSeries.C (onePlusX ^ N)
        (1 - cutMatrix Burau.tUnit w o).det = 1 := by
    rw [map_mul] at hu
    rw [← hu]
    change _ * expandAtPow N _ = _
    ring
  obtain ⟨M₀, hM₀⟩ := hR (onePlusX ^ N) (constantCoeff_onePlusX_zpow N) _ hV E
  refine ⟨M₀, fun M hM j hj => ?_⟩
  have h2 : ∀ n : ℕ, LaurentPolynomial.eval₂ PowerSeries.C (onePlusX ^ N) (R n) *
      (u * expandAtPow N (LaurentPolynomial.T k)) ^ (2 * n + 1) =
      expandAtPow N (LaurentPolynomial.T ((2 * (n : ℤ) + 1) * k) * R n) * u ^ (2 * n + 1) := by
    intro n
    change expandAtPow N (R n) * _ = _
    rw [map_mul, mul_pow, ← map_pow, LaurentPolynomial.T_pow]
    push_cast
    ring
  have h1 := hM₀ M hM
  simp only [h2] at h1
  exact coeff_eq_coeff_diagonalHom_of_X_pow_dvd h1 hj

/-- **Rationality at `t = q ^ N`.**  For a word whose permutation is a full cycle there are
Laurent polynomials `R̂ n` in `t` with integer coefficients, the first of them `1`, such that,
for every integer `N`, the normalised state sums at `t = (1 + X) ^ N`, `Q = 1 + X` converge
coefficientwise to the series with coefficients `R̂ n / Δ ^ (2 * n + 1)` at `t = (1 + X) ^ N`,
where `Δ = t ^ k * det (1 - cutMatrix t w o)` and `k = (card ι - 1 - exponentSum w) / 2`. -/
theorem exists_coeffTendsto_normalisedStateSum (w : List (Crossing ι))
    (hw : (wordPerm w).IsCycleOn (Set.univ : Set ι)) (o : ι) :
    ∃ Rh : ℕ → LaurentPolynomial ℤ, Rh 0 = 1 ∧ ∀ (N : ℤ) (u : PowerSeries ℤ),
      expandAtPow N (LaurentPolynomial.T (((Fintype.card ι : ℤ) - 1 - exponentSum w) / 2) *
        (1 - cutMatrix Burau.tUnit w o).det) * u = 1 →
      CoeffTendsto (fun M => normalisedStateSum (onePlusX ^ N) onePlusX w o M)
        (diagonalHom (PowerSeries.mk fun n => expandAtPow N (Rh n) * u ^ (2 * n + 1))) := by
  obtain ⟨R, hR0, hR⟩ := exists_forall_X_pow_dvd_normalisedStateSum_sub w hw o
  refine ⟨fun n => LaurentPolynomial.T
      ((2 * (n : ℤ) + 1) * (((Fintype.card ι : ℤ) - 1 - exponentSum w) / 2)) * R n, ?_,
    coeffTendsto_normalisedStateSum_of_forall_X_pow_dvd w o R hR⟩
  dsimp only
  rw [hR0, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_zero]
  congr 1
  push_cast
  ring

/-- **From the rational form of the state sum to the expansion.**  Let `w` be a word whose
permutation is a single cycle, with normalised state sums that converge, at `t = (1 + X) ^ N`
for every integer `N`, to the series with coefficients `R̂ n / Δ ^ (2 * n + 1)`, and whose
normalised state sums at `t = (1 + X) ^ (-N)` converge to the normalised state sum at
`t = (1 + X) ^ N`, `N ≥ 1`.  Let `Δ` be a polynomial `d` in `α² = t + t⁻¹ - 2` with inverse
series `dinv`.  Then the numerators `R̂ n` are symmetric, and for polynomials `P n` in `α²` that
give them the series `∑ n, Pₙ / d ^ (2 * n + 1) * X ^ n` has the value `normalisedStateSum` at
`α² = q ^ N + q ^ (-N) - 2`, for every `N ≥ 1`. -/
theorem invert_and_specialize_ratSeries (w : List (Crossing ι))
    (hw : (wordPerm w).IsCycleOn (Set.univ : Set ι)) (o : ι)
    (Rh : ℕ → LaurentPolynomial ℤ) (Δ : LaurentPolynomial ℤ)
    (hlim : ∀ (N : ℤ) (u : PowerSeries ℤ), expandAtPow N Δ * u = 1 →
      CoeffTendsto (fun M => normalisedStateSum (onePlusX ^ N) onePlusX w o M)
        (diagonalHom (PowerSeries.mk fun n => expandAtPow N (Rh n) * u ^ (2 * n + 1))))
    (hC : ∀ N : ℕ, 1 ≤ N →
      CoeffTendsto (fun M => normalisedStateSum (onePlusX ^ N)⁻¹ onePlusX w o M)
        (normalisedStateSum (onePlusX ^ N) onePlusX w o (N - 1)))
    (d : Polynomial ℤ) (dinv : PowerSeries ℤ) (hd : (d : PowerSeries ℤ) * dinv = 1)
    (hΔ : Polynomial.aeval
      (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) - 2 : LaurentPolynomial ℤ) d = Δ) :
    (∀ n, LaurentPolynomial.invert (Rh n) = Rh n) ∧
    ∀ P : ℕ → Polynomial ℤ,
      (∀ n, Polynomial.aeval
        (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) - 2 : LaurentPolynomial ℤ) (P n) =
          Rh n) →
      ∀ N : ℕ, 1 ≤ N → specialize N (ratSeries P dinv) =
        normalisedStateSum (onePlusX ^ N) onePlusX w o (N - 1) := by
  -- the inverse of `Δ` at `t = q ^ N` and at `t = q ^ (-N)`
  have hu : ∀ N : ℕ, expandAtPow (N : ℤ) Δ * dinv.subst (alphaSq N) = 1 := by
    intro N
    rw [← hΔ]
    exact expandAtPow_aeval_mul_subst N d dinv hd
  have hu' : ∀ N : ℕ, expandAtPow (-(N : ℤ)) Δ * dinv.subst (alphaSq N) = 1 := by
    intro N
    rw [expandAtPow_neg, ← hΔ, LaurentPolynomial.invert_aeval_T_add_T_neg_sub_two]
    exact expandAtPow_aeval_mul_subst N d dinv hd
  -- the value at `t = q ^ N`
  have hA : ∀ N : ℕ, 1 ≤ N → normalisedStateSum (onePlusX ^ N) onePlusX w o (N - 1) =
      diagonalHom (PowerSeries.mk fun n => expandAtPow (N : ℤ) (Rh n) *
        dinv.subst (alphaSq N) ^ (2 * n + 1)) := by
    intro N hN
    refine CoeffTendsto.unique (coeffTendsto_of_eq (N - 1) fun M hM => ?_)
      (hlim (N : ℤ) _ (hu N))
    rw [zpow_natCast]
    exact normalisedStateSum_eq_of_le onePlusX N hN w hw o M hM
  -- symmetry
  have hsym : ∀ n, LaurentPolynomial.invert (Rh n) = Rh n := by
    apply invert_eq_of_forall_diagonalHom_eq _ d dinv hd
    intro N hN
    rw [← hA N hN]
    have h1 := hlim (-(N : ℤ)) _ (hu' N)
    rw [zpow_neg, zpow_natCast] at h1
    have h2 := CoeffTendsto.unique h1 (hC N hN)
    rw [← h2]
    congr 2
    funext n
    rw [expandAtPow_neg]
  refine ⟨hsym, fun P hP N hN => ?_⟩
  rw [specialize_ratSeries, hA N hN]
  congr 2
  funext n
  rw [hP]

end Assembly

/-! ### The expansion of a braid word whose closure is a knot -/

/-- The value at `t = 1` of a polynomial in `t + t⁻¹ - 2` is its constant coefficient. -/
theorem eval₂_one_aeval (d : Polynomial ℤ) :
    LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 (Polynomial.aeval
      (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) - 2 : LaurentPolynomial ℤ) d) =
      d.coeff 0 := by
  rw [Polynomial.aeval_def, Polynomial.hom_eval₂, map_sub, map_add, LaurentPolynomial.eval₂_T,
    LaurentPolynomial.eval₂_T, map_ofNat, Polynomial.coeff_zero_eq_eval_zero]
  have h : ((LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ)).comp
      (algebraMap ℤ (LaurentPolynomial ℤ))) = RingHom.id ℤ := RingHom.ext_int _ _
  rw [h, Polynomial.eval₂_id]
  congr 1

/-- **The expansion of limits of the normalised state sums.**  For a word `w` on `m ≥ 1` strands
whose permutation is a single cycle, Laurent polynomials `R̂ n` in `t` with
`∑ n, R̂ n / Δ ^ (2 * n + 1) * X ^ n` the limit of the normalised state sums at `t = q ^ N` for
every integer `N`, `Δ` the Alexander polynomial, are polynomials `P n` in `α² = t + t⁻¹ - 2`, and
these give the integral Melvin–Morton expansion of `w`. -/
theorem exists_isIntegralExpansion_ratSeries_of_coeffTendsto {m : ℕ} (hm : 0 < m)
    (w : List (Fin (m - 1) × Bool)) (hw : (Braid.strandPerm w).IsCycleOn Set.univ)
    (Rh : ℕ → LaurentPolynomial ℤ)
    (hRh : ∀ (N : ℤ) (u : PowerSeries ℤ),
      expandAtPow N (Burau.alexander (Braid.BraidGroup.mk m (FreeGroup.mk w))) * u = 1 →
      CoeffTendsto (fun M => normalisedStateSum (onePlusX ^ N) onePlusX
          (w.reverse.map ColoredJones.toCrossing) (⟨0, hm⟩ : Fin m) M)
        (diagonalHom (PowerSeries.mk fun n => expandAtPow N (Rh n) * u ^ (2 * n + 1)))) :
    ∃ (P : ℕ → Polynomial ℤ) (d : Polynomial ℤ) (dinv : PowerSeries ℤ),
      (∀ n, Polynomial.aeval
        (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) - 2 : LaurentPolynomial ℤ) (P n) =
          Rh n) ∧
      (d : PowerSeries ℤ) * dinv = 1 ∧
      Polynomial.aeval
          (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) - 2 : LaurentPolynomial ℤ) d =
        Burau.alexander (Braid.BraidGroup.mk m (FreeGroup.mk w)) ∧
      IsIntegralExpansion m w (ratSeries P dinv) := by
  have he : Even ((m : ℤ) - 1 - ColoredJones.wordExponent w) :=
    ColoredJones.even_of_isCycleOn hm w hw
  have hcyc : (wordPerm (w.reverse.map ColoredJones.toCrossing)).IsCycleOn Set.univ := by
    rw [ColoredJones.wordPerm_map_toCrossing, ColoredJones.strandPerm_reverse]
    exact hw.inv
  -- the Alexander polynomial as a polynomial in `α²`
  obtain ⟨d, hd⟩ := LaurentPolynomial.exists_aeval_T_add_T_neg_sub_two_eq_of_invert_eq
    (Burau.invert_alexander (Braid.BraidGroup.mk m (FreeGroup.mk w)) (by
      rw [Burau.toAdd_exponentSum_mk_eq_wordExponent, Nat.cast_pred hm]
      exact he))
  -- the inverse of `d` as a power series
  have hd0 : IsUnit (d : PowerSeries ℤ) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply,
      Polynomial.coeff_coe, ← eval₂_one_aeval, hd, Burau.eval₂_one_alexander_of_isCycleOn]
    · exact isUnit_one
    · have h1 := hw.inv
      rwa [Braid.strandPerm_eq_toPerm_inv, inv_inv] at h1
  obtain ⟨dinv, hdinv⟩ := hd0.exists_right_inv
  -- symmetry of the numerators
  obtain ⟨hsym, hspec⟩ := invert_and_specialize_ratSeries
    (w.reverse.map ColoredJones.toCrossing) hcyc (⟨0, hm⟩ : Fin m) Rh _ hRh
    (fun N hN E => exists_coeff_normalisedStateSum_inv_eq hm w.reverse hcyc N hN E)
    d dinv hdinv hd
  choose P hP using fun n =>
    LaurentPolynomial.exists_aeval_T_add_T_neg_sub_two_eq_of_invert_eq (hsym n)
  refine ⟨P, d, dinv, hP, hdinv, hd, ?_⟩
  -- the expansion
  refine ⟨fun N => normalisedStateSum (Burau.tUnit ^ N) Burau.tUnit
    (w.reverse.map ColoredJones.toCrossing) (⟨0, hm⟩ : Fin m) (N - 1), fun N hN => ?_,
    fun N hN => ?_⟩
  · have h4 : Units.map ((AddMonoidAlgebra.mapDomainRingHom ℤ (AddMonoidHom.mulLeft (4 : ℤ)) :
        LaurentPolynomial ℤ →+* LaurentPolynomial ℤ) : LaurentPolynomial ℤ →* LaurentPolynomial ℤ)
        Burau.tUnit = ColoredJones.v ^ 2 := by
      apply Units.ext
      rw [ColoredJones.val_Q]
      exact mapDomain_four_mul_T 1
    rw [ColoredJones.normalized_eq_normalisedStateSum N m hN hm w he,
      mapDomain_four_mul_eq_mapDomainRingHom, map_normalisedStateSum, map_pow, h4]
  · have h1 : Units.map (expandAtOne : LaurentPolynomial ℤ →* PowerSeries ℤ) Burau.tUnit =
        onePlusX := by
      apply Units.ext
      rw [coe_onePlusX]
      exact expandAtOne_T_one
    rw [hspec P hP N hN, map_normalisedStateSum, map_pow, h1]

/-- **The integral Melvin–Morton expansion of a braid word whose closure is a knot.**  For a
word `w` on `m ≥ 1` strands whose permutation of the strands is a single cycle there are
polynomials `P n` with integer coefficients, the first of them `1`, and a polynomial `d` with
inverse series `dinv`, such that `d` at `α² = t + t⁻¹ - 2` is the Alexander polynomial of the
braid of `w` and the series `∑ n, Pₙ / d ^ (2 * n + 1) * X ^ n` is the integral Melvin–Morton
expansion of `w`. -/
theorem exists_isIntegralExpansion_ratSeries {m : ℕ} (hm : 0 < m)
    (w : List (Fin (m - 1) × Bool)) (hw : (Braid.strandPerm w).IsCycleOn Set.univ) :
    ∃ (P : ℕ → Polynomial ℤ) (d : Polynomial ℤ) (dinv : PowerSeries ℤ),
      P 0 = 1 ∧ (d : PowerSeries ℤ) * dinv = 1 ∧
      Polynomial.aeval
          (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) - 2 : LaurentPolynomial ℤ) d =
        Burau.alexander (Braid.BraidGroup.mk m (FreeGroup.mk w)) ∧
      IsIntegralExpansion m w (ratSeries P dinv) := by
  have hcyc : (wordPerm (w.reverse.map ColoredJones.toCrossing)).IsCycleOn Set.univ := by
    rw [ColoredJones.wordPerm_map_toCrossing, ColoredJones.strandPerm_reverse]
    exact hw.inv
  -- the Alexander polynomial as a power of `t` times the determinant
  have hΔ : Burau.alexander (Braid.BraidGroup.mk m (FreeGroup.mk w)) =
      LaurentPolynomial.T (((Fintype.card (Fin m) : ℤ) - 1 -
        exponentSum (w.reverse.map ColoredJones.toCrossing)) / 2) *
        (1 - cutMatrix Burau.tUnit (w.reverse.map ColoredJones.toCrossing)
          (⟨0, hm⟩ : Fin m)).det := by
    rw [Burau.alexander_eq, Burau.det_one_sub_cutMatrix,
      Burau.toAdd_exponentSum_mk_eq_wordExponent, Nat.cast_pred hm,
      ColoredJones.exponentSum_map_toCrossing, ColoredJones.wordExponent_reverse,
      Fintype.card_fin]
  -- rationality of the state sum
  obtain ⟨Rh, hRh0, hRh⟩ := exists_coeffTendsto_normalisedStateSum
    (w.reverse.map ColoredJones.toCrossing) hcyc (⟨0, hm⟩ : Fin m)
  rw [← hΔ] at hRh
  obtain ⟨P, d, dinv, hP, hdinv, hd, hF⟩ :=
    exists_isIntegralExpansion_ratSeries_of_coeffTendsto hm w hw Rh hRh
  refine ⟨P, d, dinv, ?_, hdinv, hd, hF⟩
  apply LaurentPolynomial.aeval_T_add_T_neg_sub_two_injective
  rw [hP 0, hRh0, map_one]

/-- **Rozansky's rationality of the integral Melvin–Morton expansion.**  For a braid word `w`
on `m ≥ 1` strands whose permutation of the strands is a single cycle, so that its closure is a
knot, there is exactly one sequence of polynomials `P n` with integer coefficients such that
the integral Melvin–Morton expansion of `w` has the coefficients `P n / d ^ (2 * n + 1)`, with
`d` the Alexander polynomial of the braid of `w` as a polynomial in `α² = t + t⁻¹ - 2`. -/
theorem existsUnique_coeff_mul_pow_of_isCycleOn {m : ℕ} (hm : 0 < m)
    (w : List (Fin (m - 1) × Bool)) (hw : (Braid.strandPerm w).IsCycleOn Set.univ) :
    ∃! P : ℕ → Polynomial ℤ,
      ∃ (F : PowerSeries (PowerSeries ℤ)) (d : Polynomial ℤ),
        IsIntegralExpansion m w F ∧
        Polynomial.aeval
            (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) - 2 : LaurentPolynomial ℤ) d =
          Burau.alexander (Braid.BraidGroup.mk m (FreeGroup.mk w)) ∧
        ∀ n : ℕ, PowerSeries.coeff n F * (d : PowerSeries ℤ) ^ (2 * n + 1) =
          (P n : PowerSeries ℤ) := by
  obtain ⟨P, d, dinv, -, hdinv, hd, hF⟩ := exists_isIntegralExpansion_ratSeries hm w hw
  refine ⟨P, ⟨ratSeries P dinv, d, hF, hd, coeff_ratSeries_mul_pow P d dinv hdinv⟩, ?_⟩
  rintro P' ⟨F', d', hF', hd', hP'⟩
  funext n
  apply Polynomial.coe_injective ℤ
  have h1 : F' = ratSeries P dinv := hF'.unique hF
  have h2 : d' = d :=
    LaurentPolynomial.aeval_T_add_T_neg_sub_two_injective (hd'.trans hd.symm)
  rw [← hP' n, h1, h2, coeff_ratSeries_mul_pow P d dinv hdinv]

/-- **The Melvin–Morton value of the expansion.**  For a braid word `w` on `m ≥ 1` strands
whose permutation of the strands is a single cycle, the part free of `q - 1` of the integral
Melvin–Morton expansion of `w` is the inverse of the Alexander polynomial of the braid of `w`,
written as a polynomial `d` in `α² = t + t⁻¹ - 2`. -/
theorem coeff_zero_mul_eq_one_of_isCycleOn {m : ℕ} (hm : 0 < m)
    (w : List (Fin (m - 1) × Bool)) (hw : (Braid.strandPerm w).IsCycleOn Set.univ)
    {F : PowerSeries (PowerSeries ℤ)} (hF : IsIntegralExpansion m w F) {d : Polynomial ℤ}
    (hd : Polynomial.aeval
        (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) - 2 : LaurentPolynomial ℤ) d =
      Burau.alexander (Braid.BraidGroup.mk m (FreeGroup.mk w))) :
    PowerSeries.coeff 0 F * (d : PowerSeries ℤ) = 1 := by
  obtain ⟨P, d', dinv, hP0, hdinv, hd', hF'⟩ := exists_isIntegralExpansion_ratSeries hm w hw
  have h1 : F = ratSeries P dinv := hF.unique hF'
  have h2 : d = d' :=
    LaurentPolynomial.aeval_T_add_T_neg_sub_two_injective (hd.trans hd'.symm)
  rw [h1, h2, coeff_ratSeries, hP0, Polynomial.coe_one, one_mul, mul_zero, zero_add, pow_one,
    mul_comm, hdinv]

/-- **Rozansky's rationality of the integral Melvin–Morton expansion.**  For a knot `K`, the
closure of the braid of a word `w`, there is exactly one sequence of polynomials `P n` with
integer coefficients such that the integral Melvin–Morton expansion of `w` has the coefficients
`P n / d ^ (2 * n + 1)`, with `d` the Alexander polynomial of `K` as a polynomial in
`α² = t + t⁻¹ - 2`. -/
theorem existsUnique_coeff_mul_pow_of_isClosure {m : ℕ} (w : List (Fin (m - 1) × Bool))
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (h : Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) K) :
    ∃! P : ℕ → Polynomial ℤ,
      ∃ (F : PowerSeries (PowerSeries ℤ)) (d : Polynomial ℤ),
        IsIntegralExpansion m w F ∧
        Polynomial.aeval
            (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) - 2 : LaurentPolynomial ℤ) d =
          Burau.alexander (Braid.BraidGroup.mk m (FreeGroup.mk w)) ∧
        ∀ n : ℕ, PowerSeries.coeff n F * (d : PowerSeries ℤ) ^ (2 * n + 1) =
          (P n : PowerSeries ℤ) := by
  obtain ⟨hm, hcyc⟩ := ColoredJones.isCycleOn_of_isClosure w K h
  exact existsUnique_coeff_mul_pow_of_isCycleOn hm w hcyc

end MelvinMorton
