import Canon.RingTheory.GradedCompletionExp
import Canon.Lemmas.RingTheory.GradedCompletion
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Canon.Lemmas.PowerSeries.LogOf
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Module

/-!
# The exponential and the logarithm of a graded completion

This file has three parts.

* The basic properties of `GradedCompletion.exp`: its terms of low degree, `exp 0 = 1`, and the
  addition formula `exp (x + y) = exp x * exp y` for commuting elements without a term of degree
  `0`.
* The two identities `log (1 + (exp X - 1)) = X` and `exp (log (1 + X)) = 1 + X` of formal power
  series with rational coefficients, for Mathlib's `PowerSeries.exp ℚ` and `PowerSeries.log ℚ`,
  proved by comparing derivatives.
* A power series `F` in one variable with rational coefficients can be evaluated at a power series
  `x` without constant term over any algebra: the coefficient of degree `d` of `F(x)` is the
  finite sum `∑ F_n (x ^ n)_d` over `n ≤ d`. Evaluation at `x` respects products and
  substitution, `GradedCompletion.exp` and `GradedCompletion.log` are the evaluations of the
  formal series `PowerSeries.exp ℚ` and `PowerSeries.log ℚ`, and `log (exp x) = x` and
  `exp (log g) = g` follow from the identities of formal series. Further properties:
  compatibility with maps of completions, the terms of degree at most `2`, the exponential of a
  homogeneous element of degree `1`, and the term of degree `2` of the
  Baker–Campbell–Hausdorff series `log (exp x * exp y)`.
-/

open PowerSeries

namespace GradedCompletion

section Semiring

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
  {𝒜 : ℕ → Submodule R A} [SetLike.GradedMonoid 𝒜]

/-- An element without a term of degree `0` is a power series without constant term. -/
theorem constantCoeff_coe_of_component_zero {x : GradedCompletion 𝒜}
    (hx : component 𝒜 0 x = 0) : constantCoeff (x : PowerSeries A) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  exact hx

/-- A power of a power series without constant term has no terms of degree below the exponent. -/
theorem coeff_pow_eq_zero_of_lt {x : PowerSeries A} (hx : constantCoeff x = 0) {d n : ℕ}
    (h : d < n) : coeff d (x ^ n) = 0 := by
  obtain ⟨y, rfl⟩ := X_dvd_iff.mpr hx
  rw [(commute_X y).symm.mul_pow n]
  exact X_pow_dvd_iff.mp (dvd_mul_right _ _) d h

/-- A product of powers of two power series without constant term has no terms of degree below
the sum of the exponents. -/
theorem coeff_pow_mul_pow_eq_zero_of_lt {x y : PowerSeries A} (hx : constantCoeff x = 0)
    (hy : constantCoeff y = 0) {d i j : ℕ} (h : d < i + j) : coeff d (x ^ i * y ^ j) = 0 := by
  obtain ⟨x', rfl⟩ := X_dvd_iff.mpr hx
  obtain ⟨y', rfl⟩ := X_dvd_iff.mpr hy
  rw [(commute_X x').symm.mul_pow i, (commute_X y').symm.mul_pow j]
  have h1 : X ^ i * x' ^ i * (X ^ j * y' ^ j) = X ^ (i + j) * (x' ^ i * y' ^ j) := by
    rw [mul_assoc, ← mul_assoc (x' ^ i), (commute_X_pow (x' ^ i) j).eq, pow_add]
    simp only [mul_assoc]
  rw [h1]
  exact X_pow_dvd_iff.mp (dvd_mul_right _ _) d h

/-- For a power series without constant term, a sum of multiples of the terms of degree `d` of
its powers may be extended to any larger range of exponents. -/
theorem sum_range_coeff_pow {x : PowerSeries A} (hx : constantCoeff x = 0) (c : ℕ → R) {d N : ℕ}
    (h : d ≤ N) :
    ∑ n ∈ Finset.range (N + 1), c n • coeff d (x ^ n) =
      ∑ n ∈ Finset.range (d + 1), c n • coeff d (x ^ n) := by
  symm
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun n _ hn => ?_
  rw [coeff_pow_eq_zero_of_lt hx (by simpa using hn), smul_zero]

end Semiring

section Exp

variable {R A : Type*} [CommSemiring R] [Algebra ℚ R] [Semiring A] [Algebra R A]
  {𝒜 : ℕ → Submodule R A} [SetLike.GradedMonoid 𝒜]

/-- The power series of `exp x`, coefficient by coefficient. -/
theorem coeff_exp (x : GradedCompletion 𝒜) (d : ℕ) :
    coeff d ((exp x : GradedCompletion 𝒜) : PowerSeries A) =
      ∑ n ∈ Finset.range (d + 1),
        algebraMap ℚ R ((n.factorial : ℚ)⁻¹) • coeff d ((x : PowerSeries A) ^ n) := by
  simp only [exp, coeff_mk]

/-- The term of degree `d` of `exp x` is the sum over `n ≤ d` of the terms of degree `d` of
`x ^ n / n!`. -/
theorem component_exp (x : GradedCompletion 𝒜) (d : ℕ) :
    component 𝒜 d (exp x) =
      ∑ n ∈ Finset.range (d + 1), algebraMap ℚ R ((n.factorial : ℚ)⁻¹) • component 𝒜 d (x ^ n) :=
  coeff_exp x d

/-- For `x` without a term of degree `0`, the coefficient of degree `d` of `exp x` is that of any
partial sum of the exponential series with more than `d` terms. -/
theorem coeff_exp_of_le {x : GradedCompletion 𝒜} (hx : component 𝒜 0 x = 0) {d N : ℕ}
    (h : d ≤ N) :
    coeff d ((exp x : GradedCompletion 𝒜) : PowerSeries A) =
      coeff d (∑ n ∈ Finset.range (N + 1),
        algebraMap ℚ R ((n.factorial : ℚ)⁻¹) • (x : PowerSeries A) ^ n) := by
  rw [coeff_exp, map_sum]
  simp only [coeff_smul]
  exact (sum_range_coeff_pow (constantCoeff_coe_of_component_zero hx) _ h).symm

/-- The term of degree `0` of `exp x` is `1`. -/
theorem component_zero_exp (x : GradedCompletion 𝒜) : component 𝒜 0 (exp x) = 1 := by
  rw [component_exp]
  simp

/-- The term of degree `1` of `exp x` is the term of degree `1` of `x`. -/
theorem component_one_exp (x : GradedCompletion 𝒜) : component 𝒜 1 (exp x) = component 𝒜 1 x := by
  rw [component_exp]
  simp [Finset.sum_range_succ]

/-- The exponential of `0` is `1`. -/
theorem exp_zero : exp (0 : GradedCompletion 𝒜) = 1 := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_exp, Finset.sum_eq_single 0]
  · simp
  · intro n _ hn
    rw [zero_pow hn, map_zero, smul_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos d)) h

/-- The identity `(1 / n!) * (n choose m) = (1 / m!) * (1 / (n - m)!)` in a `ℚ`-algebra. -/
theorem inv_factorial_mul_choose {n m : ℕ} (h : m ≤ n) :
    algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * (n.choose m : R) =
      algebraMap ℚ R ((m.factorial : ℚ)⁻¹) * algebraMap ℚ R (((n - m).factorial : ℚ)⁻¹) := by
  have h1 : ((n.choose m : ℕ) : R) = algebraMap ℚ R (n.choose m : ℚ) := by simp
  rw [h1, ← map_mul, ← map_mul]
  congr 1
  have h2 : ((n.choose m : ℕ) : ℚ) * m.factorial * (n - m).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
  have hn : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hm : (m.factorial : ℚ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  have hnm : ((n - m).factorial : ℚ) ≠ 0 := by exact_mod_cast (n - m).factorial_ne_zero
  field_simp
  rw [← h2]

/-- The addition formula: `exp (x + y) = exp x * exp y` for commuting elements `x` and `y` of the
graded completion without terms of degree `0`. -/
theorem exp_add {x y : GradedCompletion 𝒜} (hx : component 𝒜 0 x = 0)
    (hy : component 𝒜 0 y = 0) (h : Commute x y) : exp (x + y) = exp x * exp y := by
  refine GradedCompletion.ext fun d => ?_
  have hX := constantCoeff_coe_of_component_zero hx
  have hY := constantCoeff_coe_of_component_zero hy
  have hXY : Commute (x : PowerSeries A) (y : PowerSeries A) := congrArg Subtype.val h.eq
  set X : PowerSeries A := (x : PowerSeries A)
  set Y : PowerSeries A := (y : PowerSeries A)
  let c : ℕ → R := fun n => algebraMap ℚ R ((n.factorial : ℚ)⁻¹)
  let f : ℕ → ℕ → A := fun i j => (c i * c j) • coeff d (X ^ i * Y ^ j)
  have hL : component 𝒜 d (exp (x + y)) =
      ∑ n ∈ Finset.range (d + 1), ∑ m ∈ Finset.range (n + 1), f m (n - m) := by
    rw [component_apply, coeff_exp]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hsum : ((x + y : GradedCompletion 𝒜) : PowerSeries A) = X + Y := rfl
    rw [hsum, hXY.add_pow, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [← nsmul_eq_mul', map_nsmul, ← Nat.cast_smul_eq_nsmul R, smul_smul,
      inv_factorial_mul_choose hmn]
  have hR : component 𝒜 d (exp x * exp y) =
      ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1), f i j := by
    rw [component_apply]
    have hmul : ((exp x * exp y : GradedCompletion 𝒜) : PowerSeries A) =
        (exp x : PowerSeries A) * (exp y : PowerSeries A) := rfl
    rw [hmul, coeff_mul]
    have h1 : ∀ p ∈ Finset.antidiagonal d,
        coeff p.1 (exp x : PowerSeries A) * coeff p.2 (exp y : PowerSeries A) =
          coeff p.1 (∑ n ∈ Finset.range (d + 1), c n • X ^ n) *
            coeff p.2 (∑ n ∈ Finset.range (d + 1), c n • Y ^ n) := by
      intro p hp
      have hp' := Finset.mem_antidiagonal.mp hp
      rw [coeff_exp_of_le hx (show p.1 ≤ d by omega), coeff_exp_of_le hy (show p.2 ≤ d by omega)]
    rw [Finset.sum_congr rfl h1, ← coeff_mul, Finset.sum_mul_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_smul_comm, coeff_smul]
  rw [hL, hR, Finset.sum_range_diag_flip (d + 1) f]
  refine Finset.sum_congr rfl fun i hi => ?_
  refine Finset.sum_subset (Finset.range_mono (Nat.sub_le _ _)) fun j hj hj' => ?_
  have hlt : d < i + j := by
    have := Finset.mem_range.mp hi
    have := Finset.mem_range.not.mp hj'
    omega
  show (c i * c j) • coeff d (X ^ i * Y ^ j) = 0
  rw [coeff_pow_mul_pow_eq_zero_of_lt hX hY hlt, smul_zero]

end Exp

end GradedCompletion

namespace PowerSeries

/-- The formal identity `log (exp X) = X`: substituting `exp - 1` into the series of
`log (1 + X)` gives `X`. -/
theorem log_subst_exp_sub_one : (log ℚ).subst (exp ℚ - 1) = X := by
  have hE : HasSubst (exp ℚ - 1) := HasSubst.exp_sub_one
  refine derivative.ext ?_ ?_
  · rw [derivative_subst hE, deriv_log, map_sub, derivative_exp, derivative_one, sub_zero,
      derivative_X]
    have h := congrArg (subst (exp ℚ - 1)) (mk_neg_one_pow_mul_one_add_X (A := ℚ))
    rw [subst_mul hE, subst_add hE, subst_X hE] at h
    have h1 : (1 : ℚ⟦X⟧).subst (exp ℚ - 1) = 1 := by
      rw [← coe_substAlgHom hE, map_one]
    rw [h1] at h
    rw [add_sub_cancel] at h
    exact h
  · rw [constantCoeff_X]
    have h0 : MvPowerSeries.constantCoeff (exp ℚ - 1 : ℚ⟦X⟧) = 0 := by
      rw [map_sub, map_one, ← constantCoeff_eq, constantCoeff_exp, sub_self]
    exact constantCoeff_subst_eq_zero h0 _ constantCoeff_log

/-- The formal identity `exp (log (1 + X)) = 1 + X`: substituting the series of `log (1 + X)`
into the exponential series gives `1 + X`. -/
theorem exp_subst_log : (exp ℚ).subst (log ℚ) = 1 + X := by
  have hL : HasSubst (log ℚ) := HasSubst.log
  set M : ℚ⟦X⟧ := mk fun n => algebraMap ℚ ℚ ((-1 : ℚ) ^ n) with hM
  have hM1 : M * (1 + X) = 1 := mk_neg_one_pow_mul_one_add_X (A := ℚ)
  set G : ℚ⟦X⟧ := (exp ℚ).subst (log ℚ) with hG
  have hG' : d⁄dX ℚ G = G * M := by
    rw [hG, derivative_subst hL, derivative_exp, deriv_log]
  have hM' : d⁄dX ℚ M = -(M * M) := by
    have h := congrArg (d⁄dX ℚ) hM1
    rw [Derivation.leibniz, map_add, derivative_one, derivative_X, zero_add,
      smul_eq_mul, smul_eq_mul, mul_one] at h
    have h2 : d⁄dX ℚ M = d⁄dX ℚ M * (M * (1 + X)) := by rw [hM1, mul_one]
    rw [h2]
    linear_combination M * h
  have hGM : G * M = 1 := by
    refine derivative.ext ?_ ?_
    · rw [Derivation.leibniz, hG', hM', derivative_one, smul_eq_mul, smul_eq_mul]
      ring
    · rw [map_mul, map_one]
      have h0 : constantCoeff G = 1 := by
        rw [hG, constantCoeff, constantCoeff_subst hL, finsum_eq_single _ 0]
        · simp
        · intro n hn
          rw [map_pow, ← constantCoeff_eq, constantCoeff_log, zero_pow hn, smul_zero]
      rw [h0, hM, ← coeff_zero_eq_constantCoeff_apply, coeff_mk]
      simp
  calc G = G * (M * (1 + X)) := by rw [hM1, mul_one]
    _ = G * M * (1 + X) := by ring
    _ = 1 + X := by rw [hGM, one_mul]

end PowerSeries

open PowerSeries

namespace GradedCompletion

section Semiring

variable (R : Type*) {A : Type*} [CommSemiring R] [Algebra ℚ R] [Semiring A] [Algebra R A]

/-- The value `F(x) = ∑ F_n x ^ n` of a power series `F` with rational coefficients at a power
series `x` over an algebra `A`, coefficient by coefficient: the coefficient of degree `d` is the
sum of `F_n (x ^ n)_d` over `n ≤ d`. This is the sum of the whole series when `x` has no constant
term. -/
noncomputable def evalSeries (x : PowerSeries A) (F : PowerSeries ℚ) : PowerSeries A :=
  PowerSeries.mk fun d =>
    ∑ n ∈ Finset.range (d + 1), algebraMap ℚ R (coeff n F) • coeff d (x ^ n)

variable {R}

/-- The coefficient of degree `d` of the value `F(x)`: the sum of `F_n (x ^ n)_d` over `n ≤ d`. -/
theorem coeff_evalSeries (x : PowerSeries A) (F : PowerSeries ℚ) (d : ℕ) :
    coeff d (evalSeries R x F) =
      ∑ n ∈ Finset.range (d + 1), algebraMap ℚ R (coeff n F) • coeff d (x ^ n) :=
  coeff_mk _ _

/-- For `x` without constant term, the coefficient of degree `d` of `F(x)` is that of any partial
sum of the series with more than `d` terms. -/
theorem coeff_evalSeries_of_le {x : PowerSeries A} (hx : constantCoeff x = 0)
    (F : PowerSeries ℚ) {d N : ℕ} (h : d ≤ N) :
    coeff d (evalSeries R x F) =
      coeff d (∑ n ∈ Finset.range (N + 1), algebraMap ℚ R (coeff n F) • x ^ n) := by
  rw [coeff_evalSeries, map_sum]
  simp only [coeff_smul]
  exact (sum_range_coeff_pow hx _ h).symm

/-- The value of the constant series `1` is `1`. -/
theorem evalSeries_one (x : PowerSeries A) : evalSeries R x 1 = 1 := by
  ext d
  rw [coeff_evalSeries, Finset.sum_eq_single 0]
  · simp
  · intro n _ hn
    rw [coeff_one, if_neg hn, map_zero, zero_smul]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos d)) h

/-- The value of the variable `X` at a series `x` without constant term is `x`. -/
theorem evalSeries_X {x : PowerSeries A} (hx : constantCoeff x = 0) :
    evalSeries R x X = x := by
  ext d
  rw [coeff_evalSeries]
  cases d with
  | zero => simp [hx]
  | succ d =>
    rw [Finset.sum_eq_single 1]
    · simp
    · intro n _ hn
      rw [coeff_X, if_neg hn, map_zero, zero_smul]
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega)) h

/-- Evaluation at `x` is additive. -/
theorem evalSeries_add (x : PowerSeries A) (F G : PowerSeries ℚ) :
    evalSeries R x (F + G) = evalSeries R x F + evalSeries R x G := by
  ext d
  simp only [coeff_evalSeries, map_add, add_smul, Finset.sum_add_distrib]

/-- The value of a series without constant coefficient has no constant coefficient. -/
theorem constantCoeff_evalSeries (x : PowerSeries A) {F : PowerSeries ℚ}
    (hF : constantCoeff F = 0) : constantCoeff (evalSeries R x F) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_evalSeries]
  simp [hF]

/-- Evaluation at a power series without constant term respects products. -/
theorem evalSeries_mul {x : PowerSeries A} (hx : constantCoeff x = 0) (F G : PowerSeries ℚ) :
    evalSeries R x (F * G) = evalSeries R x F * evalSeries R x G := by
  ext d
  let a : ℚ →+* R := algebraMap ℚ R
  let f : ℕ → ℕ → A := fun i j => (a (coeff i F) * a (coeff j G)) • coeff d (x ^ i * x ^ j)
  have hL : coeff d (evalSeries R x (F * G)) =
      ∑ n ∈ Finset.range (d + 1), ∑ m ∈ Finset.range (n + 1), f m (n - m) := by
    rw [coeff_evalSeries]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i F * coeff j G) n, map_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    show a (coeff m F * coeff (n - m) G) • coeff d (x ^ n) =
      (a (coeff m F) * a (coeff (n - m) G)) • coeff d (x ^ m * x ^ (n - m))
    rw [map_mul, ← pow_add, Nat.add_sub_cancel' hmn]
  have hR : coeff d (evalSeries R x F * evalSeries R x G) =
      ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1), f i j := by
    rw [coeff_mul]
    have h1 : ∀ p ∈ Finset.antidiagonal d,
        coeff p.1 (evalSeries R x F) * coeff p.2 (evalSeries R x G) =
          coeff p.1 (∑ n ∈ Finset.range (d + 1), a (coeff n F) • x ^ n) *
            coeff p.2 (∑ n ∈ Finset.range (d + 1), a (coeff n G) • x ^ n) := by
      intro p hp
      have hp' := Finset.mem_antidiagonal.mp hp
      rw [coeff_evalSeries_of_le hx F (show p.1 ≤ d by omega),
        coeff_evalSeries_of_le hx G (show p.2 ≤ d by omega)]
    rw [Finset.sum_congr rfl h1, ← coeff_mul, Finset.sum_mul_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_smul_comm, coeff_smul]
  rw [hL, hR, Finset.sum_range_diag_flip (d + 1) f]
  refine Finset.sum_congr rfl fun i hi => ?_
  refine Finset.sum_subset (Finset.range_mono (Nat.sub_le _ _)) fun j hj hj' => ?_
  have hlt : d < i + j := by
    have := Finset.mem_range.mp hi
    have := Finset.mem_range.not.mp hj'
    omega
  show (a (coeff i F) * a (coeff j G)) • coeff d (x ^ i * x ^ j) = 0
  rw [coeff_pow_mul_pow_eq_zero_of_lt hx hx hlt, smul_zero]

/-- Evaluation at a power series without constant term respects powers. -/
theorem evalSeries_pow {x : PowerSeries A} (hx : constantCoeff x = 0) (F : PowerSeries ℚ)
    (n : ℕ) : evalSeries R x (F ^ n) = evalSeries R x F ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, evalSeries_one]
  | succ n ih => rw [pow_succ, pow_succ, evalSeries_mul hx, ih]

/-- Evaluation at a power series without constant term respects substitution: the value of
`F(G(X))` at `x` is the value of `F` at `G(x)`. -/
theorem evalSeries_subst {x : PowerSeries A} (hx : constantCoeff x = 0) (F : PowerSeries ℚ)
    {G : PowerSeries ℚ} (hG : constantCoeff G = 0) :
    evalSeries R x (F.subst G) = evalSeries R (evalSeries R x G) F := by
  ext d
  have hsub : HasSubst G := HasSubst.of_constantCoeff_zero' hG
  have h1 : ∀ n ∈ Finset.range (d + 1), coeff n (F.subst G) =
      ∑ k ∈ Finset.range (d + 1), coeff k F * coeff n (G ^ k) := by
    intro n hn
    rw [coeff_subst' hsub, finsum_eq_sum_of_support_subset]
    · rfl
    · intro k hk
      rw [Finset.coe_range, Set.mem_Iio]
      by_contra hkd
      refine hk ?_
      have hlt : n < k := by
        have := Finset.mem_range.mp hn
        omega
      show coeff k F • coeff n (G ^ k) = 0
      rw [coeff_pow_eq_zero_of_lt hG hlt, smul_zero]
  rw [coeff_evalSeries, coeff_evalSeries]
  calc ∑ n ∈ Finset.range (d + 1), algebraMap ℚ R (coeff n (F.subst G)) • coeff d (x ^ n)
      = ∑ n ∈ Finset.range (d + 1), ∑ k ∈ Finset.range (d + 1),
          algebraMap ℚ R (coeff k F) • (algebraMap ℚ R (coeff n (G ^ k)) • coeff d (x ^ n)) := by
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [h1 n hn, map_sum, Finset.sum_smul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_mul, mul_smul]
    _ = ∑ k ∈ Finset.range (d + 1), algebraMap ℚ R (coeff k F) •
          ∑ n ∈ Finset.range (d + 1), algebraMap ℚ R (coeff n (G ^ k)) • coeff d (x ^ n) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.smul_sum]
    _ = ∑ k ∈ Finset.range (d + 1),
          algebraMap ℚ R (coeff k F) • coeff d (evalSeries R x G ^ k) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← evalSeries_pow hx, coeff_evalSeries]

/-- The exponential of the graded completion is the value of the formal exponential series. -/
theorem coe_exp {𝒜 : ℕ → Submodule R A} [SetLike.GradedMonoid 𝒜] (x : GradedCompletion 𝒜) :
    ((exp x : GradedCompletion 𝒜) : PowerSeries A) =
      evalSeries R (x : PowerSeries A) (PowerSeries.exp ℚ) := by
  ext d
  rw [coeff_exp, coeff_evalSeries]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [PowerSeries.coeff_exp, one_div]
  rfl

/-- The coefficients of `exp x` are computed with the coefficients of Mathlib's formal
exponential series. -/
theorem coeff_exp_eq_sum_coeff_exp {𝒜 : ℕ → Submodule R A} [SetLike.GradedMonoid 𝒜]
    (x : GradedCompletion 𝒜) (d : ℕ) :
    coeff d ((exp x : GradedCompletion 𝒜) : PowerSeries A) =
      ∑ n ∈ Finset.range (d + 1),
        algebraMap ℚ R (coeff n (PowerSeries.exp ℚ)) • coeff d ((x : PowerSeries A) ^ n) := by
  rw [coe_exp, coeff_evalSeries]

/-- A power series that commutes with `x` commutes with the value at `x` of every power series
with rational coefficients. -/
theorem commute_evalSeries_left {x y : PowerSeries A} (hx : constantCoeff x = 0)
    (h : Commute x y) (F : PowerSeries ℚ) : Commute (evalSeries R x F) y := by
  refine PowerSeries.ext fun d => ?_
  set S : PowerSeries A := ∑ n ∈ Finset.range (d + 1), algebraMap ℚ R (coeff n F) • x ^ n
  have hSy : Commute S y :=
    Commute.sum_left _ _ _ fun n _ => Commute.smul_left (h.pow_left n) _
  have h1 : coeff d (evalSeries R x F * y) = coeff d (S * y) := by
    rw [coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp' := Finset.mem_antidiagonal.mp hp
    rw [coeff_evalSeries_of_le hx F (show p.1 ≤ d by omega)]
  have h2 : coeff d (y * evalSeries R x F) = coeff d (y * S) := by
    rw [coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp' := Finset.mem_antidiagonal.mp hp
    rw [coeff_evalSeries_of_le hx F (show p.2 ≤ d by omega)]
  rw [h1, h2, hSy.eq]

/-- Over the rational numbers, the value at the variable `X` of a power series is the series
itself. -/
theorem evalSeries_X_rat (F : PowerSeries ℚ) : evalSeries ℚ (X : PowerSeries ℚ) F = F := by
  ext d
  rw [coeff_evalSeries, Finset.sum_eq_single d]
  · simp
  · intro n _ hn
    rw [coeff_X_pow, if_neg (Ne.symm hn), smul_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) h

section

variable {B : Type*} [Semiring B] [Algebra R B]
  {𝒜 : ℕ → Submodule R A} [SetLike.GradedMonoid 𝒜]
  {ℬ : ℕ → Submodule R B} [SetLike.GradedMonoid ℬ]

/-- The exponentials of commuting elements without terms of degree `0` commute. -/
theorem commute_exp {x y : GradedCompletion 𝒜} (hx : component 𝒜 0 x = 0)
    (hy : component 𝒜 0 y = 0) (h : Commute x y) : Commute (exp x) (exp y) := by
  have hX := constantCoeff_coe_of_component_zero hx
  have hY := constantCoeff_coe_of_component_zero hy
  have hXY : Commute (x : PowerSeries A) (y : PowerSeries A) := congrArg Subtype.val h.eq
  refine Subtype.ext ?_
  show (exp x : PowerSeries A) * (exp y : PowerSeries A) = (exp y : PowerSeries A) * exp x
  rw [coe_exp, coe_exp]
  exact commute_evalSeries_left hX
    (commute_evalSeries_left hY hXY.symm (PowerSeries.exp ℚ)).symm (PowerSeries.exp ℚ)

/-- The exponential of a multiple `n • x` is the `n`-th power of the exponential of `x`. -/
theorem exp_nsmul {x : GradedCompletion 𝒜} (hx : component 𝒜 0 x = 0) (n : ℕ) :
    exp (n • x) = exp x ^ n := by
  induction n with
  | zero => rw [zero_smul, exp_zero, pow_zero]
  | succ n ih =>
    have hn : component 𝒜 0 (n • x) = 0 := by rw [map_nsmul, hx, smul_zero]
    rw [succ_nsmul, exp_add hn hx ((Commute.refl x).smul_left n), ih, pow_succ]

/-- The exponential commutes with the maps of completions induced by algebra maps. -/
theorem map_exp (φ : A →ₐ[R] B) (hφ : ∀ d, ∀ a ∈ 𝒜 d, φ a ∈ ℬ d) (x : GradedCompletion 𝒜) :
    map φ hφ (exp x) = exp (map φ hφ x) := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_map, component_exp, component_exp, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_smul, ← map_pow, component_map]

omit [Algebra ℚ R] in
/-- The term of degree `2` of the square of an element without a term of degree `0`. -/
theorem component_two_sq {z : GradedCompletion 𝒜} (hz : component 𝒜 0 z = 0) :
    component 𝒜 2 (z ^ 2) = component 𝒜 1 z * component 𝒜 1 z := by
  rw [pow_two, component_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => component 𝒜 i z * component 𝒜 j z) 2, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one, hz, zero_mul, zero_add, mul_zero, add_zero]

/-- The term of degree `2` of `exp x`, for `x` without a term of degree `0`. -/
theorem component_two_exp {x : GradedCompletion 𝒜} (hx : component 𝒜 0 x = 0) :
    component 𝒜 2 (exp x) =
      component 𝒜 2 x + algebraMap ℚ R 2⁻¹ • (component 𝒜 1 x * component 𝒜 1 x) := by
  rw [component_exp, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    component_two_sq hx, pow_zero, pow_one, component_one, if_neg (by norm_num), smul_zero,
    zero_add]
  norm_num

/-- The powers of a homogeneous power series of degree `1`. -/
theorem monomial_one_pow (a : A) (n : ℕ) :
    (monomial 1 a : PowerSeries A) ^ n = monomial n (a ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, monomial_zero_eq_C_apply, map_one]
  | succ n ih => rw [pow_succ, ih, monomial_mul_monomial, pow_succ]

/-- The exponential of a homogeneous element `a` of degree `1` is the series `∑ a ^ d / d!`. -/
theorem component_exp_ofHomogeneous_one (a : 𝒜 1) (d : ℕ) :
    component 𝒜 d (exp (ofHomogeneous 𝒜 1 a)) =
      algebraMap ℚ R ((d.factorial : ℚ)⁻¹) • (a : A) ^ d := by
  rw [component_exp, Finset.sum_eq_single d]
  · rw [component_apply, SubmonoidClass.coe_pow]
    show _ • coeff d ((monomial 1 (a : A) : PowerSeries A) ^ d) = _
    rw [monomial_one_pow, coeff_monomial_same]
  · intro n _ hn
    rw [component_apply, SubmonoidClass.coe_pow]
    show _ • coeff d ((monomial 1 (a : A) : PowerSeries A) ^ n) = _
    rw [monomial_one_pow, coeff_monomial, if_neg (Ne.symm hn), smul_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) h

end

end Semiring

section Ring

variable {R A : Type*} [CommRing R] [Algebra ℚ R] [Ring A] [Algebra R A]
  {𝒜 : ℕ → Submodule R A} [SetLike.GradedMonoid 𝒜]

/-- Evaluation at `x` respects differences. -/
theorem evalSeries_sub (x : PowerSeries A) (F G : PowerSeries ℚ) :
    evalSeries R x (F - G) = evalSeries R x F - evalSeries R x G := by
  ext d
  simp only [coeff_evalSeries, map_sub, sub_smul, Finset.sum_sub_distrib]

/-- The power series of `log g`, coefficient by coefficient. -/
theorem coeff_log (g : GradedCompletion 𝒜) (d : ℕ) :
    coeff d ((log g : GradedCompletion 𝒜) : PowerSeries A) =
      ∑ k ∈ Finset.range d,
        algebraMap ℚ R ((-1) ^ k / (k + 1)) • coeff d (((g : PowerSeries A) - 1) ^ (k + 1)) := by
  simp only [log, coeff_mk]

/-- The term of degree `d` of `log g` is the sum over `k < d` of the terms of degree `d` of
`(-1) ^ k (g - 1) ^ (k + 1) / (k + 1)`. -/
theorem component_log (g : GradedCompletion 𝒜) (d : ℕ) :
    component 𝒜 d (log g) =
      ∑ k ∈ Finset.range d,
        algebraMap ℚ R ((-1) ^ k / (k + 1)) • component 𝒜 d ((g - 1) ^ (k + 1)) :=
  coeff_log g d

/-- The logarithm of the graded completion is the value of the formal series of `log (1 + X)`
at `g - 1`. -/
theorem coe_log (g : GradedCompletion 𝒜) :
    ((log g : GradedCompletion 𝒜) : PowerSeries A) =
      evalSeries R ((g : PowerSeries A) - 1) (PowerSeries.log ℚ) := by
  ext d
  rw [coeff_log, coeff_evalSeries, Finset.sum_range_succ']
  simp only [PowerSeries.coeff_log, if_true, map_zero, zero_smul, add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hc : algebraMap ℚ ℚ ((-1 : ℚ) ^ (k + 1 + 1) / ((k + 1 : ℕ) : ℚ)) = (-1) ^ k / (k + 1) := by
    rw [Algebra.algebraMap_self, RingHom.id_apply, pow_succ, pow_succ]
    push_cast
    ring
  rw [if_neg (Nat.succ_ne_zero k), hc]

/-- The logarithm is a left inverse of the exponential on the elements without a term of degree
`0`. -/
theorem log_exp {x : GradedCompletion 𝒜} (hx : component 𝒜 0 x = 0) : log (exp x) = x := by
  have hX := constantCoeff_coe_of_component_zero hx
  have h0 : constantCoeff (PowerSeries.exp ℚ - 1) = 0 := by
    rw [map_sub, map_one, constantCoeff_exp, sub_self]
  refine Subtype.ext ?_
  rw [coe_log, coe_exp]
  have h1 : evalSeries R (x : PowerSeries A) (PowerSeries.exp ℚ) - 1 =
      evalSeries R (x : PowerSeries A) (PowerSeries.exp ℚ - 1) := by
    rw [evalSeries_sub, evalSeries_one]
  rw [h1, ← evalSeries_subst hX _ h0, log_subst_exp_sub_one, evalSeries_X hX]

/-- The exponential is a left inverse of the logarithm on the elements whose term of degree `0`
is `1`. -/
theorem exp_log {g : GradedCompletion 𝒜} (hg : component 𝒜 0 g = 1) : exp (log g) = g := by
  have hG : constantCoeff ((g : PowerSeries A) - 1) = 0 := by
    rw [map_sub, map_one, ← coeff_zero_eq_constantCoeff_apply]
    exact sub_eq_zero.mpr hg
  refine Subtype.ext ?_
  rw [coe_exp, coe_log, ← evalSeries_subst hG _ constantCoeff_log, exp_subst_log,
    evalSeries_add, evalSeries_one, evalSeries_X hG, add_sub_cancel]

/-- The coefficients of `log g` are computed with the coefficients of Mathlib's formal series of
`log (1 + X)`. -/
theorem coeff_log_eq_sum_coeff_log (g : GradedCompletion 𝒜) (d : ℕ) :
    coeff d ((log g : GradedCompletion 𝒜) : PowerSeries A) =
      ∑ n ∈ Finset.range (d + 1), algebraMap ℚ R (coeff n (PowerSeries.log ℚ)) •
        coeff d (((g : PowerSeries A) - 1) ^ n) := by
  rw [coe_log, coeff_evalSeries]

/-- The logarithm commutes with the maps of completions induced by algebra maps. -/
theorem map_log {B : Type*} [Ring B] [Algebra R B] {ℬ : ℕ → Submodule R B}
    [SetLike.GradedMonoid ℬ] (φ : A →ₐ[R] B) (hφ : ∀ d, ∀ a ∈ 𝒜 d, φ a ∈ ℬ d)
    (g : GradedCompletion 𝒜) :
    map φ hφ (log g) = log (map φ hφ g) := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_map, component_log, component_log, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, ← map_one (map φ hφ), ← map_sub, ← map_pow, component_map]

/-- The logarithm has no term of degree `0`. -/
theorem component_zero_log (g : GradedCompletion 𝒜) : component 𝒜 0 (log g) = 0 := by
  rw [component_log, Finset.range_zero, Finset.sum_empty]

/-- The term of degree `1` of `log g` is the term of degree `1` of `g`. -/
theorem component_one_log (g : GradedCompletion 𝒜) : component 𝒜 1 (log g) = component 𝒜 1 g := by
  rw [component_log]
  simp

/-- The term of degree `2` of `log g`, for `g` with term of degree `0` equal to `1`. -/
theorem component_two_log {g : GradedCompletion 𝒜} (hg : component 𝒜 0 g = 1) :
    component 𝒜 2 (log g) =
      component 𝒜 2 g - algebraMap ℚ R 2⁻¹ • (component 𝒜 1 g * component 𝒜 1 g) := by
  have h0 : component 𝒜 0 (g - 1) = 0 := by
    rw [map_sub, hg, component_zero_one, sub_self]
  have h1 : component 𝒜 1 (g - 1) = component 𝒜 1 g := by
    rw [map_sub, component_one, if_neg one_ne_zero, sub_zero]
  have h2 : component 𝒜 2 (g - 1) = component 𝒜 2 g := by
    rw [map_sub, component_one, if_neg (by norm_num), sub_zero]
  rw [component_log, Finset.sum_range_succ, Finset.sum_range_one, component_two_sq h0, h1,
    pow_one, h2]
  have e0 : (-1 : ℚ) ^ 0 / ((0 : ℕ) + 1) = 1 := by norm_num
  have e1 : (-1 : ℚ) ^ 1 / ((1 : ℕ) + 1) = -2⁻¹ := by norm_num
  rw [e0, e1, map_one, one_smul, map_neg, neg_smul, sub_eq_add_neg]

/-- The logarithm of `1` is `0`. -/
theorem log_one : log (1 : GradedCompletion 𝒜) = 0 := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_log, map_zero]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [sub_self, zero_pow (Nat.succ_ne_zero k), map_zero, smul_zero]

/-- The exponentials of `x` and of `-x` are inverse to each other. -/
theorem exp_mul_exp_neg {x : GradedCompletion 𝒜} (hx : component 𝒜 0 x = 0) :
    exp x * exp (-x) = 1 := by
  rw [← exp_add hx (by rw [map_neg, hx, neg_zero]) (Commute.neg_right (Commute.refl x)),
    add_neg_cancel, exp_zero]

/-- The logarithms of commuting elements with term of degree `0` equal to `1` commute. -/
theorem commute_log {g h : GradedCompletion 𝒜} (hg : component 𝒜 0 g = 1)
    (hh : component 𝒜 0 h = 1) (hc : Commute g h) : Commute (log g) (log h) := by
  have hG : constantCoeff ((g : PowerSeries A) - 1) = 0 := by
    rw [map_sub, map_one, ← coeff_zero_eq_constantCoeff_apply]
    exact sub_eq_zero.mpr hg
  have hH : constantCoeff ((h : PowerSeries A) - 1) = 0 := by
    rw [map_sub, map_one, ← coeff_zero_eq_constantCoeff_apply]
    exact sub_eq_zero.mpr hh
  have hGH : Commute ((g : PowerSeries A) - 1) ((h : PowerSeries A) - 1) :=
    ((Commute.sub_left (congrArg Subtype.val hc.eq) (Commute.one_left _)).sub_right
      (Commute.one_right _))
  refine Subtype.ext ?_
  show (log g : PowerSeries A) * (log h : PowerSeries A) = (log h : PowerSeries A) * log g
  rw [coe_log, coe_log]
  exact commute_evalSeries_left hG
    (commute_evalSeries_left hH hGH.symm (PowerSeries.log ℚ)).symm (PowerSeries.log ℚ)

/-- The logarithm of a product of commuting elements with term of degree `0` equal to `1` is the
sum of their logarithms. -/
theorem log_mul {g h : GradedCompletion 𝒜} (hg : component 𝒜 0 g = 1)
    (hh : component 𝒜 0 h = 1) (hc : Commute g h) : log (g * h) = log g + log h := by
  have h1 : g * h = exp (log g + log h) := by
    rw [exp_add (component_zero_log g) (component_zero_log h) (commute_log hg hh hc), exp_log hg,
      exp_log hh]
  rw [h1, log_exp]
  rw [map_add, component_zero_log, component_zero_log, add_zero]

/-- The first terms of the Baker–Campbell–Hausdorff series: the term of degree `2` of
`log (exp x * exp y)` is that of `x + y + (x * y - y * x) / 2`. -/
theorem component_two_log_exp_mul_exp {x y : GradedCompletion 𝒜} (hx : component 𝒜 0 x = 0)
    (hy : component 𝒜 0 y = 0) :
    component 𝒜 2 (log (exp x * exp y)) =
      component 𝒜 2 x + component 𝒜 2 y +
        algebraMap ℚ R 2⁻¹ • (component 𝒜 1 x * component 𝒜 1 y -
          component 𝒜 1 y * component 𝒜 1 x) := by
  have h0 : component 𝒜 0 (exp x * exp y) = 1 := by
    rw [component_zero_mul, component_zero_exp, component_zero_exp, one_mul]
  have h1 : component 𝒜 1 (exp x * exp y) = component 𝒜 1 x + component 𝒜 1 y := by
    rw [component_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => component 𝒜 i (exp x) * component 𝒜 j (exp y)) 1, Finset.sum_range_succ,
      Finset.sum_range_one, component_zero_exp, component_zero_exp, component_one_exp,
      component_one_exp, one_mul, mul_one, add_comm]
  have h2 : component 𝒜 2 (exp x * exp y) =
      component 𝒜 2 (exp y) + component 𝒜 1 x * component 𝒜 1 y + component 𝒜 2 (exp x) := by
    rw [component_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => component 𝒜 i (exp x) * component 𝒜 j (exp y)) 2, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one, component_zero_exp, component_zero_exp,
      component_one_exp, one_mul, mul_one]
    show _ + component 𝒜 1 x * component 𝒜 1 (exp y) + _ = _
    rw [component_one_exp]
  have hh : algebraMap ℚ R 2⁻¹ + algebraMap ℚ R 2⁻¹ = 1 := by
    rw [← map_add, ← map_one (algebraMap ℚ R)]
    congr 1
    norm_num
  rw [component_two_log h0, h1, h2, component_two_exp hx, component_two_exp hy]
  have key : component 𝒜 1 x * component 𝒜 1 y =
      (algebraMap ℚ R 2⁻¹ + algebraMap ℚ R 2⁻¹) • (component 𝒜 1 x * component 𝒜 1 y) := by
    rw [hh, one_smul]
  generalize algebraMap ℚ R 2⁻¹ = c at key ⊢
  rw [add_mul, mul_add, mul_add]
  generalize component 𝒜 1 x * component 𝒜 1 y = p at key ⊢
  generalize component 𝒜 1 y * component 𝒜 1 x = q
  generalize component 𝒜 1 x * component 𝒜 1 x = r
  generalize component 𝒜 1 y * component 𝒜 1 y = s
  generalize component 𝒜 2 x = u
  generalize component 𝒜 2 y = v
  linear_combination (norm := module) key

/-- If the addition formula `exp x * exp y = exp (x + y)` holds for two elements without terms of
degree `0`, then their terms of degree `1` commute. -/
theorem commute_component_one_of_exp_mul_exp {x y : GradedCompletion 𝒜}
    (hx : component 𝒜 0 x = 0) (hy : component 𝒜 0 y = 0) (h : exp x * exp y = exp (x + y)) :
    component 𝒜 1 x * component 𝒜 1 y = component 𝒜 1 y * component 𝒜 1 x := by
  have h1 := component_two_log_exp_mul_exp hx hy
  rw [h, log_exp (by rw [map_add, hx, hy, add_zero]), map_add, left_eq_add] at h1
  have hh : algebraMap ℚ R 2⁻¹ + algebraMap ℚ R 2⁻¹ = 1 := by
    rw [← map_add, ← map_one (algebraMap ℚ R)]
    congr 1
    norm_num
  have h2 : (algebraMap ℚ R 2⁻¹ + algebraMap ℚ R 2⁻¹) •
      (component 𝒜 1 x * component 𝒜 1 y - component 𝒜 1 y * component 𝒜 1 x) = 0 := by
    rw [add_smul, h1, add_zero]
  rw [hh, one_smul] at h2
  exact sub_eq_zero.mp h2

end Ring

end GradedCompletion

namespace FreeAlgebra

/-- In the algebra of noncommutative polynomials two different variables do not commute. -/
theorem ι_mul_ι_ne {X : Type*} {a b : X} (hab : a ≠ b) :
    ι ℚ a * ι ℚ b ≠ ι ℚ b * ι ℚ a := by
  classical
  intro h
  let f : X → Matrix (Fin 2) (Fin 2) ℚ := fun c => if c = a then !![0, 1; 0, 0] else !![0, 0; 1, 0]
  have h' := congrArg (lift ℚ f) h
  rw [map_mul, map_mul, lift_ι_apply, lift_ι_apply] at h'
  simp only [f, if_true, if_neg (Ne.symm hab)] at h'
  have h00 := congrFun (congrFun h' 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00

end FreeAlgebra
