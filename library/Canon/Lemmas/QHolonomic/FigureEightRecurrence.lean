/-
The inhomogeneous recurrence of order two of the coloured Jones function of the figure-eight knot.
-/
import Canon.Lemmas.QHolonomic.FigureEightSeq
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The recurrence of the figure-eight sequence

The coloured Jones function `J = QHolonomic.figureEightSeq t` of the figure-eight knot is, by
Habiro's formula, `J(n) = [n] ∑_k F(q ^ n, k)` with `q = t ^ 4` and
`F(X, k) = ∏_{i = 1}^{k} (X + X⁻¹ - q ^ i - q ^ (-i))`. This file proves the inhomogeneous
recurrence of order two of `J` in the variable `M = t ^ (2 n)`
(`QHolonomic.figureEightSeq_recurrence`), in every commutative ring with a unit `t`.

The proof is a creative telescoping. With `X = q ^ n`, `v = (q X² - 1) (q² X² - 1) (q³ X² - 1)`
and the coefficients `S₀ = q² X² (X - 1) (q³ X² - 1)`, `S₁ = (1 - q X) (v - q X (q⁴ X⁴ - 1))`,
`S₂ = q² X² (q² X - 1) (q X² - 1)`, there is an explicit `G(X, k)` with
`S₀ F(X, k) + S₁ F(q X, k) + S₂ F(q² X, k) = G(X, k + 1) - G(X, k)` and
`(q X - 1) G(X, 0) = -q X v`. No division takes place: for `k = j + 2` the three summands and
`G(X, k)` are multiples of a common factor `QHolonomic.habiroCore`
(`QHolonomic.habiroTerm_add_two`, `QHolonomic.habiroTerm_mul_add_two`,
`QHolonomic.habiroTerm_sq_mul_add_two`, `QHolonomic.habiro_step`), and the sum over `k < j + 2`
is `QHolonomic.habiro_telescope`. The boundary term vanishes at `X = q ^ n` for
`-(j + 2) ≤ n ≤ j`, and the three sums are then the sums of Habiro's formula at `n`, `n + 1`,
`n + 2` (`QHolonomic.figureEightSeq_mul`).
-/

namespace QHolonomic

variable {R : Type*} [CommRing R]

/-! ### Habiro's summand and the certificate -/

/-- The summand of Habiro's formula, `F(X, k) = ∏_{i = 1}^{k} (X + X⁻¹ - q ^ i - q ^ (-i))`, for
elements `X`, `q` of a commutative ring with given inverses `Xi`, `qi`. -/
def habiroTerm (X Xi q qi : R) (k : ℕ) : R :=
  ∏ i ∈ Finset.range k, (X + Xi - q ^ (i + 1) - qi ^ (i + 1))

/-- The common factor of `F(X, j + 2)`, `F(q X, j + 2)` and `F(q² X, j + 2)`:
`X⁻² q⁻³ ∏_{i = 1}^{j} (X - q ^ i) (q ^ (i + 2) X - 1) q ^ (-i - 2) X⁻¹`. -/
def habiroCore (X Xi q qi : R) (j : ℕ) : R :=
  Xi ^ 2 * qi ^ 3 *
    ∏ i ∈ Finset.range j, ((X - q ^ (i + 1)) * (q ^ (i + 3) * X - 1) * (qi ^ (i + 3) * Xi))

/-- The empty product. -/
theorem habiroTerm_zero (X Xi q qi : R) : habiroTerm X Xi q qi 0 = 1 := by
  simp [habiroTerm]

/-- The summand with one more factor. -/
theorem habiroTerm_succ (X Xi q qi : R) (k : ℕ) :
    habiroTerm X Xi q qi (k + 1) =
      habiroTerm X Xi q qi k * (X + Xi - q ^ (k + 1) - qi ^ (k + 1)) := by
  rw [habiroTerm, Finset.prod_range_succ, habiroTerm]

/-- The summand is the same at `X` and at `X⁻¹`. -/
theorem habiroTerm_comm (X Xi q qi : R) (k : ℕ) :
    habiroTerm X Xi q qi k = habiroTerm Xi X q qi k := by
  simp only [habiroTerm, add_comm X Xi]

/-- The common factor without factors of the product. -/
theorem habiroCore_zero (X Xi q qi : R) : habiroCore X Xi q qi 0 = Xi ^ 2 * qi ^ 3 := by
  simp [habiroCore]

/-- The common factor with one more factor. -/
theorem habiroCore_succ (X Xi q qi : R) (j : ℕ) :
    habiroCore X Xi q qi (j + 1) = habiroCore X Xi q qi j *
      ((X - q ^ (j + 1)) * (q ^ (j + 3) * X - 1) * (qi ^ (j + 3) * Xi)) := by
  rw [habiroCore, Finset.prod_range_succ, habiroCore]
  ring

variable {X Xi q qi : R}

/-- A factor of the summand as a product. -/
theorem habiro_factor {a b : R} (hX : X * Xi = 1) (hab : a * b = 1) :
    X + Xi - a - b = Xi * b * (X - a) * (a * X - 1) := by
  linear_combination (b + a ^ 2 * b - a * b * X) * hX + (a - X - Xi) * hab

/-- The summand `F(X, j + 2)` as a multiple of the common factor. -/
theorem habiroTerm_add_two (hX : X * Xi = 1) (hq : q * qi = 1) (j : ℕ) :
    habiroTerm X Xi q qi (j + 2) = habiroCore X Xi q qi j *
      ((X - q ^ (j + 1)) * (X - q ^ (j + 2)) * (q * X - 1) * (q ^ 2 * X - 1)) := by
  have hpow : ∀ m : ℕ, q ^ m * qi ^ m = 1 := fun m => by rw [← mul_pow, hq, one_pow]
  induction j with
  | zero =>
    rw [habiroTerm_succ, habiroTerm_succ, habiroTerm_zero, habiroCore_zero,
      habiro_factor hX (hpow (0 + 1)), habiro_factor hX (hpow (1 + 1))]
    ring
  | succ j ih =>
    rw [habiroTerm_succ, ih, habiroCore_succ, habiro_factor hX (hpow (j + 2 + 1))]
    ring

/-- The summand `F(q X, j + 2)` as a multiple of the common factor. -/
theorem habiroTerm_mul_add_two (hX : X * Xi = 1) (hq : q * qi = 1) (j : ℕ) :
    habiroTerm (q * X) (qi * Xi) q qi (j + 2) = habiroCore X Xi q qi j *
      ((X - 1) * (X - q ^ (j + 1)) * (q ^ 2 * X - 1) * (q ^ (j + 3) * X - 1)) := by
  have hpow : ∀ m : ℕ, q ^ m * qi ^ m = 1 := fun m => by rw [← mul_pow, hq, one_pow]
  have hX' : q * X * (qi * Xi) = 1 := by linear_combination (q * qi) * hX + hq
  induction j with
  | zero =>
    rw [habiroTerm_succ, habiroTerm_succ, habiroTerm_zero, habiroCore_zero,
      habiro_factor hX' (hpow (0 + 1)), habiro_factor hX' (hpow (1 + 1))]
    linear_combination (Xi ^ 2 * qi ^ 3 * (X - 1) * (X - q) * (q ^ 2 * X - 1) * (q ^ 3 * X - 1)) *
      hpow 2
  | succ j ih =>
    rw [habiroTerm_succ, ih, habiroCore_succ, habiro_factor hX' (hpow (j + 2 + 1))]
    linear_combination (habiroCore X Xi q qi j * (X - 1) * (X - q ^ (j + 1)) * (q ^ 2 * X - 1) *
      (q ^ (j + 3) * X - 1) * Xi * qi ^ (j + 3) * (X - q ^ (j + 2)) * (q ^ (j + 4) * X - 1)) * hq

/-- The summand `F(q² X, j + 2)` as a multiple of the common factor. -/
theorem habiroTerm_sq_mul_add_two (hX : X * Xi = 1) (hq : q * qi = 1) (j : ℕ) :
    habiroTerm (q ^ 2 * X) (qi ^ 2 * Xi) q qi (j + 2) = habiroCore X Xi q qi j *
      (qi * (q * X - 1) * (X - 1) * (q ^ (j + 3) * X - 1) * (q ^ (j + 4) * X - 1)) := by
  have hpow : ∀ m : ℕ, q ^ m * qi ^ m = 1 := fun m => by rw [← mul_pow, hq, one_pow]
  have hX' : q ^ 2 * X * (qi ^ 2 * Xi) = 1 := by linear_combination (q ^ 2 * qi ^ 2) * hX + hpow 2
  induction j with
  | zero =>
    rw [habiroTerm_succ, habiroTerm_succ, habiroTerm_zero, habiroCore_zero,
      habiro_factor hX' (hpow (0 + 1)), habiro_factor hX' (hpow (1 + 1))]
    linear_combination (Xi ^ 2 * qi ^ 4 * (q * X - 1) * (X - 1) * (q ^ 3 * X - 1) *
      (q ^ 4 * X - 1)) * hpow 3
  | succ j ih =>
    rw [habiroTerm_succ, ih, habiroCore_succ, habiro_factor hX' (hpow (j + 2 + 1))]
    linear_combination (habiroCore X Xi q qi j * qi * (q * X - 1) * (X - 1) *
      (q ^ (j + 3) * X - 1) * (q ^ (j + 4) * X - 1) * Xi * qi ^ (j + 3) * (X - q ^ (j + 1)) *
      (q ^ (j + 5) * X - 1)) * hpow 2

/-- The telescoping identity of the certificate for `k ≥ 2`. -/
theorem habiro_step (hX : X * Xi = 1) (hq : q * qi = 1) (j : ℕ) :
    q ^ 2 * X ^ 2 * (X - 1) * (q ^ 3 * X ^ 2 - 1) * habiroTerm X Xi q qi (j + 2) +
        (1 - q * X) * ((q * X ^ 2 - 1) * (q ^ 2 * X ^ 2 - 1) * (q ^ 3 * X ^ 2 - 1) -
          q * X * (q ^ 4 * X ^ 4 - 1)) * habiroTerm (q * X) (qi * Xi) q qi (j + 2) +
        q ^ 2 * X ^ 2 * (q ^ 2 * X - 1) * (q * X ^ 2 - 1) *
          habiroTerm (q ^ 2 * X) (qi ^ 2 * Xi) q qi (j + 2) =
      (X - 1) * (q * X - 1) * (q ^ 2 * X - 1) *
        ((q * X ^ 2 - 1) * (q ^ 2 * X ^ 2 - 1) * (q ^ 3 * X ^ 2 - 1)) *
        (q ^ (j + 2) * X * habiroCore X Xi q qi j -
          q ^ (j + 3) * X * habiroCore X Xi q qi (j + 1)) := by
  have hpow : q ^ (j + 3) * qi ^ (j + 3) = 1 := by rw [← mul_pow, hq, one_pow]
  rw [habiroTerm_add_two hX hq, habiroTerm_mul_add_two hX hq, habiroTerm_sq_mul_add_two hX hq,
    habiroCore_succ]
  linear_combination (q * X ^ 2 * (q ^ 2 * X - 1) * (q * X ^ 2 - 1) * habiroCore X Xi q qi j *
      ((q * X - 1) * (X - 1) * (q ^ (j + 3) * X - 1) * (q ^ (j + 4) * X - 1))) * hq +
    ((X - 1) * (q * X - 1) * (q ^ 2 * X - 1) *
      ((q * X ^ 2 - 1) * (q ^ 2 * X ^ 2 - 1) * (q ^ 3 * X ^ 2 - 1)) * habiroCore X Xi q qi j *
      (X - q ^ (j + 1)) * (q ^ (j + 3) * X - 1) * q ^ (j + 3) * qi ^ (j + 3)) * hX +
    ((X - 1) * (q * X - 1) * (q ^ 2 * X - 1) *
      ((q * X ^ 2 - 1) * (q ^ 2 * X ^ 2 - 1) * (q ^ 3 * X ^ 2 - 1)) * habiroCore X Xi q qi j *
      (X - q ^ (j + 1)) * (q ^ (j + 3) * X - 1)) * hpow

/-- The sum of the certificate: the three sums of Habiro's summands at `X`, `q X`, `q² X`,
with the coefficients of the recurrence, up to a boundary term. -/
theorem habiro_telescope (hX : X * Xi = 1) (hq : q * qi = 1) (j : ℕ) :
    (q * X - 1) * ∑ k ∈ Finset.range (j + 2),
        (q ^ 2 * X ^ 2 * (X - 1) * (q ^ 3 * X ^ 2 - 1) * habiroTerm X Xi q qi k +
          (1 - q * X) * ((q * X ^ 2 - 1) * (q ^ 2 * X ^ 2 - 1) * (q ^ 3 * X ^ 2 - 1) -
            q * X * (q ^ 4 * X ^ 4 - 1)) * habiroTerm (q * X) (qi * Xi) q qi k +
          q ^ 2 * X ^ 2 * (q ^ 2 * X - 1) * (q * X ^ 2 - 1) *
            habiroTerm (q ^ 2 * X) (qi ^ 2 * Xi) q qi k) =
      q * X * ((q * X ^ 2 - 1) * (q ^ 2 * X ^ 2 - 1) * (q ^ 3 * X ^ 2 - 1)) -
        (q * X - 1) * ((X - 1) * (q * X - 1) * (q ^ 2 * X - 1) *
          ((q * X ^ 2 - 1) * (q ^ 2 * X ^ 2 - 1) * (q ^ 3 * X ^ 2 - 1)) *
          (q ^ (j + 2) * X * habiroCore X Xi q qi j)) := by
  have hpow : ∀ m : ℕ, q ^ m * qi ^ m = 1 := fun m => by rw [← mul_pow, hq, one_pow]
  have hX1 : q * X * (qi * Xi) = 1 := by linear_combination (q * qi) * hX + hq
  have hX2 : q ^ 2 * X * (qi ^ 2 * Xi) = 1 := by
    linear_combination (q ^ 2 * qi ^ 2) * hX + hpow 2
  induction j with
  | zero =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, habiroTerm_succ,
      habiroTerm_succ, habiroTerm_succ, habiroTerm_zero, habiroTerm_zero, habiroTerm_zero,
      habiroCore_zero, habiro_factor hX (hpow (0 + 1)), habiro_factor hX1 (hpow (0 + 1)),
      habiro_factor hX2 (hpow (0 + 1))]
    linear_combination (q * X - 1) *
      ((q * X * ((X - 1) * (q ^ 3 * X ^ 2 - 1) * (X - q) * (q * X - 1)) * (q * qi) +
        X * (q ^ 2 * X - 1) * (q * X ^ 2 - 1) * (q * X - 1) * (q ^ 3 * X - 1) * (q ^ 3 * qi ^ 3) +
        (X - 1) * (q * X - 1) * (q ^ 2 * X - 1) *
          ((q * X ^ 2 - 1) * (q ^ 2 * X ^ 2 - 1) * (q ^ 3 * X ^ 2 - 1)) * qi * Xi *
          (q ^ 2 * qi ^ 2) -
        (q * X * ((X - 1) * (q ^ 3 * X ^ 2 - 1) * (X - q) * (q * X - 1)) +
          X * (q ^ 2 * X - 1) * (q * X ^ 2 - 1) * (q * X - 1) * (q ^ 3 * X - 1) -
          (q * X - 1) * ((q * X ^ 2 - 1) * (q ^ 2 * X ^ 2 - 1) * (q ^ 3 * X ^ 2 - 1))) *
          (q * qi)) * hX +
      (q * X * ((X - 1) * (q ^ 3 * X ^ 2 - 1) * (X - q) * (q * X - 1)) +
        (1 - q * X) * ((q * X ^ 2 - 1) * (q ^ 2 * X ^ 2 - 1) * (q ^ 3 * X ^ 2 - 1) -
          q * X * (q ^ 4 * X ^ 4 - 1)) * (X - 1) * (q ^ 2 * X - 1) * qi * Xi -
        (q * X * ((X - 1) * (q ^ 3 * X ^ 2 - 1) * (X - q) * (q * X - 1)) +
          X * (q ^ 2 * X - 1) * (q * X ^ 2 - 1) * (q * X - 1) * (q ^ 3 * X - 1) -
          (q * X - 1) * ((q * X ^ 2 - 1) * (q ^ 2 * X ^ 2 - 1) * (q ^ 3 * X ^ 2 - 1)))) * hq +
      (X * (q ^ 2 * X - 1) * (q * X ^ 2 - 1) * (q * X - 1) * (q ^ 3 * X - 1)) * hpow 3 +
      ((X - 1) * (q * X - 1) * (q ^ 2 * X - 1) *
          ((q * X ^ 2 - 1) * (q ^ 2 * X ^ 2 - 1) * (q ^ 3 * X ^ 2 - 1)) * qi * Xi) * hpow 2)
  | succ j ih =>
    rw [Finset.sum_range_succ, mul_add, ih, habiro_step hX hq j]
    ring

/-- The summand `F(q ^ a, k)` vanishes for `1 ≤ a ≤ k`. -/
theorem habiroTerm_pow_eq_zero (q qi : R) {a k : ℕ} (h1 : 1 ≤ a) (h2 : a ≤ k) :
    habiroTerm (q ^ a) (qi ^ a) q qi k = 0 := by
  rw [habiroTerm]
  refine Finset.prod_eq_zero (i := a - 1) (Finset.mem_range.2 (by omega)) ?_
  rw [Nat.sub_add_cancel h1]
  ring

/-- The common factor vanishes at `X = q ^ a` with `1 ≤ a ≤ j`. -/
theorem habiroCore_pow_eq_zero (Xi q qi : R) {a j : ℕ} (h1 : 1 ≤ a) (h2 : a ≤ j) :
    habiroCore (q ^ a) Xi q qi j = 0 := by
  rw [habiroCore, Finset.prod_eq_zero (i := a - 1) (Finset.mem_range.2 (by omega)), mul_zero]
  rw [Nat.sub_add_cancel h1, sub_self, zero_mul, zero_mul]

/-- The boundary term vanishes at `X = q ^ (-m)` with `0 ≤ m ≤ j + 2`. -/
theorem habiroCore_inv_pow_eq_zero (hq : q * qi = 1) (Xi : R) {m j : ℕ} (hm : m ≤ j + 2) :
    (qi ^ m - 1) * (q * qi ^ m - 1) * (q ^ 2 * qi ^ m - 1) * habiroCore (qi ^ m) Xi q qi j = 0 := by
  have hpow : ∀ m : ℕ, q ^ m * qi ^ m = 1 := fun m => by rw [← mul_pow, hq, one_pow]
  rcases Nat.lt_or_ge m 3 with h3 | h3
  · interval_cases m
    · rw [pow_zero, sub_self, zero_mul, zero_mul, zero_mul]
    · rw [pow_one, hq, sub_self, mul_zero, zero_mul, zero_mul]
    · rw [hpow 2, sub_self, mul_zero, zero_mul]
  · obtain ⟨m, rfl⟩ : ∃ m' : ℕ, m = m' + 3 := ⟨m - 3, by omega⟩
    rw [habiroCore, Finset.prod_eq_zero (i := m) (Finset.mem_range.2 (by omega)), mul_zero,
      mul_zero]
    rw [hpow (m + 3), sub_self, mul_zero, zero_mul]

/-! ### The figure-eight sequence -/

/-- An even integer power of a unit. -/
theorem val_zpow_two_mul_natCast (t : Rˣ) (a : ℕ) :
    ((t ^ (2 * (a : ℤ)) : Rˣ) : R) = ((t : R) ^ 2) ^ a := by
  rw [zpow_mul, zpow_natCast, zpow_ofNat, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]

/-- A negative even integer power of a unit. -/
theorem val_zpow_two_mul_neg_natCast (t : Rˣ) (a : ℕ) :
    ((t ^ (2 * -(a : ℤ)) : Rˣ) : R) = (((t⁻¹ : Rˣ) : R) ^ 2) ^ a := by
  rw [mul_neg, zpow_neg, zpow_mul, zpow_natCast, zpow_ofNat, ← inv_pow, ← inv_pow,
    Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]

/-- The quantum integer `[a]` of the definition of `figureEightSeq`, as a quotient. -/
theorem figureEight_qInt (t : Rˣ) (a : ℕ) :
    ((t : R) ^ 4 - 1) * ∑ j ∈ Finset.range a,
        ((t ^ (2 * ((a : ℤ) - 1 - 2 * (j : ℤ))) : Rˣ) : R) =
      (t : R) ^ 2 * (((t : R) ^ 2) ^ a - (((t⁻¹ : Rˣ) : R) ^ 2) ^ a) := by
  have hT : (t : R) * ((t⁻¹ : Rˣ) : R) = 1 := Units.mul_inv t
  have key : ∀ e : ℤ, ((t : R) ^ 4 - 1) * ((t ^ e : Rˣ) : R) =
      (t : R) ^ 2 * ((t ^ (e + 2) : Rˣ) : R) - (t : R) ^ 2 * ((t ^ (e - 2) : Rˣ) : R) := by
    intro e
    rw [zpow_add, zpow_sub, zpow_ofNat, Units.val_mul, Units.val_mul, ← inv_pow,
      Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
    linear_combination (((t ^ e : Rˣ) : R) * ((t : R) * ((t⁻¹ : Rˣ) : R) + 1)) * hT
  have hterm : ∀ j ∈ Finset.range a,
      ((t : R) ^ 4 - 1) * ((t ^ (2 * ((a : ℤ) - 1 - 2 * (j : ℤ))) : Rˣ) : R) =
        (t : R) ^ 2 * ((t ^ (2 * (a : ℤ) - 4 * (j : ℤ)) : Rˣ) : R) -
          (t : R) ^ 2 * ((t ^ (2 * (a : ℤ) - 4 * ((j + 1 : ℕ) : ℤ)) : Rˣ) : R) := by
    intro j _
    rw [key]
    congr 4 <;> (push_cast; ring)
  rw [Finset.mul_sum, Finset.sum_congr rfl hterm,
    Finset.sum_range_sub' (fun j : ℕ => (t : R) ^ 2 * ((t ^ (2 * (a : ℤ) - 4 * (j : ℤ)) : Rˣ) : R))]
  rw [Nat.cast_zero, mul_zero, sub_zero, val_zpow_two_mul_natCast,
    show 2 * (a : ℤ) - 4 * (a : ℤ) = 2 * -(a : ℤ) by ring, val_zpow_two_mul_neg_natCast]
  ring

/-- The inner products of `figureEightSeq` are the summands of Habiro's formula. -/
theorem figureEight_prod (t : Rˣ) (a k : ℕ) :
    ∏ i ∈ Finset.range k,
        (((t ^ (4 * (a : ℤ)) : Rˣ) : R) + ((t ^ (-(4 * (a : ℤ))) : Rˣ) : R) -
          ((t ^ (4 * ((i : ℤ) + 1)) : Rˣ) : R) - ((t ^ (-(4 * ((i : ℤ) + 1))) : Rˣ) : R)) =
      habiroTerm (((t : R) ^ 4) ^ a) ((((t⁻¹ : Rˣ) : R) ^ 4) ^ a) ((t : R) ^ 4)
        (((t⁻¹ : Rˣ) : R) ^ 4) k := by
  have e1 : ∀ m : ℕ, ((t ^ (4 * (m : ℤ)) : Rˣ) : R) = ((t : R) ^ 4) ^ m := fun m => by
    rw [zpow_mul, zpow_natCast, zpow_ofNat, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
  have e2 : ∀ m : ℕ, ((t ^ (-(4 * (m : ℤ))) : Rˣ) : R) = (((t⁻¹ : Rˣ) : R) ^ 4) ^ m := fun m => by
    rw [zpow_neg, zpow_mul, zpow_natCast, zpow_ofNat, ← inv_pow, ← inv_pow,
      Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
  rw [habiroTerm]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [e1, e2, ← Nat.cast_succ, e1, e2]

/-- The value of `figureEightSeq` at a natural number, cleared of the denominator of `[a]`, as a
sum of Habiro's summands with any number `K ≥ a` of terms. -/
theorem figureEightSeq_natCast_mul (t : Rˣ) {a K : ℕ} (hK : a ≤ K) :
    ((t : R) ^ 4 - 1) * ((t : R) ^ 2) ^ a * figureEightSeq t a =
      (t : R) ^ 2 * (((t : R) ^ 4) ^ a - 1) * ∑ k ∈ Finset.range K,
        habiroTerm (((t : R) ^ 4) ^ a) ((((t⁻¹ : Rˣ) : R) ^ 4) ^ a) ((t : R) ^ 4)
          (((t⁻¹ : Rˣ) : R) ^ 4) k := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp [figureEightSeq_zero]
  · have hT : ((t : R) ^ 2) ^ a * (((t⁻¹ : Rˣ) : R) ^ 2) ^ a = 1 := by
      rw [← mul_pow, ← mul_pow, Units.mul_inv, one_pow, one_pow]
    rw [figureEightSeq, Int.sign_natCast_of_ne_zero (by omega), Int.cast_one, one_mul,
      Int.natAbs_natCast, Finset.sum_congr rfl fun k _ => figureEight_prod t a k,
      Finset.sum_subset (Finset.range_mono hK) fun k _ hk =>
        habiroTerm_pow_eq_zero _ _ ha (by simpa using hk)]
    linear_combination (((t : R) ^ 2) ^ a * ∑ k ∈ Finset.range K,
        habiroTerm (((t : R) ^ 4) ^ a) ((((t⁻¹ : Rˣ) : R) ^ 4) ^ a) ((t : R) ^ 4)
          (((t⁻¹ : Rˣ) : R) ^ 4) k) * figureEight_qInt t a -
      ((t : R) ^ 2 * ∑ k ∈ Finset.range K,
        habiroTerm (((t : R) ^ 4) ^ a) ((((t⁻¹ : Rˣ) : R) ^ 4) ^ a) ((t : R) ^ 4)
          (((t⁻¹ : Rˣ) : R) ^ 4) k) * hT

/-- The value of `figureEightSeq` at an integer `m`, cleared of the denominator of `[m]`, as a
sum of Habiro's summands at `X = t ^ (4 m)` with any number `K ≥ |m|` of terms. -/
theorem figureEightSeq_mul (t : Rˣ) (m : ℤ) {K : ℕ} (hK : m.natAbs ≤ K) :
    ((t : R) ^ 4 - 1) * ((t ^ (2 * m) : Rˣ) : R) * figureEightSeq t m =
      (t : R) ^ 2 * (((t ^ (2 * m) : Rˣ) : R) ^ 2 - 1) * ∑ k ∈ Finset.range K,
        habiroTerm (((t ^ (2 * m) : Rˣ) : R) ^ 2) ((((t ^ (2 * m))⁻¹ : Rˣ) : R) ^ 2) ((t : R) ^ 4)
          (((t⁻¹ : Rˣ) : R) ^ 4) k := by
  have hT : ∀ a : ℕ, ((t : R) ^ 2) ^ a * (((t⁻¹ : Rˣ) : R) ^ 2) ^ a = 1 := fun a => by
    rw [← mul_pow, ← mul_pow, Units.mul_inv, one_pow, one_pow]
  have e4 : ∀ (x : R) (a : ℕ), ((x ^ 2) ^ a) ^ 2 = (x ^ 4) ^ a := fun x a => by ring
  obtain ⟨a, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · rw [Int.natAbs_natCast] at hK
    rw [← zpow_neg, ← mul_neg, val_zpow_two_mul_natCast, val_zpow_two_mul_neg_natCast, e4, e4]
    exact figureEightSeq_natCast_mul t hK
  · rw [Int.natAbs_neg, Int.natAbs_natCast] at hK
    rw [← zpow_neg, ← mul_neg, neg_neg, val_zpow_two_mul_natCast, val_zpow_two_mul_neg_natCast,
      e4, e4, figureEightSeq_neg, Finset.sum_congr rfl fun k _ => habiroTerm_comm _ _ _ _ k]
    have h := figureEightSeq_natCast_mul t hK
    have e4' : ((t : R) ^ 4) ^ a = (((t : R) ^ 2) ^ a) ^ 2 := (e4 _ a).symm
    have e4'' : (((t⁻¹ : Rˣ) : R) ^ 4) ^ a = ((((t⁻¹ : Rˣ) : R) ^ 2) ^ a) ^ 2 := (e4 _ a).symm
    rw [e4', e4''] at h ⊢
    linear_combination (-((((t⁻¹ : Rˣ) : R) ^ 2) ^ a) ^ 2) * h +
      (((t : R) ^ 4 - 1) * (((t⁻¹ : Rˣ) : R) ^ 2) ^ a * figureEightSeq t a -
        (t : R) ^ 2 * (∑ k ∈ Finset.range K,
          habiroTerm ((((t : R) ^ 2) ^ a) ^ 2) (((((t⁻¹ : Rˣ) : R) ^ 2) ^ a) ^ 2) ((t : R) ^ 4)
            (((t⁻¹ : Rˣ) : R) ^ 4) k) *
          (((t : R) ^ 2) ^ a * (((t⁻¹ : Rˣ) : R) ^ 2) ^ a + 1)) * hT a

/-- **The inhomogeneous recurrence of order two of the figure-eight sequence**: with
`M = t ^ (2 n)`,
`(t⁴ - 1) (b₂(M) J(n + 2) + b₁(M) J(n + 1) + b₀(M) J(n)) = b(M)`. -/
theorem figureEightSeq_recurrence (t : Rˣ) (n : ℤ) :
    ((t : R) ^ 4 - 1) *
      ((((t : R) ^ 4 * ((t ^ (2 * n) : Rˣ) : R) ^ 2 - 1) * (t : R) ^ 12 *
            ((t ^ (2 * n) : Rˣ) : R) ^ 4 * ((t : R) ^ 4 * ((t ^ (2 * n) : Rˣ) : R) ^ 4 - 1)) *
          figureEightSeq t (n + 2) +
        (-(((t : R) ^ 4 * ((t ^ (2 * n) : Rˣ) : R) ^ 2 - 1) * (t : R) ^ 2 *
            (((t : R) ^ 4 * ((t ^ (2 * n) : Rˣ) : R) ^ 4 - 1) *
                ((t : R) ^ 8 * ((t ^ (2 * n) : Rˣ) : R) ^ 4 - 1) *
                ((t : R) ^ 12 * ((t ^ (2 * n) : Rˣ) : R) ^ 4 - 1) -
              (t : R) ^ 4 * ((t ^ (2 * n) : Rˣ) : R) ^ 2 *
                ((t : R) ^ 16 * ((t ^ (2 * n) : Rˣ) : R) ^ 8 - 1)))) *
          figureEightSeq t (n + 1) +
        (((t : R) ^ 4 * ((t ^ (2 * n) : Rˣ) : R) ^ 2 - 1) * (t : R) ^ 8 *
            ((t ^ (2 * n) : Rˣ) : R) ^ 4 * ((t : R) ^ 12 * ((t ^ (2 * n) : Rˣ) : R) ^ 4 - 1)) *
          figureEightSeq t n) =
      (t : R) ^ 6 * ((t ^ (2 * n) : Rˣ) : R) *
        ((t : R) ^ 4 * ((t ^ (2 * n) : Rˣ) : R) ^ 4 - 1) *
        ((t : R) ^ 8 * ((t ^ (2 * n) : Rˣ) : R) ^ 4 - 1) *
        ((t : R) ^ 12 * ((t ^ (2 * n) : Rˣ) : R) ^ 4 - 1) := by
  have hT : (t : R) * ((t⁻¹ : Rˣ) : R) = 1 := Units.mul_inv t
  have hT2 : (t : R) ^ 2 * ((t⁻¹ : Rˣ) : R) ^ 2 = 1 := by rw [← mul_pow, hT, one_pow]
  have hT4 : (t : R) ^ 4 * ((t⁻¹ : Rˣ) : R) ^ 4 = 1 := by rw [← mul_pow, hT, one_pow]
  have hM : ((t ^ (2 * n) : Rˣ) : R) * (((t ^ (2 * n))⁻¹ : Rˣ) : R) = 1 := Units.mul_inv _
  have hM2 : ((t ^ (2 * n) : Rˣ) : R) ^ 2 * (((t ^ (2 * n))⁻¹ : Rˣ) : R) ^ 2 = 1 := by
    rw [← mul_pow, hM, one_pow]
  have e1 : ((t ^ (2 * (n + 1)) : Rˣ) : R) = (t : R) ^ 2 * ((t ^ (2 * n) : Rˣ) : R) := by
    rw [mul_add, mul_one, zpow_add, zpow_ofNat, Units.val_mul, Units.val_pow_eq_pow_val, mul_comm]
  have e1i : (((t ^ (2 * (n + 1)))⁻¹ : Rˣ) : R) =
      ((t⁻¹ : Rˣ) : R) ^ 2 * (((t ^ (2 * n))⁻¹ : Rˣ) : R) := by
    rw [mul_add, mul_one, zpow_add, zpow_ofNat, mul_inv, Units.val_mul, ← inv_pow,
      Units.val_pow_eq_pow_val, mul_comm]
  have e2 : ((t ^ (2 * (n + 2)) : Rˣ) : R) = (t : R) ^ 4 * ((t ^ (2 * n) : Rˣ) : R) := by
    rw [show (2 : ℤ) * (n + 2) = 2 * n + 4 by ring, zpow_add, zpow_ofNat, Units.val_mul,
      Units.val_pow_eq_pow_val, mul_comm]
  have e2i : (((t ^ (2 * (n + 2)))⁻¹ : Rˣ) : R) =
      ((t⁻¹ : Rˣ) : R) ^ 4 * (((t ^ (2 * n))⁻¹ : Rˣ) : R) := by
    rw [show (2 : ℤ) * (n + 2) = 2 * n + 4 by ring, zpow_add, zpow_ofNat, mul_inv, Units.val_mul,
      ← inv_pow, Units.val_pow_eq_pow_val, mul_comm]
  obtain ⟨j, hK0, hK1, hK2, hbd⟩ : ∃ j : ℕ, n.natAbs ≤ j + 2 ∧ (n + 1).natAbs ≤ j + 2 ∧
      (n + 2).natAbs ≤ j + 2 ∧
      (((t ^ (2 * n) : Rˣ) : R) ^ 2 - 1) * ((t : R) ^ 4 * ((t ^ (2 * n) : Rˣ) : R) ^ 2 - 1) *
        (((t : R) ^ 4) ^ 2 * ((t ^ (2 * n) : Rˣ) : R) ^ 2 - 1) *
        habiroCore (((t ^ (2 * n) : Rˣ) : R) ^ 2) ((((t ^ (2 * n))⁻¹ : Rˣ) : R) ^ 2)
          ((t : R) ^ 4) (((t⁻¹ : Rˣ) : R) ^ 4) j = 0 := by
    have e4 : ∀ (x : R) (a : ℕ), ((x ^ 2) ^ a) ^ 2 = (x ^ 4) ^ a := fun x a => by ring
    obtain ⟨a, rfl | rfl⟩ := Int.eq_nat_or_neg n
    · rcases Nat.eq_zero_or_pos a with rfl | ha
      · refine ⟨0, by simp, by simp, by simp, ?_⟩
        rw [Nat.cast_zero, mul_zero, zpow_zero, Units.val_one, one_pow, sub_self, zero_mul,
          zero_mul, zero_mul]
      · refine ⟨a, by omega, by omega, by omega, ?_⟩
        rw [val_zpow_two_mul_natCast, e4, habiroCore_pow_eq_zero _ _ _ ha le_rfl, mul_zero]
    · refine ⟨a - 2, by omega, by omega, by omega, ?_⟩
      rw [val_zpow_two_mul_neg_natCast, e4]
      exact habiroCore_inv_pow_eq_zero hT4 _ (by omega)
  have h0 := figureEightSeq_mul t n hK0
  have h1 := figureEightSeq_mul t (n + 1) hK1
  have h2 := figureEightSeq_mul t (n + 2) hK2
  have hB := habiro_telescope hM2 hT4 j
  rw [e1, e1i, show ((t : R) ^ 2 * ((t ^ (2 * n) : Rˣ) : R)) ^ 2 =
      (t : R) ^ 4 * ((t ^ (2 * n) : Rˣ) : R) ^ 2 by ring,
    show (((t⁻¹ : Rˣ) : R) ^ 2 * (((t ^ (2 * n))⁻¹ : Rˣ) : R)) ^ 2 =
      ((t⁻¹ : Rˣ) : R) ^ 4 * (((t ^ (2 * n))⁻¹ : Rˣ) : R) ^ 2 by ring] at h1
  rw [e2, e2i, show ((t : R) ^ 4 * ((t ^ (2 * n) : Rˣ) : R)) ^ 2 =
      ((t : R) ^ 4) ^ 2 * ((t ^ (2 * n) : Rˣ) : R) ^ 2 by ring,
    show (((t⁻¹ : Rˣ) : R) ^ 4 * (((t ^ (2 * n))⁻¹ : Rˣ) : R)) ^ 2 =
      (((t⁻¹ : Rˣ) : R) ^ 4) ^ 2 * (((t ^ (2 * n))⁻¹ : Rˣ) : R) ^ 2 by ring] at h2
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum] at hB
  generalize figureEightSeq t n = J0 at h0 ⊢
  generalize figureEightSeq t (n + 1) = J1 at h1 ⊢
  generalize figureEightSeq t (n + 2) = J2 at h2 ⊢
  generalize (∑ k ∈ Finset.range (j + 2), habiroTerm (((t ^ (2 * n) : Rˣ) : R) ^ 2)
    ((((t ^ (2 * n))⁻¹ : Rˣ) : R) ^ 2) ((t : R) ^ 4) (((t⁻¹ : Rˣ) : R) ^ 4) k) = s0 at h0 hB
  generalize (∑ k ∈ Finset.range (j + 2), habiroTerm ((t : R) ^ 4 * ((t ^ (2 * n) : Rˣ) : R) ^ 2)
    (((t⁻¹ : Rˣ) : R) ^ 4 * (((t ^ (2 * n))⁻¹ : Rˣ) : R) ^ 2) ((t : R) ^ 4)
    (((t⁻¹ : Rˣ) : R) ^ 4) k) = s1 at h1 hB
  generalize (∑ k ∈ Finset.range (j + 2),
    habiroTerm (((t : R) ^ 4) ^ 2 * ((t ^ (2 * n) : Rˣ) : R) ^ 2)
    ((((t⁻¹ : Rˣ) : R) ^ 4) ^ 2 * (((t ^ (2 * n))⁻¹ : Rˣ) : R) ^ 2) ((t : R) ^ 4)
    (((t⁻¹ : Rˣ) : R) ^ 4) k) = s2 at h2 hB
  generalize habiroCore (((t ^ (2 * n) : Rˣ) : R) ^ 2) ((((t ^ (2 * n))⁻¹ : Rˣ) : R) ^ 2)
    ((t : R) ^ 4) (((t⁻¹ : Rˣ) : R) ^ 4) j = E at hbd hB
  generalize ((t ^ (2 * n) : Rˣ) : R) = M at *
  generalize (((t ^ (2 * n))⁻¹ : Rˣ) : R) = Mi at *
  generalize (t : R) = T at *
  generalize ((t⁻¹ : Rˣ) : R) = Ti at *
  have h0' : (T ^ 4 - 1) * J0 = T ^ 2 * Mi * (M ^ 2 - 1) * s0 := by
    linear_combination Mi * h0 - ((T ^ 4 - 1) * J0) * hM
  have h1' : (T ^ 4 - 1) * J1 = Mi * (T ^ 4 * M ^ 2 - 1) * s1 := by
    linear_combination (Ti ^ 2 * Mi) * h1 - ((T ^ 4 - 1) * J1 * T ^ 2 * Ti ^ 2) * hM -
      ((T ^ 4 - 1) * J1 - Mi * (T ^ 4 * M ^ 2 - 1) * s1) * hT2
  have h2' : (T ^ 4 - 1) * J2 = Ti ^ 2 * Mi * ((T ^ 4) ^ 2 * M ^ 2 - 1) * s2 := by
    linear_combination (Ti ^ 4 * Mi) * h2 - ((T ^ 4 - 1) * J2 * T ^ 4 * Ti ^ 4) * hM -
      ((T ^ 4 - 1) * J2) * hT4 + (Ti ^ 2 * Mi * ((T ^ 4) ^ 2 * M ^ 2 - 1) * s2) * hT2
  linear_combination ((T ^ 4 * M ^ 2 - 1) * T ^ 12 * M ^ 4 * (T ^ 4 * M ^ 4 - 1)) * h2' +
    (-((T ^ 4 * M ^ 2 - 1) * T ^ 2 * ((T ^ 4 * M ^ 4 - 1) * (T ^ 8 * M ^ 4 - 1) *
      (T ^ 12 * M ^ 4 - 1) - T ^ 4 * M ^ 2 * (T ^ 16 * M ^ 8 - 1)))) * h1' +
    ((T ^ 4 * M ^ 2 - 1) * T ^ 8 * M ^ 4 * (T ^ 12 * M ^ 4 - 1)) * h0' +
    (T ^ 2 * Mi) * hB +
    (T ^ 2 * Mi * (T ^ 4 * M ^ 2 - 1) *
      (T ^ 8 * M ^ 4 * (T ^ 8 * M ^ 2 - 1) * (T ^ 4 * M ^ 4 - 1)) * s2) * hT2 +
    (T ^ 6 * M * ((T ^ 4 * M ^ 4 - 1) * (T ^ 8 * M ^ 4 - 1) * (T ^ 12 * M ^ 4 - 1))) * hM -
    (T ^ 2 * Mi * (T ^ 4 * M ^ 2 - 1) * ((T ^ 4 * M ^ 4 - 1) * (T ^ 8 * M ^ 4 - 1) *
      (T ^ 12 * M ^ 4 - 1)) * (T ^ 4) ^ (j + 2) * M ^ 2) * hbd

end QHolonomic
