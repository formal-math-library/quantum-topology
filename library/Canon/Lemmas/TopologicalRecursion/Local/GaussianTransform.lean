/-
The Laplace transform at a nondegenerate critical point, as a formal series.
-/
import Canon.Lemmas.SymmetricFunction.CompleteSeries
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# The formal Laplace transform at a simple ramification point

If `x = x(a) + c u² / 2` near a simple zero `a` of `dx`, the asymptotic expansion of
`∫ h(u) e^(-c u²/(2z)) du`, divided by the integral at `h = 1`, is the series
`∑ (2k-1)!! [u^(2k)] h · (z/c)^k`.  Here it is a linear map of power series, and the two rules used
with the integral are identities of coefficients: exact differentials integrate to zero, and the
factor `e^(-c u²/2)` moves `z` to `z/(1+z)`.

## Main results

* `TopologicalRecursion.Local.gauss`: the transform.
* `TopologicalRecursion.Local.gauss_X_mul`: integration by parts.
* `TopologicalRecursion.Local.gauss_mul_gaussian`: the shift of `z`.
-/

noncomputable section

open PowerSeries SymmetricFunction
open scoped Nat

namespace TopologicalRecursion.Local

variable {R : Type*} [CommRing R]

/-- The Gaussian moments of a series, with variance `v z`. -/
def gauss (v : R) : R⟦X⟧ →ₗ[R] R⟦X⟧ where
  toFun h := mk fun k => ((2 * k - 1)‼ : R) * coeff (2 * k) h * v ^ k
  map_add' h h' := by ext k; simp only [coeff_mk, map_add]; ring
  map_smul' r h := by
    ext k
    simp only [coeff_mk, coeff_smul, RingHom.id_apply]
    simp only [smul_eq_mul]
    ring

@[simp] theorem coeff_gauss (v : R) (h : R⟦X⟧) (k : ℕ) :
    coeff k (gauss v h) = ((2 * k - 1)‼ : R) * coeff (2 * k) h * v ^ k := by
  simp [gauss]

/-- A constant factor passes through the transform. -/
theorem gauss_C_mul (v r : R) (h : R⟦X⟧) : gauss v (C r * h) = C r * gauss v h := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_C_mul]

/-- **Integration by parts**: `u h` has the transform of `v z h'`. -/
theorem gauss_X_mul (v : R) (h : R⟦X⟧) :
    gauss v (X * h) = C v * X * gauss v (d⁄dX R h) := by
  ext k
  cases k with
  | zero => simp
  | succ k =>
    rw [coeff_gauss, mul_assoc (C v), coeff_C_mul, coeff_succ_X_mul, coeff_gauss, coeff_derivative,
      show 2 * (k + 1) = 2 * k + 1 + 1 by ring, coeff_succ_X_mul, Nat.add_sub_cancel,
      Nat.doubleFactorial_add_one]
    push_cast
    ring

/-- Scaling the variance scales the variable. -/
theorem gauss_mul_left (r v : R) (h : R⟦X⟧) : gauss (r * v) h = rescale r (gauss v h) := by
  ext k
  rw [coeff_rescale, coeff_gauss, coeff_gauss, mul_pow]
  ring

section Algebra

variable [Algebra ℚ R]

/-- The series of `(1 + z) ^ α`. -/
def onePlusPow (α : R) : R⟦X⟧ :=
  completeSeries fun k => (-1) ^ (k + 1) * α

/-- Exponents add. -/
theorem onePlusPow_add (α β : R) : onePlusPow (α + β) = onePlusPow α * onePlusPow β := by
  rw [onePlusPow, onePlusPow, onePlusPow, ← completeSeries_add]
  refine congrArg completeSeries (funext fun k => ?_)
  rw [Pi.add_apply, mul_add]

@[simp] theorem constantCoeff_onePlusPow (α : R) : constantCoeff (onePlusPow α) = 1 :=
  constantCoeff_completeSeries _

/-- `(1 + z) E' = α E`. -/
theorem one_add_X_mul_derivative_onePlusPow (α : R) :
    (1 + X) * d⁄dX R (onePlusPow α) = C α * onePlusPow α := by
  rw [onePlusPow, derivative_completeSeries, ← mul_assoc]
  congr 1
  ext n
  rw [add_mul, one_mul, map_add, coeff_C]
  cases n with
  | zero => simp [powerSumSeries]
  | succ n =>
    rw [coeff_succ_X_mul]
    simp [powerSumSeries]
    ring

/-- The recursion for the coefficients of `(1 + z) ^ α`. -/
theorem succ_mul_coeff_onePlusPow (α : R) (i : ℕ) :
    ((i : R) + 1) * coeff (i + 1) (onePlusPow α) = (α - i) * coeff i (onePlusPow α) := by
  have h := congrArg (coeff i) (one_add_X_mul_derivative_onePlusPow α)
  rw [add_mul, one_mul, map_add, coeff_derivative, coeff_C_mul] at h
  cases i with
  | zero =>
    simp only [coeff_zero_X_mul, add_zero] at h
    rw [mul_comm, h]
    simp
  | succ i =>
    rw [coeff_succ_X_mul, coeff_derivative] at h
    push_cast at h ⊢
    linear_combination h

/-- Multiplying by a positive natural number is injective. -/
theorem natCast_succ_mul_cancel {n : ℕ} {x y : R} (h : ((n : R) + 1) * x = ((n : R) + 1) * y) :
    x = y :=
  sub_eq_zero.1 (eq_zero_of_natCast_mul n.succ_ne_zero (by push_cast; rw [mul_sub, h, sub_self]))

/-- The coefficients at a negative integer exponent. -/
theorem coeff_onePlusPow_neg_succ (N i : ℕ) :
    coeff i (onePlusPow (-((N : R) + 1))) = (-1) ^ i * ((N + i).choose i : R) := by
  induction i with
  | zero => simp
  | succ i ih =>
    refine natCast_succ_mul_cancel (n := i) ?_
    have hc : (((N + i + 1).choose (i + 1) : R)) * ((i : R) + 1) =
        ((N : R) + i + 1) * ((N + i).choose i : R) := by
      exact_mod_cast congrArg (Nat.cast : ℕ → R) (Nat.add_one_mul_choose_eq (N + i) i).symm
    rw [succ_mul_coeff_onePlusPow, ih, pow_succ, show N + (i + 1) = N + i + 1 from rfl]
    linear_combination (-1) ^ i * hc

/-- `(1 + z) ^ 1 = 1 + z`. -/
theorem onePlusPow_one : onePlusPow (1 : R) = 1 + X := by
  refine (eq_completeSeries (by simp) ?_).symm
  ext n
  rw [map_add (d⁄dX R), Derivation.map_one_eq_zero, derivative_X, zero_add, mul_add, mul_one,
    map_add, coeff_one]
  cases n with
  | zero => simp [powerSumSeries]
  | succ n =>
    rw [coeff_succ_mul_X]
    simp [powerSumSeries]
    ring

/-- `(1 + z) ^ 0 = 1`. -/
theorem onePlusPow_zero : onePlusPow (0 : R) = 1 := by
  refine (eq_completeSeries (by simp) ?_).symm
  ext n
  simp [powerSumSeries]

/-- The series `z / (1 + z)`. -/
def shiftVar : R⟦X⟧ :=
  X * onePlusPow (-1)

theorem hasSubst_shiftVar : HasSubst (shiftVar : R⟦X⟧) :=
  HasSubst.of_constantCoeff_zero' (by simp [shiftVar])

/-- The derivative of `z / (1 + z)`. -/
theorem derivative_shiftVar : d⁄dX R (shiftVar : R⟦X⟧) = onePlusPow (-2) := by
  have h1 := one_add_X_mul_derivative_onePlusPow (-1 : R)
  have h2 : onePlusPow (-1 : R) * (1 + X) = 1 := by
    rw [← onePlusPow_one, ← onePlusPow_add, neg_add_cancel, onePlusPow_zero]
  rw [shiftVar, Derivation.leibniz, derivative_X, smul_eq_mul, smul_eq_mul, mul_one,
    show (-2 : R) = -1 + -1 by ring, onePlusPow_add]
  rw [map_neg, map_one, neg_one_mul] at h1
  linear_combination (-(X * d⁄dX R (onePlusPow (-1 : R))) - onePlusPow (-1)) * h2 +
    X * onePlusPow (-1) * h1

/-- The powers of `z / (1 + z)`. -/
theorem shiftVar_pow (j : ℕ) :
    (shiftVar : R⟦X⟧) ^ j = X ^ j * onePlusPow (-(j : R)) := by
  induction j with
  | zero => simp [onePlusPow_zero]
  | succ j ih =>
    rw [pow_succ, ih, shiftVar, pow_succ,
      show -((j + 1 : ℕ) : R) = -(j : R) + -1 by push_cast; ring, onePlusPow_add]
    ring

/-- The coefficients of `(1 + z) ^ α F(z / (1 + z))`. -/
theorem coeff_subst_shiftVar_mul (α : R) (F : R⟦X⟧) (k : ℕ) :
    coeff k (F.subst (shiftVar : R⟦X⟧) * onePlusPow α) =
      ∑ j ∈ Finset.range (k + 1), coeff j F * coeff (k - j) (onePlusPow (α - j)) := by
  have hlow : ∀ m ≤ k, coeff m (F.subst (shiftVar : R⟦X⟧)) =
      coeff m (∑ j ∈ Finset.range (k + 1), C (coeff j F) * (shiftVar : R⟦X⟧) ^ j) := by
    intro m hm
    rw [coeff_subst' hasSubst_shiftVar, finsum_eq_sum_of_support_subset _
      (s := Finset.range (k + 1)) (fun d hd => ?_), map_sum]
    · exact Finset.sum_congr rfl fun j _ => by rw [coeff_C_mul, smul_eq_mul]
    · rw [Finset.coe_range, Set.mem_Iio]
      by_contra hge
      refine hd ?_
      simp only
      rw [shiftVar_pow, coeff_X_pow_mul', if_neg (by omega), smul_zero]
  rw [coeff_mul, Finset.sum_congr rfl fun x hx => by
    rw [hlow x.1 (by have := Finset.HasAntidiagonal.mem_antidiagonal.1 hx; omega)],
    ← coeff_mul, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [mul_assoc, coeff_C_mul, shiftVar_pow, mul_assoc, ← onePlusPow_add, coeff_X_pow_mul',
    if_pos (by have := Finset.mem_range.1 hj; omega), neg_add_eq_sub]

/-- The series of `e^(-c u² / 2)`. -/
def gaussian (c : R) : R⟦X⟧ :=
  completeSeries fun k => if k = 2 then -c else 0

/-- `E' = -c u E`. -/
theorem derivative_gaussian (c : R) : d⁄dX R (gaussian c) = -(C c * X) * gaussian c := by
  rw [gaussian, derivative_completeSeries]
  congr 1
  ext n
  rcases n with _ | _ | n <;> simp [powerSumSeries]

@[simp] theorem constantCoeff_gaussian (c : R) : constantCoeff (gaussian c) = 1 :=
  constantCoeff_completeSeries _

/-- The odd coefficients of `e^(-c u²/2)` vanish. -/
theorem coeff_gaussian_odd (c : R) (i : ℕ) : coeff (2 * i + 1) (gaussian c) = 0 := by
  induction i with
  | zero =>
    have h := congrArg (coeff 0) (derivative_gaussian c)
    rw [coeff_derivative, neg_mul, map_neg, mul_assoc, coeff_C_mul, coeff_zero_X_mul] at h
    simpa using h
  | succ i ih =>
    have h := congrArg (coeff (2 * i + 2)) (derivative_gaussian c)
    rw [coeff_derivative, neg_mul, map_neg, mul_assoc, coeff_C_mul,
      show 2 * i + 2 = 2 * i + 1 + 1 from rfl, coeff_succ_X_mul, ih, mul_zero, neg_zero] at h
    rw [show 2 * (i + 1) + 1 = 2 * i + 1 + 1 + 1 from rfl]
    refine eq_zero_of_natCast_mul (n := 2 * i + 1 + 1 + 1) (by omega) ?_
    push_cast at h ⊢
    linear_combination h

/-- The recursion for the even coefficients of `e^(-c u²/2)`. -/
theorem succ_mul_coeff_gaussian (c : R) (i : ℕ) :
    2 * ((i : R) + 1) * coeff (2 * (i + 1)) (gaussian c) = -c * coeff (2 * i) (gaussian c) := by
  have h := congrArg (coeff (2 * i + 1)) (derivative_gaussian c)
  rw [coeff_derivative, neg_mul, map_neg, mul_assoc, coeff_C_mul, coeff_succ_X_mul] at h
  rw [show 2 * (i + 1) = 2 * i + 1 + 1 from rfl]
  push_cast at h ⊢
  linear_combination h

/-- **The shift of the variable**: for `v c = 1` the factor `e^(-c u²/2)` takes `z` to
`z / (1 + z)` and costs `(1 + z) ^ (-1/2)`. -/
theorem gauss_mul_gaussian {v c : R} (hvc : v * c = 1) (h : R⟦X⟧) :
    gauss v (h * gaussian c) =
      (gauss v h).subst (shiftVar : R⟦X⟧) * onePlusPow (algebraMap ℚ R (-1 / 2)) := by
  set α : R := algebraMap ℚ R (-1 / 2)
  have hα : 2 * α = -1 := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num
  have key : ∀ j i, v ^ i * ((2 * (j + i) - 1)‼ : R) * coeff (2 * i) (gaussian c) =
      ((2 * j - 1)‼ : R) * coeff i (onePlusPow (α - j)) := by
    intro j i
    induction i with
    | zero => simp
    | succ i ih =>
      refine natCast_succ_mul_cancel (n := i) ?_
      have h2 : ((2 * (j + (i + 1)) - 1)‼ : R) =
          (2 * ((j : R) + i) + 1) * ((2 * (j + i) - 1)‼ : R) := by
        rw [show 2 * (j + (i + 1)) - 1 = 2 * (j + i) + 1 by omega, Nat.doubleFactorial_add_one]
        push_cast
        ring
      have h3 := succ_mul_coeff_gaussian c i
      have h4 := succ_mul_coeff_onePlusPow (α - j) i
      refine natCast_succ_mul_cancel (n := 1) ?_
      rw [h2]
      push_cast
      linear_combination v ^ (i + 1) * (2 * ((j : R) + i) + 1) *
          ((2 * (j + i) - 1)‼ : R) * h3 - (2 * ((j : R) + i) + 1) * v ^ i *
          ((2 * (j + i) - 1)‼ : R) * coeff (2 * i) (gaussian c) * hvc -
        2 * ((2 * j - 1)‼ : R) * h4 - (2 * ((j : R) + i) + 1) * ih -
        ((2 * j - 1)‼ : R) * coeff i (onePlusPow (α - j)) * hα
  ext k
  rw [coeff_subst_shiftVar_mul, coeff_gauss, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun a b => coeff a h * coeff b (gaussian c)]
  have hpar : ∀ n : ℕ, ∑ a ∈ Finset.range (2 * n + 1),
      coeff a h * coeff (2 * k - a) (gaussian c) * (if a ≤ 2 * k then 1 else 0) =
      ∑ j ∈ Finset.range (n + 1),
        coeff (2 * j) h * coeff (2 * k - 2 * j) (gaussian c) * (if j ≤ k then 1 else 0) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 from rfl, Finset.sum_range_succ,
        Finset.sum_range_succ, ih, Finset.sum_range_succ _ (n + 1),
        show 2 * (n + 1) = 2 * n + 1 + 1 from rfl]
      have hodd : coeff (2 * n + 1) h * coeff (2 * k - (2 * n + 1)) (gaussian c) *
          (if 2 * n + 1 ≤ 2 * k then (1 : R) else 0) = 0 := by
        split_ifs with hle
        · rw [show 2 * k - (2 * n + 1) = 2 * (k - n - 1) + 1 by omega, coeff_gaussian_odd]
          simp
        · simp
      rw [hodd, add_zero]
      congr 2
      exact if_congr (by omega) rfl rfl
  have hsum := hpar k
  rw [Finset.sum_congr rfl fun a ha => by
      rw [if_pos (show a ≤ 2 * k by have := Finset.mem_range.1 ha; omega), mul_one],
    Finset.sum_congr (s₁ := Finset.range (k + 1))
      (g := fun j => coeff (2 * j) h * coeff (2 * k - 2 * j) (gaussian c)) rfl fun j hj => by
      rw [if_pos (show j ≤ k by have := Finset.mem_range.1 hj; omega), mul_one]] at hsum
  rw [hsum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
  rw [coeff_gauss, show 2 * (j + i) - 2 * j = 2 * i by omega, Nat.add_sub_cancel_left, pow_add]
  linear_combination coeff (2 * j) h * v ^ j * key j i

end Algebra

end TopologicalRecursion.Local
