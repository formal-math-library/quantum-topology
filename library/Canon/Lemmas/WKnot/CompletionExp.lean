import Canon.Lemmas.WKnot.ExpRec
import Canon.WKnot.Expansion
import Canon.Lemmas.PowerSeries.LogOf
import Mathlib.Analysis.Normed.Algebra.Exponential

/-!
# The exponential in the graded completion of the space of arrow diagrams

The exponential series converges on the elements without term of degree zero, and, the
space of arrow diagrams being commutative, its terms are given by the recursion of
`WKnot.expRec`. The proof uses the Euler operator of the graded completion, which
multiplies the term of degree `m` by `m`: it is a derivation, and it sends `exp a` to `exp a`
times the image of `a`. Also the logarithm of `e ^ (n x) * f` for a rational power series `f`
with constant term `1`.
-/

namespace WKnot

open Finset

namespace ArrowSpace

namespace Completion

/-- The term of degree `m` of a product in the graded completion is the sum of the products
of the terms of degrees `i` and `j` with `i + j = m`. -/
theorem coe_mul_apply' (a b : Completion) (m : ℕ) :
    ((a * b) m : ArrowSpace) = ∑ p ∈ antidiagonal m, (a p.1 : ArrowSpace) * b p.2 :=
  Completion.coe_mul_apply a b m

/-- The unit of the graded completion is the unit of the space of arrow diagrams, in degree
zero. -/
theorem coe_one_apply (m : ℕ) : ((1 : Completion) m : ArrowSpace) = if m = 0 then 1 else 0 :=
  coe_of_apply_of_mem one_mem_degreePart m

/-- The powers of an element without term of degree zero start in higher and higher
degrees. -/
theorem pow_apply_of_lt {a : Completion} (ha : a 0 = 0) {n m : ℕ} (h : m < n) :
    (a ^ n) m = 0 := by
  induction n generalizing m with
  | zero => omega
  | succ n ih =>
    refine Subtype.ext ?_
    rw [pow_succ, coe_mul_apply', Submodule.coe_zero]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hp' := Finset.mem_antidiagonal.1 hp
    rcases Nat.lt_or_ge p.1 n with h1 | h1
    · rw [ih h1, Submodule.coe_zero, zero_mul]
    · rw [show p.2 = 0 by omega, ha, Submodule.coe_zero, mul_zero]

/-- The series `∑ aⁿ / n!` of an element `a` without term of degree zero has a sum, computed
degree by degree: in degree `m` only the powers `n ≤ m` contribute. -/
theorem hasSum_exp_aux {a : Completion} (ha : a 0 = 0) :
    HasSum (fun n : ℕ => ((n.factorial : ℚ)⁻¹) • a ^ n)
      (fun m => ∑ n ∈ Finset.range (m + 1), (((n.factorial : ℚ)⁻¹) • a ^ n) m) := by
  refine hasSum_of_forall_finset fun m => ⟨Finset.range (m + 1), fun n hn => ?_, rfl⟩
  rw [Finset.mem_range, not_lt] at hn
  rw [Completion.smul_apply, pow_apply_of_lt ha (by omega), smul_zero]

/-- The exponential series converges on the elements without term of degree zero. -/
theorem hasSum_exp {a : Completion} (ha : a 0 = 0) :
    HasSum (fun n : ℕ => ((n.factorial : ℚ)⁻¹) • a ^ n) (NormedSpace.exp a) := by
  rw [NormedSpace.exp_eq_tsum_rat]
  exact (hasSum_exp_aux ha).summable.hasSum

/-- The term of degree `m` of the exponential of an element without term of degree zero is
a finite sum, over any range of exponents that contains `0, …, m`. -/
theorem coe_exp_apply_eq_sum {a : Completion} (ha : a 0 = 0) {m N : ℕ} (h : m < N) :
    (NormedSpace.exp a m : ArrowSpace) =
      ∑ n ∈ range N, ((n.factorial : ℚ)⁻¹) • ((a ^ n) m : ArrowSpace) := by
  rw [(hasSum_exp ha).unique (hasSum_exp_aux ha), Submodule.coe_sum]
  refine (Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun n _ hn => ?_).trans
    (Finset.sum_congr rfl fun n _ => ?_)
  · rw [Finset.mem_range, not_lt] at hn
    rw [Completion.smul_apply, pow_apply_of_lt ha (by omega), smul_zero, Submodule.coe_zero]
  · rw [Completion.smul_apply, Submodule.coe_smul]

/-- The Euler operator `E` of the graded completion of the space of arrow diagrams (Bar-Natan
and Dancso, *Finite type invariants of w-knotted objects I*, Section 3.7.1): the operator
that multiplies the term of degree `m` by `m`. It is a derivation. -/
noncomputable def euler (c : Completion) : Completion :=
  fun m => (m : ℚ) • c m

/-- The term of degree `m` of the Euler operator of an element. -/
theorem euler_apply (c : Completion) (m : ℕ) : euler c m = (m : ℚ) • c m :=
  rfl

/-- The Leibniz rule for the Euler operator of the graded completion. -/
theorem euler_mul (c c' : Completion) : euler (c * c') = euler c * c' + c * euler c' := by
  funext m
  refine Subtype.ext ?_
  rw [euler_apply, Submodule.coe_smul, coe_mul_apply', Completion.add_apply, Submodule.coe_add,
    coe_mul_apply', coe_mul_apply', Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [euler_apply, euler_apply, Submodule.coe_smul, Submodule.coe_smul, smul_mul_assoc,
    mul_smul_comm, ← add_smul, ← Finset.mem_antidiagonal.1 hp, Nat.cast_add]

/-- If the space of arrow diagrams is commutative, so is its graded completion. -/
theorem mul_comm_of_forall (hc : ∀ x y : ArrowSpace, x * y = y * x) (a b : Completion) :
    a * b = b * a := by
  funext m
  refine Subtype.ext ?_
  rw [coe_mul_apply', coe_mul_apply']
  calc ∑ p ∈ antidiagonal m, (a p.1 : ArrowSpace) * b p.2
      = ∑ p ∈ antidiagonal m, (b p.swap.1 : ArrowSpace) * a p.swap.2 :=
        Finset.sum_congr rfl fun p _ => hc _ _
    _ = ∑ p ∈ antidiagonal m, (b p.1 : ArrowSpace) * a p.2 :=
        Finset.Nat.sum_antidiagonal_swap (f := fun p : ℕ × ℕ => (b p.1 : ArrowSpace) * a p.2)

/-- The Euler operator of a power, the space of arrow diagrams being commutative. -/
theorem euler_pow_succ (hc : ∀ x y : ArrowSpace, x * y = y * x) (a : Completion) (n : ℕ) :
    euler (a ^ (n + 1)) = ((n : ℚ) + 1) • (a ^ n * euler a) := by
  induction n with
  | zero => rw [zero_add, pow_one, pow_zero, one_mul, Nat.cast_zero, zero_add, one_smul]
  | succ n ih =>
    rw [pow_succ, euler_mul, ih, smul_mul_assoc, mul_assoc, mul_comm_of_forall hc (euler a) a,
      ← mul_assoc, ← pow_succ, Nat.cast_succ, add_smul ((n : ℚ) + 1) 1, one_smul]

/-- The terms of the powers of an element, the space of arrow diagrams being commutative:
`k + 1` times the term of degree `k + 1` of the power `n + 1`, from the terms of the power
`n`. -/
theorem succ_smul_coe_pow_succ_apply (hc : ∀ x y : ArrowSpace, x * y = y * x) (a : Completion)
    (n k : ℕ) :
    ((k : ℚ) + 1) • ((a ^ (n + 1)) (k + 1) : ArrowSpace) =
      ((n : ℚ) + 1) • ∑ j ∈ range (k + 1),
        ((j : ℚ) + 1) • (((a ^ n) (k - j) : ArrowSpace) * (a (j + 1) : ArrowSpace)) := by
  have h := congrArg (fun c : Completion => (c (k + 1) : ArrowSpace)) (euler_pow_succ hc a n)
  simp only [euler_apply, Completion.smul_apply, Submodule.coe_smul, coe_mul_apply',
    Nat.cast_succ] at h
  rw [h, Finset.Nat.sum_antidiagonal_succ', Nat.cast_zero, zero_smul, mul_zero, zero_add,
    ← Finset.Nat.sum_antidiagonal_swap, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  simp only [Prod.swap_prod_mk, mul_smul_comm, Nat.cast_succ]

/-- The terms of the exponential of an element `a` without term of degree zero are the
coefficients of the exponential of the series with coefficients `a 1, a 2, …`. -/
theorem coe_exp_apply (hc : ∀ x y : ArrowSpace, x * y = y * x) {a : Completion} (ha : a 0 = 0)
    (m : ℕ) :
    (NormedSpace.exp a m : ArrowSpace) = expRec (fun j => (a j : ArrowSpace)) m := by
  refine eq_expRec (b := fun m => (NormedSpace.exp a m : ArrowSpace)) ?_ (fun k => ?_) m
  · rw [coe_exp_apply_eq_sum ha (Nat.lt_succ_self 0), Finset.sum_range_one, Nat.factorial_zero,
      Nat.cast_one, inv_one, one_smul, pow_zero, coe_one_apply, if_pos rfl]
  · have hR : ∀ j ∈ range (k + 1),
        ((j : ℚ) + 1) • ((a (j + 1) : ArrowSpace) * (NormedSpace.exp a (k - j) : ArrowSpace)) =
          ∑ n ∈ range (k + 1), ((n.factorial : ℚ)⁻¹) •
            (((j : ℚ) + 1) • (((a ^ n) (k - j) : ArrowSpace) * (a (j + 1) : ArrowSpace))) := by
      intro j _
      rw [coe_exp_apply_eq_sum ha (N := k + 1) (by omega), Finset.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [mul_smul_comm, smul_comm, hc]
    rw [Finset.sum_congr rfl hR, Finset.sum_comm, coe_exp_apply_eq_sum ha (Nat.lt_succ_self _),
      Finset.smul_sum, Finset.sum_range_succ', pow_zero, coe_one_apply, if_neg (Nat.succ_ne_zero k),
      smul_zero, smul_zero, add_zero]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [smul_comm, succ_smul_coe_pow_succ_apply hc, ← Finset.smul_sum, smul_smul]
    congr 1
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_inv, mul_comm, ← mul_assoc,
      mul_inv_cancel₀ (Nat.cast_add_one_ne_zero n), one_mul]

end Completion

end ArrowSpace

/-- The integer powers of the exponential series have constant term `1`. -/
theorem constantCoeff_zpow_exp (n : ℤ) :
    PowerSeries.constantCoeff
      (((PowerSeries.isUnit_exp ℚ).unit ^ n : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) = 1 := by
  have h : Units.map (PowerSeries.constantCoeff (R := ℚ)).toMonoidHom
      (PowerSeries.isUnit_exp ℚ).unit = 1 := by
    ext
    simp
  have h' := congrArg Units.val (map_zpow (Units.map
    (PowerSeries.constantCoeff (R := ℚ)).toMonoidHom) (PowerSeries.isUnit_exp ℚ).unit n)
  rw [h, one_zpow] at h'
  exact h'

/-- The derivative of the `n`-th power of the exponential series, for an integer `n`, is
`n` times this power. -/
theorem derivative_zpow_exp (n : ℤ) :
    PowerSeries.derivative ℚ
        (((PowerSeries.isUnit_exp ℚ).unit ^ n : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) =
      (n : ℚ) • (((PowerSeries.isUnit_exp ℚ).unit ^ n : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) := by
  have hu : (((PowerSeries.isUnit_exp ℚ).unit : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) =
      PowerSeries.exp ℚ := (PowerSeries.isUnit_exp ℚ).unit_spec
  induction n using Int.induction_on with
  | zero => rw [zpow_zero, Units.val_one, Derivation.map_one_eq_zero, Int.cast_zero, zero_smul]
  | succ i ih =>
    rw [zpow_add_one, Units.val_mul, Derivation.leibniz, ih, hu, PowerSeries.derivative_exp,
      smul_eq_mul, smul_eq_mul]
    simp only [Algebra.smul_def, Int.cast_add, Int.cast_one, map_add, map_one]
    ring
  | pred i ih =>
    have hinv := Units.inv_mul (PowerSeries.isUnit_exp ℚ).unit
    rw [hu] at hinv
    rw [zpow_sub_one, Units.val_mul, Derivation.leibniz, ih, PowerSeries.derivative_inv, hu,
      PowerSeries.derivative_exp, smul_eq_mul, smul_eq_mul]
    simp only [Algebra.smul_def, Int.cast_sub, Int.cast_one, map_sub, map_one]
    linear_combination (-(((PowerSeries.isUnit_exp ℚ).unit ^ (-(i : ℤ)) : (PowerSeries ℚ)ˣ) :
      PowerSeries ℚ) * (((PowerSeries.isUnit_exp ℚ).unit⁻¹ : (PowerSeries ℚ)ˣ) :
        PowerSeries ℚ)) * hinv

/-- The product of an integer power of the exponential series and a series with constant
term `1` has constant term `1`. -/
theorem constantCoeff_zpow_exp_mul (n : ℤ) {f : PowerSeries ℚ}
    (hf : PowerSeries.constantCoeff f = 1) :
    PowerSeries.constantCoeff ((((PowerSeries.isUnit_exp ℚ).unit ^ n : (PowerSeries ℚ)ˣ) :
      PowerSeries ℚ) * f) = 1 := by
  rw [map_mul, constantCoeff_zpow_exp, hf, mul_one]

/-- The logarithm of `e ^ (n x) * f` is `n x` plus the logarithm of `f`, in the form of its
logarithmic derivative. -/
theorem mul_derivative_logOf_zpow_exp_mul (n : ℤ) {f : PowerSeries ℚ}
    (hf : PowerSeries.constantCoeff f = 1) :
    f * PowerSeries.derivative ℚ
        (PowerSeries.logOf ((((PowerSeries.isUnit_exp ℚ).unit ^ n : (PowerSeries ℚ)ˣ) :
          PowerSeries ℚ) * f) - (n : ℚ) • PowerSeries.X) =
      PowerSeries.derivative ℚ f := by
  have h := PowerSeries.mul_derivative_logOf (constantCoeff_zpow_exp_mul n hf)
  rw [Derivation.leibniz, derivative_zpow_exp, smul_eq_mul, smul_eq_mul] at h
  refine (Units.mul_right_inj ((PowerSeries.isUnit_exp ℚ).unit ^ n)).1 ?_
  rw [map_sub, Derivation.map_smul, PowerSeries.derivative_X]
  simp only [Algebra.smul_def] at h ⊢
  linear_combination h

end WKnot
