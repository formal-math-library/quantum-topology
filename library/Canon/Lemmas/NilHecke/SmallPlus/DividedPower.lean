import Canon.Lemmas.NilHecke.SmallPlus.RootArith
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Algebra.Basic
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.Module

/-!
# Divided powers where `Φ_p (q²) = 0`

For an element `x` with `x ^ p = 0` of an algebra over such a ring the divided powers
`x ^ n / [n]!` exist for `n < p` and are zero afterwards. They multiply by quantum binomial
coefficients, they form a basis of `R[X] / (X ^ p)`, and those of a sum `x + y` with
`y x = q⁻² x y` are the convolution twisted by `q ^ (-a b)`. This is the algebra and coalgebra
behind the positive half of small quantum `sl₂`.
-/

namespace NilHecke.SmallPlus

open Finset

variable {R : Type*} [CommRing R] {q : Rˣ} {p : ℕ} {A : Type*} [Ring A] [Algebra R A]

/-- The divided power `x ^ n / [n]!`, zero where `[n]!` is not a unit. -/
noncomputable def dividedPower (q : Rˣ) (x : A) (n : ℕ) : A :=
  Ring.inverse (symFact q n) • x ^ n

/-- `x ^ (0) = 1`. -/
@[simp] theorem dividedPower_zero (x : A) : dividedPower q x 0 = 1 := by simp [dividedPower]

/-- The first divided power is the element. -/
@[simp] theorem dividedPower_one (x : A) : dividedPower q x 1 = x := by
  simp [dividedPower, symFact]

section Root

variable (hp : p.Prime) (hq : ∑ i ∈ range p, ((q : R) ^ 2) ^ i = 0)
include hp hq

/-- The divided powers vanish from `p` on. -/
theorem dividedPower_eq_zero {n : ℕ} (hn : p ≤ n) (x : A) : dividedPower q x n = 0 := by
  simp [dividedPower, symFact_eq_zero hp.pos hq hn]

/-- `[n]!` times the `n`-th divided power is the `n`-th power. -/
theorem symFact_smul_dividedPower {n : ℕ} (hn : n < p) (x : A) :
    symFact q n • dividedPower q x n = x ^ n := by
  rw [dividedPower, smul_smul, Ring.mul_inverse_cancel _ (isUnit_symFact hp hq hn), one_smul]

/-- `x x^(n) = [n + 1] x^(n + 1)` if `x ^ p = 0`. -/
theorem mul_dividedPower {x : A} (hx : x ^ p = 0) (n : ℕ) :
    x * dividedPower q x n = symInt q (n + 1) • dividedPower q x (n + 1) := by
  rcases Nat.lt_or_ge (n + 1) p with hn | hn
  · rw [dividedPower, dividedPower, mul_smul_comm, ← pow_succ', smul_smul, symFact_succ,
      Ring.mul_inverse_rev]
    congr 1
    rw [← mul_assoc, Ring.mul_inverse_cancel _
      (isUnit_symInt hp hq (Nat.not_dvd_of_pos_of_lt n.succ_pos hn)), one_mul]
  · rw [dividedPower_eq_zero hp hq hn, smul_zero, dividedPower, mul_smul_comm, ← pow_succ',
      pow_eq_zero_of_le hn hx, smul_zero]

/-- Divided powers multiply by any number `c` with `c [a]! [b]! = [a + b]!`. -/
theorem dividedPower_mul {x : A} (hx : x ^ p = 0) {a b : ℕ} {c : R}
    (hc : c * symFact q a * symFact q b = symFact q (a + b)) :
    dividedPower q x a * dividedPower q x b = c • dividedPower q x (a + b) := by
  rcases Nat.lt_or_ge (a + b) p with hab | hab
  · simp only [dividedPower, smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add]
    congr 1
    linear_combination (norm := skip)
      (Ring.inverse (symFact q a) * Ring.inverse (symFact q b) *
          Ring.inverse (symFact q (a + b))) * hc.symm +
        (-(Ring.inverse (symFact q a) * Ring.inverse (symFact q b))) *
          Ring.mul_inverse_cancel _ (isUnit_symFact hp hq hab) +
        (c * Ring.inverse (symFact q (a + b)) * Ring.inverse (symFact q b) * symFact q b) *
          Ring.mul_inverse_cancel _ (isUnit_symFact hp hq (by omega : a < p)) +
        (c * Ring.inverse (symFact q (a + b))) *
          Ring.mul_inverse_cancel _ (isUnit_symFact hp hq (by omega : b < p))
    ring
  · rw [dividedPower_eq_zero hp hq hab, smul_zero]
    simp only [dividedPower, smul_mul_assoc, mul_smul_comm, ← pow_add,
      pow_eq_zero_of_le hab hx, smul_zero]

omit hp hq in
/-- The product of two divided powers of total degree at least `p` is zero. -/
theorem dividedPower_mul_eq_zero {x : A} (hx : x ^ p = 0) {a b : ℕ} (hab : p ≤ a + b) :
    dividedPower q x a * dividedPower q x b = 0 := by
  simp only [dividedPower, smul_mul_assoc, mul_smul_comm, ← pow_add,
    pow_eq_zero_of_le hab hx, smul_zero]

end Root

section Twisted

variable {x y : A}

/-- If `y x = q⁻² x y` then `y` passes the `n`-th divided power of `x` at the cost `q^(-2 n)`. -/
theorem mul_dividedPower_comm (h : y * x = ((q⁻¹ ^ 2 : Rˣ) : R) • (x * y)) (n : ℕ) :
    y * dividedPower q x n = ((q⁻¹ ^ 2 : Rˣ) : R) ^ n • (dividedPower q x n * y) := by
  suffices H : y * x ^ n = ((q⁻¹ ^ 2 : Rˣ) : R) ^ n • (x ^ n * y) by
    rw [dividedPower, mul_smul_comm, H, smul_mul_assoc, smul_comm]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ x, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, h, mul_smul_comm, smul_smul,
      ← mul_assoc, ← pow_succ]

/-- The twisted convolution of the divided powers of `x` and of `y`. -/
noncomputable def convolution (q : Rˣ) (x y : A) (n : ℕ) : A :=
  ∑ ij ∈ antidiagonal n, ((q ^ (-((ij.1 : ℤ) * ij.2)) : Rˣ) : R) •
    (dividedPower q x ij.1 * dividedPower q y ij.2)

variable (hp : p.Prime) (hq : ∑ i ∈ range p, ((q : R) ^ 2) ^ i = 0)
include hp hq

/-- `(x + y) S n = [n + 1] S (n + 1)` for the twisted convolution `S`. -/
theorem add_mul_convolution (hx : x ^ p = 0) (hy : y ^ p = 0)
    (h : y * x = ((q⁻¹ ^ 2 : Rˣ) : R) • (x * y)) (n : ℕ) :
    (x + y) * convolution q x y n = symInt q (n + 1) • convolution q x y (n + 1) := by
  set c : ℕ → ℕ → R := fun i j => ((q ^ (-((i : ℤ) * j)) : Rˣ) : R)
  set X := dividedPower q x
  set Y := dividedPower q y
  have hx' : ∀ i j : ℕ, x * (c i j • (X i * Y j)) =
      (c (i + 1) j * ((q ^ (j : ℤ) : Rˣ) : R) * symInt q (i + 1)) • (X (i + 1) * Y j) := by
    intro i j
    rw [mul_smul_comm, ← mul_assoc, mul_dividedPower hp hq hx, smul_mul_assoc, smul_smul]
    congr 2
    simp only [c, ← Units.val_mul, ← zpow_add]
    congr 2
    push_cast
    ring
  have hy' : ∀ i j : ℕ, y * (c i j • (X i * Y j)) =
      (c i (j + 1) * ((q ^ (-(i : ℤ)) : Rˣ) : R) * symInt q (j + 1)) • (X i * Y (j + 1)) := by
    intro i j
    rw [mul_smul_comm, ← mul_assoc, mul_dividedPower_comm h, smul_mul_assoc, mul_assoc,
      mul_dividedPower hp hq hy, mul_smul_comm, smul_smul, smul_smul, ← Units.val_pow_eq_pow_val]
    congr 1
    congr 1
    simp only [c, ← Units.val_mul]
    congr 1
    rw [← pow_mul, inv_pow, ← zpow_natCast, ← zpow_neg, ← zpow_add, ← zpow_add]
    congr 1
    push_cast
    ring
  have hsplit : ∀ ij ∈ antidiagonal (n + 1), symInt q (n + 1) • (c ij.1 ij.2 • (X ij.1 * Y ij.2)) =
      (c ij.1 ij.2 * ((q ^ (ij.2 : ℤ) : Rˣ) : R) * symInt q ij.1) • (X ij.1 * Y ij.2) +
      (c ij.1 ij.2 * ((q ^ (-(ij.1 : ℤ)) : Rˣ) : R) * symInt q ij.2) • (X ij.1 * Y ij.2) := by
    intro ij hij
    rw [smul_smul, ← add_smul, ← mem_antidiagonal.1 hij, symInt_add]
    congr 1
    ring
  simp only [convolution, smul_sum]
  rw [sum_congr rfl hsplit, sum_add_distrib, add_mul, mul_sum, mul_sum]
  conv_rhs =>
    congr
    · rw [Finset.Nat.sum_antidiagonal_succ]
    · rw [Finset.Nat.sum_antidiagonal_succ']
  simp only [symInt_zero, mul_zero, zero_smul, zero_add]
  exact congrArg₂ (· + ·) (sum_congr rfl fun ij _ => hx' ij.1 ij.2)
    (sum_congr rfl fun ij _ => hy' ij.1 ij.2)

/-- `(x + y) ^ n = [n]! S n`. -/
theorem add_pow_eq_symFact_smul (hx : x ^ p = 0) (hy : y ^ p = 0)
    (h : y * x = ((q⁻¹ ^ 2 : Rˣ) : R) • (x * y)) (n : ℕ) :
    (x + y) ^ n = symFact q n • convolution q x y n := by
  induction n with
  | zero => simp [convolution]
  | succ n ih =>
    rw [pow_succ', ih, mul_smul_comm, add_mul_convolution hp hq hx hy h, smul_smul,
      ← symFact_succ]

/-- `(x + y) ^ p = 0`. -/
theorem add_pow_eq_zero (hx : x ^ p = 0) (hy : y ^ p = 0)
    (h : y * x = ((q⁻¹ ^ 2 : Rˣ) : R) • (x * y)) : (x + y) ^ p = 0 := by
  rw [add_pow_eq_symFact_smul hp hq hx hy h, symFact_eq_zero hp.pos hq le_rfl, zero_smul]

/-- The divided powers of `x + y` are the twisted convolution of those of `x` and of `y`. -/
theorem dividedPower_add (hx : x ^ p = 0) (hy : y ^ p = 0)
    (h : y * x = ((q⁻¹ ^ 2 : Rˣ) : R) • (x * y)) {n : ℕ} (hn : n < p) :
    dividedPower q (x + y) n = convolution q x y n := by
  rw [dividedPower, add_pow_eq_symFact_smul hp hq hx hy h, smul_smul,
    Ring.inverse_mul_cancel _ (isUnit_symFact hp hq hn), one_smul]

end Twisted

section Universal

open Polynomial

/-- The divided powers of the root form a basis of `R[X] / (X ^ p)`. -/
theorem exists_basis_dividedPower [Nontrivial R] (hp : p.Prime)
    (hq : ∑ i ∈ range p, ((q : R) ^ 2) ^ i = 0) :
    ∃ b : Module.Basis (Fin p) R (AdjoinRoot (X ^ p : R[X])),
      ∀ i, b i = dividedPower q (AdjoinRoot.root (X ^ p : R[X])) i := by
  set pb := AdjoinRoot.powerBasis' (monic_X_pow (R := R) p)
  have hdim : pb.dim = p := (natDegree_X_pow p)
  refine ⟨(pb.basis.reindex (finCongr hdim)).unitsSMul
    fun i => (isUnit_symFact hp hq i.isLt).unit⁻¹, fun i => ?_⟩
  rw [Module.Basis.unitsSMul_apply, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow,
    Units.smul_def, dividedPower, AdjoinRoot.powerBasis'_gen]
  congr 1
  exact (Ring.inverse_unit _).symm.trans
    (congrArg Ring.inverse (IsUnit.unit_spec _))

end Universal

end NilHecke.SmallPlus
