/-
Algebras with a grading, graded commutativity and a differential, and matrices over them.
-/
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Module

/-!
# Matrices of forms

A graded differential on an `ℝ`-algebra consists of pieces, a differential of degree one with
square zero and the graded Leibniz rule, such that elements commute up to the sign of their
degrees.  It extends coefficientwise to polynomials and to matrices, where the trace of a product
is cyclic up to the same sign.

* `HodgeRiemann.GradedDifferential`: the structure.
* `HodgeRiemann.GradedDifferential.polynomial`: the extension to polynomials.
* `HodgeRiemann.GradedDifferential.matD`: the extension to matrices.
-/

open Matrix

noncomputable section

namespace HodgeRiemann

/-- A grading with a differential of an algebra that commutes up to sign. -/
structure GradedDifferential (Ω : Type*) [Ring Ω] [Algebra ℝ Ω] where
  /-- The pieces. -/
  gr : ℕ → Submodule ℝ Ω
  /-- The differential. -/
  d : Ω →ₗ[ℝ] Ω
  one_mem : (1 : Ω) ∈ gr 0
  mul_mem : ∀ {k l : ℕ} {a b : Ω}, a ∈ gr k → b ∈ gr l → a * b ∈ gr (k + l)
  d_mem : ∀ {k : ℕ} {a : Ω}, a ∈ gr k → d a ∈ gr (k + 1)
  leibniz : ∀ {k : ℕ} {a : Ω}, a ∈ gr k → ∀ b,
    d (a * b) = d a * b + (-1 : ℝ) ^ k • (a * d b)
  d_d : ∀ a, d (d a) = 0
  comm : ∀ {k l : ℕ} {a b : Ω}, a ∈ gr k → b ∈ gr l → a * b = (-1 : ℝ) ^ (k * l) • (b * a)

namespace GradedDifferential

variable {Ω : Type*} [Ring Ω] [Algebra ℝ Ω] (G : GradedDifferential Ω)

theorem d_one : G.d 1 = 0 := by
  simpa using G.leibniz G.one_mem 1

/-! ### Polynomials -/

/-- The differential of the coefficients. -/
def polyD : Polynomial Ω →ₗ[ℝ] Polynomial Ω :=
  Polynomial.lsum fun m => (Polynomial.monomial m).restrictScalars ℝ ∘ₗ G.d

theorem coeff_polyD (f : Polynomial Ω) (m : ℕ) : (G.polyD f).coeff m = G.d (f.coeff m) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, Polynomial.coeff_add, hp, hq, Polynomial.coeff_add, map_add]
  | monomial n a =>
    rw [polyD, Polynomial.lsum_apply, Polynomial.sum_monomial_index _ _ (by simp)]
    simp [Polynomial.coeff_monomial, apply_ite G.d]

/-- The extension to polynomials. -/
def polynomial : GradedDifferential (Polynomial Ω) where
  gr k :=
    { carrier := {f | ∀ m, f.coeff m ∈ G.gr k}
      add_mem' := fun hf hg m => by
        rw [Polynomial.coeff_add]
        exact add_mem (hf m) (hg m)
      zero_mem' := fun m => by simp
      smul_mem' := fun r f hf m => by
        rw [Polynomial.coeff_smul]
        exact Submodule.smul_mem _ r (hf m) }
  d := G.polyD
  one_mem m := by
    rw [Polynomial.coeff_one]
    split_ifs
    exacts [G.one_mem, zero_mem _]
  mul_mem ha hb m := by
    rw [Polynomial.coeff_mul]
    exact Submodule.sum_mem _ fun p _ => G.mul_mem (ha p.1) (hb p.2)
  d_mem ha m := by
    rw [G.coeff_polyD]
    exact G.d_mem (ha m)
  leibniz {k} a ha b := by
    ext m
    simp only [G.coeff_polyD, Polynomial.coeff_mul, map_sum, Polynomial.coeff_add,
      Polynomial.coeff_smul, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => G.leibniz (ha p.1) _
  d_d a := by
    ext m
    rw [G.coeff_polyD, G.coeff_polyD, G.d_d, Polynomial.coeff_zero]
  comm {k l} a b ha hb := by
    ext m
    rw [Polynomial.coeff_smul, Polynomial.coeff_mul, Polynomial.coeff_mul, Finset.smul_sum,
      ← Finset.Nat.sum_antidiagonal_swap]
    exact Finset.sum_congr rfl fun p _ => G.comm (ha p.2) (hb p.1)

theorem C_mem_polynomial {k : ℕ} {a : Ω} (ha : a ∈ G.gr k) :
    Polynomial.C a ∈ G.polynomial.gr k := fun m => by
  rw [Polynomial.coeff_C]
  split_ifs
  exacts [ha, zero_mem _]

theorem X_mem_polynomial : (Polynomial.X : Polynomial Ω) ∈ G.polynomial.gr 0 := fun m => by
  rw [Polynomial.coeff_X]
  split_ifs
  exacts [G.one_mem, zero_mem _]

theorem polynomial_d_C (a : Ω) : G.polynomial.d (Polynomial.C a) = Polynomial.C (G.d a) := by
  ext m
  rw [show G.polynomial.d (Polynomial.C a) = G.polyD (Polynomial.C a) from rfl, G.coeff_polyD,
    Polynomial.coeff_C, Polynomial.coeff_C]
  split_ifs
  exacts [rfl, map_zero _]

theorem polynomial_d_X : G.polynomial.d Polynomial.X = 0 := by
  ext m
  rw [show G.polynomial.d Polynomial.X = G.polyD Polynomial.X from rfl, G.coeff_polyD,
    Polynomial.coeff_X, Polynomial.coeff_zero]
  split_ifs
  exacts [G.d_one, map_zero _]

/-! ### Matrices -/

variable {n m l : Type*} [Fintype n] [Fintype m]

/-- The matrices with entries of degree `k`. -/
def IsMatHom (k : ℕ) (M : Matrix n m Ω) : Prop :=
  ∀ i j, M i j ∈ G.gr k

/-- The differential of the entries. -/
def matD (M : Matrix n m Ω) : Matrix n m Ω :=
  M.map G.d

variable {G}

omit [Fintype n] in
theorem IsMatHom.mul {k k' : ℕ} {M : Matrix n m Ω} {N : Matrix m l Ω} (hM : G.IsMatHom k M)
    (hN : G.IsMatHom k' N) : G.IsMatHom (k + k') (M * N) := fun i j => by
  rw [Matrix.mul_apply]
  exact Submodule.sum_mem _ fun a _ => G.mul_mem (hM i a) (hN a j)

omit [Fintype n] [Fintype m] in
theorem IsMatHom.add {k : ℕ} {M N : Matrix n m Ω} (hM : G.IsMatHom k M) (hN : G.IsMatHom k N) :
    G.IsMatHom k (M + N) := fun i j => add_mem (hM i j) (hN i j)

omit [Fintype n] [Fintype m] in
theorem IsMatHom.matD {k : ℕ} {M : Matrix n m Ω} (hM : G.IsMatHom k M) :
    G.IsMatHom (k + 1) (G.matD M) := fun i j => G.d_mem (hM i j)

omit [Fintype n] in
theorem isMatHom_one [DecidableEq n] : G.IsMatHom 0 (1 : Matrix n n Ω) := fun i j => by
  rw [Matrix.one_apply]
  split_ifs
  exacts [G.one_mem, zero_mem _]

theorem IsMatHom.pow [DecidableEq n] {k : ℕ} {M : Matrix n n Ω} (hM : G.IsMatHom k M) :
    ∀ e : ℕ, G.IsMatHom (k * e) (M ^ e)
  | 0 => by simpa using isMatHom_one
  | e + 1 => by
    rw [pow_succ, Nat.mul_succ]
    exact (IsMatHom.pow hM e).mul hM

omit [Fintype n] in
/-- The Leibniz rule for products of matrices. -/
theorem IsMatHom.matD_mul {k : ℕ} {M : Matrix n m Ω} (hM : G.IsMatHom k M) (N : Matrix m l Ω) :
    G.matD (M * N) = G.matD M * N + (-1 : ℝ) ^ k • (M * G.matD N) := by
  refine Matrix.ext fun i j => ?_
  simp only [GradedDifferential.matD, Matrix.map_apply, Matrix.mul_apply, map_sum, Matrix.add_apply,
    Matrix.smul_apply, Finset.smul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => G.leibniz (hM i a) _

omit [Fintype n] [Fintype m] in
theorem matD_matD (M : Matrix n m Ω) : G.matD (G.matD M) = 0 :=
  Matrix.ext fun _ _ => G.d_d _

omit [Fintype n] [Fintype m] in
theorem matD_add (M N : Matrix n m Ω) : G.matD (M + N) = G.matD M + G.matD N :=
  Matrix.ext fun _ _ => map_add G.d _ _

omit [Fintype n] [Fintype m] in
theorem matD_zero : G.matD (0 : Matrix n m Ω) = 0 :=
  Matrix.ext fun _ _ => map_zero G.d

omit [Fintype n] in
theorem matD_one [DecidableEq n] : G.matD (1 : Matrix n n Ω) = 0 := by
  refine Matrix.ext fun i j => ?_
  rw [GradedDifferential.matD, Matrix.map_apply, Matrix.one_apply]
  split_ifs
  exacts [G.d_one, map_zero _]

theorem d_trace (M : Matrix n n Ω) : G.d M.trace = (G.matD M).trace := by
  simp [Matrix.trace, GradedDifferential.matD]

/-- The trace of a product of two matrices is cyclic up to the sign of their degrees. -/
theorem IsMatHom.trace_mul_comm {k k' : ℕ} {M : Matrix n m Ω} {N : Matrix m n Ω}
    (hM : G.IsMatHom k M) (hN : G.IsMatHom k' N) :
    (M * N).trace = (-1 : ℝ) ^ (k * k') • (N * M).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => G.comm (hM i a) (hN a i)

/-- If the differential of an even matrix is a commutator with a matrix, so is that of its
powers. -/
theorem IsMatHom.matD_pow [DecidableEq n] {k : ℕ} {Y B : Matrix n n Ω}
    (hY : G.IsMatHom (2 * k) Y) (h : G.matD Y = Y * B - B * Y) :
    ∀ e : ℕ, G.matD (Y ^ e) = Y ^ e * B - B * Y ^ e
  | 0 => by simp [matD_one]
  | e + 1 => by
    rw [pow_succ', hY.matD_mul, h, IsMatHom.matD_pow hY h e, pow_mul, neg_one_sq, one_pow,
      one_smul, sub_mul, mul_sub, mul_assoc, mul_assoc, ← mul_assoc Y B, ← mul_assoc Y (Y ^ e) B]
    abel

end GradedDifferential

end HodgeRiemann
