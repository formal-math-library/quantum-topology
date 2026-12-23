/-
The partial trace over the second factor of a matrix on a product of index sets.
-/
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.Abel

/-!
# Partial traces over the second factor

For a matrix `A` with rows and columns indexed by `m × n`, over a commutative ring, the partial
trace `Matrix.traceSnd A` is the matrix indexed by `m` with entries `∑ j, A (a, j) (a', j)`.

* `Matrix.trace_traceSnd`: its trace is the trace of `A`.
* `Matrix.traceSnd_kronecker_mul`, `Matrix.traceSnd_mul_kronecker_one`: matrices acting on the
  first factor come out of the partial trace.
* `Matrix.traceSnd_one_kronecker_mul`: the partial trace is cyclic for matrices acting on the
  second factor.
* `Matrix.mul_traceSnd_eq_of_commute_add`, `Matrix.mul_traceSnd_eq_of_commute_add_one`: if `A`
  commutes with `F ⊗ K' + 1 ⊗ G`, where `K'` is invertible, or with `H ⊗ 1 + 1 ⊗ G`, where `G`
  commutes with `K'`, then the partial trace of `(1 ⊗ K') A` commutes with `F`, with `H`.
* `Matrix.eq_smul_one_of_commute`: over a domain, a matrix that commutes with a diagonal matrix
  with distinct entries and with a matrix whose entries just above the diagonal are not zero is
  a multiple of the identity.
-/

namespace Matrix

open Kronecker

variable {R : Type*} [CommRing R] {m n : Type*} [Fintype n]

/-- The partial trace over the second factor of a matrix on a product of index sets. -/
def traceSnd (A : Matrix (m × n) (m × n) R) : Matrix m m R :=
  Matrix.of fun a a' => ∑ j, A (a, j) (a', j)

/-- The entry of the partial trace of `A` at `(a, a')` is the sum of the entries of `A` at `((a, j),
(a', j))` over all `j`. -/
theorem traceSnd_apply (A : Matrix (m × n) (m × n) R) (a a' : m) :
    traceSnd A a a' = ∑ j, A (a, j) (a', j) :=
  rfl

/-- The partial trace is additive. -/
theorem traceSnd_add (A B : Matrix (m × n) (m × n) R) :
    traceSnd (A + B) = traceSnd A + traceSnd B := by
  ext a a'
  simp [traceSnd_apply, Finset.sum_add_distrib]

/-- The partial trace of a difference. -/
theorem traceSnd_sub (A B : Matrix (m × n) (m × n) R) :
    traceSnd (A - B) = traceSnd A - traceSnd B := by
  ext a a'
  simp [traceSnd_apply, Finset.sum_sub_distrib]

/-- The trace of the partial trace is the trace. -/
theorem trace_traceSnd [Fintype m] (A : Matrix (m × n) (m × n) R) :
    Matrix.trace (traceSnd A) = Matrix.trace A := by
  simp [Matrix.trace, traceSnd_apply, Fintype.sum_prod_type]

/-- A Kronecker factor on the left comes out of the partial trace through its first
component. -/
theorem traceSnd_kronecker_mul [Fintype m] [DecidableEq m] (X : Matrix m m R) (Y : Matrix n n R)
    (A : Matrix (m × n) (m × n) R) :
    traceSnd ((X ⊗ₖ Y) * A) = X * traceSnd (((1 : Matrix m m R) ⊗ₖ Y) * A) := by
  ext a a'
  simp only [traceSnd_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    Finset.mul_sum, Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun j' _ => ?_
  ring

/-- A matrix acting on the first factor on the right comes out of the partial trace. -/
theorem traceSnd_mul_kronecker_one [Fintype m] [DecidableEq n] (A : Matrix (m × n) (m × n) R)
    (X : Matrix m m R) :
    traceSnd (A * (X ⊗ₖ (1 : Matrix n n R))) = traceSnd A * X := by
  ext a a'
  simp only [traceSnd_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_mul]
  rw [Finset.sum_comm]

/-- The partial trace is cyclic for matrices acting on the second factor. -/
theorem traceSnd_one_kronecker_mul [Fintype m] [DecidableEq m] (Y : Matrix n n R)
    (A : Matrix (m × n) (m × n) R) :
    traceSnd (((1 : Matrix m m R) ⊗ₖ Y) * A) = traceSnd (A * ((1 : Matrix m m R) ⊗ₖ Y)) := by
  ext a a'
  simp only [traceSnd_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
  ring

/-- If `A` commutes with `F ⊗ K' + 1 ⊗ G`, where `K'` is inverse to `K`, then the partial trace
of `(1 ⊗ K') A` commutes with `F`. -/
theorem mul_traceSnd_eq_of_commute_add [Fintype m] [DecidableEq m] [DecidableEq n]
    (A : Matrix (m × n) (m × n) R) (F : Matrix m m R)
    (K K' G : Matrix n n R) (hK : K * K' = 1) (hK' : K' * K = 1)
    (hA : A * (F ⊗ₖ K' + (1 : Matrix m m R) ⊗ₖ G) = (F ⊗ₖ K' + (1 : Matrix m m R) ⊗ₖ G) * A) :
    F * traceSnd (((1 : Matrix m m R) ⊗ₖ K') * A) =
      traceSnd (((1 : Matrix m m R) ⊗ₖ K') * A) * F := by
  have e1 : A * (F ⊗ₖ (1 : Matrix n n R)) =
      ((F ⊗ₖ K' + (1 : Matrix m m R) ⊗ₖ G) * A - A * ((1 : Matrix m m R) ⊗ₖ G)) *
        ((1 : Matrix m m R) ⊗ₖ K) := by
    rw [← hA, mul_add, add_sub_cancel_right, mul_assoc, ← Matrix.mul_kronecker_mul, mul_one, hK']
  have e2 : ((1 : Matrix m m R) ⊗ₖ K) * (((1 : Matrix m m R) ⊗ₖ K') *
      ((F ⊗ₖ K' + (1 : Matrix m m R) ⊗ₖ G) * A - A * ((1 : Matrix m m R) ⊗ₖ G))) =
      (F ⊗ₖ K' + (1 : Matrix m m R) ⊗ₖ G) * A - A * ((1 : Matrix m m R) ⊗ₖ G) := by
    rw [← mul_assoc, ← Matrix.mul_kronecker_mul, mul_one, hK, Matrix.one_kronecker_one, one_mul]
  rw [← traceSnd_kronecker_mul, ← traceSnd_mul_kronecker_one, mul_assoc, e1, ← mul_assoc,
    ← traceSnd_one_kronecker_mul, e2, traceSnd_sub, add_mul, traceSnd_add,
    ← traceSnd_one_kronecker_mul G A]
  abel

/-- If `A` commutes with `H ⊗ 1 + 1 ⊗ G`, where `G` commutes with `K'`, then the partial trace
of `(1 ⊗ K') A` commutes with `H`. -/
theorem mul_traceSnd_eq_of_commute_add_one [Fintype m] [DecidableEq m] [DecidableEq n]
    (A : Matrix (m × n) (m × n) R) (H : Matrix m m R)
    (K' G : Matrix n n R) (hG : G * K' = K' * G)
    (hA : A * (H ⊗ₖ (1 : Matrix n n R) + (1 : Matrix m m R) ⊗ₖ G) =
      (H ⊗ₖ (1 : Matrix n n R) + (1 : Matrix m m R) ⊗ₖ G) * A) :
    H * traceSnd (((1 : Matrix m m R) ⊗ₖ K') * A) =
      traceSnd (((1 : Matrix m m R) ⊗ₖ K') * A) * H := by
  have e1 : (H ⊗ₖ K') * A = ((1 : Matrix m m R) ⊗ₖ K') *
      ((H ⊗ₖ (1 : Matrix n n R) + (1 : Matrix m m R) ⊗ₖ G) * A) -
        ((1 : Matrix m m R) ⊗ₖ (K' * G)) * A := by
    have h1 : ((1 : Matrix m m R) ⊗ₖ K') * (H ⊗ₖ (1 : Matrix n n R)) = H ⊗ₖ K' := by
      rw [← Matrix.mul_kronecker_mul, one_mul, mul_one]
    have h2 : ((1 : Matrix m m R) ⊗ₖ K') * ((1 : Matrix m m R) ⊗ₖ G) =
        (1 : Matrix m m R) ⊗ₖ (K' * G) := by
      rw [← Matrix.mul_kronecker_mul, one_mul]
    rw [← mul_assoc, mul_add, h1, h2, add_mul, add_sub_cancel_right]
  have e2 : ((1 : Matrix m m R) ⊗ₖ K') * A * (H ⊗ₖ (1 : Matrix n n R)) =
      ((1 : Matrix m m R) ⊗ₖ K') * ((H ⊗ₖ (1 : Matrix n n R) + (1 : Matrix m m R) ⊗ₖ G) * A) -
        ((1 : Matrix m m R) ⊗ₖ K') * A * ((1 : Matrix m m R) ⊗ₖ G) := by
    rw [← hA, mul_add, mul_add, ← mul_assoc, ← mul_assoc, add_sub_cancel_right]
  have e3 : traceSnd (((1 : Matrix m m R) ⊗ₖ K') * A * ((1 : Matrix m m R) ⊗ₖ G)) =
      traceSnd (((1 : Matrix m m R) ⊗ₖ (K' * G)) * A) := by
    rw [← traceSnd_one_kronecker_mul, ← mul_assoc, ← Matrix.mul_kronecker_mul, mul_one, hG]
  rw [← traceSnd_kronecker_mul, ← traceSnd_mul_kronecker_one, e1, e2, traceSnd_sub, traceSnd_sub,
    e3]

/-- Over a domain, a square matrix indexed by `Fin (d + 1)` that commutes with a diagonal matrix
with distinct entries and with a matrix whose entries just above the diagonal are not zero is a
multiple of the identity. -/
theorem eq_smul_one_of_commute [IsDomain R] {d : ℕ} (Z F : Matrix (Fin (d + 1)) (Fin (d + 1)) R)
    (h : Fin (d + 1) → R) (hh : Function.Injective h)
    (hF : ∀ a b : Fin (d + 1), (b : ℕ) = a + 1 → F a b ≠ 0)
    (hZH : diagonal h * Z = Z * diagonal h) (hZF : F * Z = Z * F) :
    Z = Z 0 0 • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) R) := by
  have hoff : ∀ a b, a ≠ b → Z a b = 0 := by
    intro a b hab
    have e := congrFun (congrFun hZH a) b
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at e
    have h1 : (h a - h b) * Z a b = 0 := by
      rw [sub_mul, e]
      ring
    rcases mul_eq_zero.1 h1 with h0 | h0
    · exact absurd (hh (sub_eq_zero.1 h0)) hab
    · exact h0
  have hdiag : ∀ (j : ℕ) (hj : j < d + 1), Z ⟨j, hj⟩ ⟨j, hj⟩ = Z 0 0 := by
    intro j
    induction j with
    | zero => exact fun _ => rfl
    | succ j ih =>
      intro hj
      have hj' : j < d + 1 := Nat.lt_of_succ_lt hj
      have e := congrFun (congrFun hZF ⟨j, hj'⟩) ⟨j + 1, hj⟩
      rw [Matrix.mul_apply, Matrix.mul_apply,
        Finset.sum_eq_single (⟨j + 1, hj⟩ : Fin (d + 1))
          (fun c _ hc => by rw [hoff c _ hc, mul_zero]) (fun hc => absurd (Finset.mem_univ _) hc),
        Finset.sum_eq_single (⟨j, hj'⟩ : Fin (d + 1))
          (fun c _ hc => by rw [hoff _ c (Ne.symm hc), zero_mul])
          (fun hc => absurd (Finset.mem_univ _) hc), mul_comm] at e
      rw [mul_right_cancel₀ (hF ⟨j, hj'⟩ ⟨j + 1, hj⟩ rfl) e, ih hj']
  ext a b
  by_cases hab : a = b
  · subst hab
    rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    exact hdiag a a.2
  · rw [hoff a b hab, Matrix.smul_apply, Matrix.one_apply_ne hab, smul_zero]

end Matrix
