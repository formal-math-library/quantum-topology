/-
The trace of an involutive matrix over a field of characteristic zero is an integer.
-/
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Traces of involutive matrices

If `M * M = 1` for a square matrix `M` over a field of characteristic zero, then `(1 + M) / 2`
is idempotent, its trace is the dimension of its range, and so the trace of `M` is an integer.
-/

namespace SquaredNorm

open Matrix

variable {k : Type*} [Field k] [CharZero k] {n : Type*} [Fintype n] [DecidableEq n]

omit [CharZero k] in
/-- The trace of an idempotent matrix over a field is a natural number. -/
theorem exists_nat_trace_of_isIdempotentElem (P : Matrix n n k) (h : IsIdempotentElem P) :
    ∃ r : ℕ, P.trace = r := by
  have h' : IsIdempotentElem (Matrix.toLin' P) := by
    unfold IsIdempotentElem at h ⊢
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, h]
  refine ⟨Module.finrank k (LinearMap.range (Matrix.toLin' P)), ?_⟩
  rw [← Matrix.trace_toLin'_eq, (LinearMap.IsIdempotentElem.isProj_range _ h').trace]

/-- The trace of an involutive matrix over a field of characteristic zero is an integer. -/
theorem exists_int_trace_of_mul_self_eq_one (M : Matrix n n k) (h : M * M = 1) :
    ∃ z : ℤ, M.trace = z := by
  have h2 : (2 : k) ≠ 0 := two_ne_zero
  have hP : IsIdempotentElem ((2⁻¹ : k) • (1 + M)) := by
    unfold IsIdempotentElem
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, add_mul, mul_add, mul_add, h]
    simp only [Matrix.one_mul, Matrix.mul_one]
    have : (1 : Matrix n n k) + M + (M + 1) = (2 : k) • (1 + M) := by
      rw [two_smul]; abel
    rw [this, smul_smul]
    congr 1
    field_simp
  obtain ⟨r, hr⟩ := exists_nat_trace_of_isIdempotentElem _ hP
  refine ⟨2 * r - Fintype.card n, ?_⟩
  rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one] at hr
  have : M.trace = 2 * (r : k) - Fintype.card n := by
    have h3 : (1 : k) * (Fintype.card n + M.trace) =
        2 * ((2⁻¹ : k) * (Fintype.card n + M.trace)) := by
      rw [← mul_assoc, mul_inv_cancel₀ h2]
    rw [smul_eq_mul] at hr
    rw [← hr, ← h3]
    ring
  rw [this]
  push_cast
  ring

end SquaredNorm
