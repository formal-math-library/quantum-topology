/-
The curvature of the idempotent of an orthonormal pair of columns.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.ChernWeil.GradedDifferential
import Mathlib.Algebra.Module.Rat
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# The idempotent of a real plane with a rotation

Two orthonormal columns `U` of degree zero, turned into each other by a matrix `J`, give the
idempotent `P = U Uᵀ`.  With the form `θ = ∑ᵢ U i 1 dU i 0` of degree one, the trace of the
`k`-th power of `J P dP dP` is `2 (-dθ)^k`.

* `HodgeRiemann.GradedDifferential.trace_pow_mul_rankOne`: the formula.
-/

open Matrix

noncomputable section

namespace HodgeRiemann.GradedDifferential

variable {Ω : Type*} [Ring Ω] [Algebra ℝ Ω] {G : GradedDifferential Ω}
  {n m : Type*} [Fintype n] [Fintype m] {U : Matrix n (Fin 2) Ω}

theorem eq_zero_of_add_self_eq_zero {a : Ω} (h : a + a = 0) : a = 0 := by
  have h2 : (2 : ℝ) • a = 0 := by rw [two_smul]; exact h
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

theorem mul_self_eq_zero_of_odd {k : ℕ} {a : Ω} (ha : a ∈ G.gr (2 * k + 1)) : a * a = 0 := by
  refine eq_zero_of_add_self_eq_zero ?_
  have h := G.comm ha ha
  rw [show (2 * k + 1) * (2 * k + 1) = 2 * (2 * k * k + 2 * k) + 1 by ring, pow_succ, pow_mul,
    neg_one_sq, one_pow, one_mul, neg_one_smul] at h
  exact eq_neg_iff_add_eq_zero.1 h

omit [Fintype n] [Fintype m] in
theorem IsMatHom.transpose {k : ℕ} {M : Matrix n m Ω} (hM : G.IsMatHom k M) :
    G.IsMatHom k Mᵀ := fun i j => hM j i

omit [Fintype n] [Fintype m] in
theorem matD_transpose (M : Matrix n m Ω) : G.matD Mᵀ = (G.matD M)ᵀ :=
  Matrix.transpose_map.symm

theorem transpose_mul_matD_apply (hU : G.IsMatHom 0 U) (hUU : Uᵀ * U = 1) (a b : Fin 2) :
    (Uᵀ * G.matD U) a b + (Uᵀ * G.matD U) b a = 0 := by
  have h := congrFun₂ (congrArg G.matD hUU) a b
  rw [hU.transpose.matD_mul, matD_one, pow_zero, one_smul, matD_transpose, Matrix.add_apply] at h
  refine Eq.trans ?_ h
  rw [add_comm ((Uᵀ * G.matD U) a b)]
  congr 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hc := G.comm (hU i b) (hU.matD i a)
  rwa [zero_mul, pow_zero, one_smul] at hc

theorem transpose_mul_matD (hU : G.IsMatHom 0 U) (hUU : Uᵀ * U = 1) :
    Uᵀ * G.matD U = !![0, -(Uᵀ * G.matD U) 1 0; (Uᵀ * G.matD U) 1 0, 0] := by
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b
  · exact eq_zero_of_add_self_eq_zero (transpose_mul_matD_apply hU hUU 0 0)
  · exact eq_neg_of_add_eq_zero_left (transpose_mul_matD_apply hU hUU 0 1)
  · rfl
  · exact eq_zero_of_add_self_eq_zero (transpose_mul_matD_apply hU hUU 1 1)

/-- The product of the matrix of the derivatives of the columns with itself vanishes. -/
theorem transpose_mul_matD_sq (hU : G.IsMatHom 0 U) (hUU : Uᵀ * U = 1) :
    Uᵀ * G.matD U * (Uᵀ * G.matD U) = 0 := by
  have hθ : (Uᵀ * G.matD U) 1 0 ∈ G.gr (2 * 0 + 1) := by
    simpa using (hU.transpose.mul hU.matD) 1 0
  rw [transpose_mul_matD hU hUU]
  generalize (Uᵀ * G.matD U) 1 0 = θ at hθ
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, mul_self_eq_zero_of_odd hθ]

theorem rankOne_curvature (hU : G.IsMatHom 0 U) (hUU : Uᵀ * U = 1) :
    U * Uᵀ * (G.matD (U * Uᵀ) * G.matD (U * Uᵀ)) = U * G.matD (Uᵀ * G.matD U) * Uᵀ := by
  have hU' := hU.transpose
  have hsum : Uᵀ * G.matD U + G.matD Uᵀ * U = 0 := by
    have h := congrArg G.matD hUU
    rw [hU'.matD_mul, matD_one, pow_zero, one_smul] at h
    rwa [add_comm]
  have hleft : Uᵀ * G.matD (U * Uᵀ) = Uᵀ * G.matD U * Uᵀ + G.matD Uᵀ := by
    rw [hU.matD_mul, pow_zero, one_smul, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      hUU, Matrix.one_mul]
  have hdα : G.matD (Uᵀ * G.matD U) = G.matD Uᵀ * G.matD U := by
    rw [hU'.matD_mul, matD_matD, Matrix.mul_zero, smul_zero, add_zero]
  have key : Uᵀ * G.matD (U * Uᵀ) * G.matD (U * Uᵀ) = G.matD (Uᵀ * G.matD U) * Uᵀ := by
    rw [hleft, hU.matD_mul, pow_zero, one_smul, hdα]
    calc (Uᵀ * G.matD U * Uᵀ + G.matD Uᵀ) * (G.matD U * Uᵀ + U * G.matD Uᵀ)
        = Uᵀ * G.matD U * (Uᵀ * G.matD U) * Uᵀ + G.matD Uᵀ * G.matD U * Uᵀ +
            ((Uᵀ * G.matD U) * (Uᵀ * U) + G.matD Uᵀ * U) * G.matD Uᵀ := by
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
      _ = G.matD Uᵀ * G.matD U * Uᵀ := by
          rw [transpose_mul_matD_sq hU hUU, hUU, Matrix.mul_one, hsum]
          simp
  rw [Matrix.mul_assoc U, ← Matrix.mul_assoc Uᵀ, key, ← Matrix.mul_assoc]

/-- **The curvature of a line**: the trace of a power of `J P dP dP`. -/
theorem trace_pow_mul_rankOne [DecidableEq n] (hU : G.IsMatHom 0 U) (hUU : Uᵀ * U = 1)
    {J : Matrix n n Ω} (hJU : J * U = U * (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) Ω)) (e : ℕ) :
    ((J * (U * Uᵀ * (G.matD (U * Uᵀ) * G.matD (U * Uᵀ)))) ^ (e + 1)).trace =
      2 • (-G.d ((Uᵀ * G.matD U) 1 0)) ^ (e + 1) := by
  set x := -G.d ((Uᵀ * G.matD U) 1 0) with hx
  have hdα : (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) Ω) * G.matD (Uᵀ * G.matD U) =
      Matrix.scalar (Fin 2) x := by
    rw [transpose_mul_matD hU hUU]
    refine Matrix.ext fun a b => ?_
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, GradedDifferential.matD, x]
  have hK : J * (U * Uᵀ * (G.matD (U * Uᵀ) * G.matD (U * Uᵀ))) =
      U * Matrix.scalar (Fin 2) x * Uᵀ := by
    rw [rankOne_curvature hU hUU, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hJU,
      Matrix.mul_assoc U (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) Ω), hdα]
  have hpow : ∀ q, (U * Matrix.scalar (Fin 2) x * Uᵀ) ^ (q + 1) =
      U * Matrix.scalar (Fin 2) (x ^ (q + 1)) * Uᵀ := fun q => by
    induction q with
    | zero => simp
    | succ q ih =>
      have hAB : ∀ A B : Matrix (Fin 2) (Fin 2) Ω, U * A * Uᵀ * (U * B * Uᵀ) = U * (A * B) * Uᵀ :=
        fun A B => by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Uᵀ U, hUU, Matrix.one_mul]
      rw [pow_succ, ih, hAB, ← map_mul, ← pow_succ]
  have hx2 : x ∈ G.gr 2 := by
    simpa [x] using G.d_mem ((hU.transpose.mul hU.matD) 1 0)
  have hxp : ∀ q, x ^ q ∈ G.gr (2 * q) := fun q => by
    induction q with
    | zero => simpa using G.one_mem
    | succ q ih => rw [pow_succ, Nat.mul_succ]; exact G.mul_mem ih hx2
  have hM : G.IsMatHom (2 * (e + 1)) (Matrix.scalar (Fin 2) (x ^ (e + 1))) := fun a b => by
    rw [Matrix.scalar_apply, Matrix.diagonal_apply]
    split_ifs
    exacts [hxp _, zero_mem _]
  rw [hK, hpow, Matrix.mul_assoc, hU.trace_mul_comm (hM.mul hU.transpose), zero_mul, pow_zero,
    one_smul, Matrix.mul_assoc, hUU, Matrix.mul_one]
  simp [Matrix.trace]

end HodgeRiemann.GradedDifferential
