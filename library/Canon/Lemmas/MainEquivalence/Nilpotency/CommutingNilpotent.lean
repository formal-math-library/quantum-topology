import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.Nilpotent.Lemmas

/-!
# Diagonal matrices that commute with a nilpotent matrix

The sum of a diagonal matrix and a nilpotent matrix that commutes with it has the entries of the
diagonal matrix as eigenvalues, and its eigenvectors are eigenvectors of the diagonal matrix.

## Main results

* `Matrix.eq_of_add_mulVec_eq_smul`: eigenvectors of the sum.
* `Matrix.commute_diagonal_iff`: commuting with a diagonal matrix, entry by entry.
-/

namespace Matrix

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n] {d : n → K} {N : Matrix n n K}

/-- The eigenvectors of the sum of a diagonal and a commuting nilpotent matrix. -/
theorem eq_of_add_mulVec_eq_smul (hN : IsNilpotent N) (hd : Commute (diagonal d) N) {μ : K}
    {x : n → K} (hx : (diagonal d + N) *ᵥ x = μ • x) {i : n} (hi : x i ≠ 0) : d i = μ := by
  obtain ⟨m, hm⟩ := hN
  let A := diagonal d - μ • (1 : Matrix n n K)
  have hA : A = diagonal fun i ↦ d i - μ := by
    ext a b
    by_cases h : a = b
    · subst h; simp [A]
    · simp [A, h]
  have hAN : Commute A N := hd.sub_left ((Commute.one_left N).smul_left μ)
  have h1 : N *ᵥ x = -(A *ᵥ x) := by
    have : (diagonal d) *ᵥ x + N *ᵥ x = μ • x := by rw [← add_mulVec, hx]
    rw [sub_mulVec, smul_mulVec, one_mulVec, ← this]
    abel
  have h2 (j : ℕ) : N ^ j *ᵥ x = (-1 : K) ^ j • (A ^ j *ᵥ x) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, ← mulVec_mulVec, h1, mulVec_neg, mulVec_mulVec, ← (hAN.pow_right j).eq,
        ← mulVec_mulVec, ih, mulVec_smul, mulVec_mulVec, ← pow_succ', pow_succ (-1 : K)]
      simp
  have h3 := congrFun (h2 m) i
  rw [hm, hA, diagonal_pow] at h3
  simp only [zero_mulVec, Pi.zero_apply, Pi.smul_apply, mulVec_diagonal, Pi.pow_apply,
    smul_eq_mul, zero_eq_mul] at h3
  have h4 : (d i - μ) ^ m = 0 :=
    (mul_eq_zero.1 (h3.resolve_left (by simp))).resolve_right hi
  exact sub_eq_zero.1 (IsReduced.eq_zero _ ⟨m, h4⟩)

/-- A matrix that commutes with a nilpotent one is orthogonal to it. -/
theorem trace_mul_eq_zero_of_isNilpotent (hN : IsNilpotent N) {A : Matrix n n K}
    (h : Commute A N) : (A * N).trace = 0 :=
  (isNilpotent_trace_of_isNilpotent (h.isNilpotent_mul_left hN)).eq_zero

/-- Commuting with a diagonal matrix, entry by entry. -/
theorem commute_diagonal_iff :
    Commute (diagonal d) N ↔ ∀ i j, d i ≠ d j → N i j = 0 := by
  refine ⟨fun h i j hij ↦ ?_, fun h ↦ Matrix.ext fun i j ↦ ?_⟩
  · have h' := congrFun₂ h.eq i j
    rw [diagonal_mul, mul_diagonal, mul_comm, ← sub_eq_zero, ← mul_sub] at h'
    exact (mul_eq_zero.1 h').resolve_right (sub_ne_zero.2 hij)
  · rw [diagonal_mul, mul_diagonal, mul_comm]
    by_cases hij : d i = d j
    · rw [hij]
    · rw [h i j hij, zero_mul, zero_mul]

end Matrix
