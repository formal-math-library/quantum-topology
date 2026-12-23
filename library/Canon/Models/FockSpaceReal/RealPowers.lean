import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.Analysis.Complex.Basic

/-!
# Powers of real vectors in `Sym(V_ℂ)`

Polarisation: over `ℂ`, the powers of the real vectors span the symmetric algebra of the
complexification (`SymmetricAlgebra.span_realPow`).
-/

open scoped TensorProduct

noncomputable section

namespace SymmetricAlgebra

variable (V : Type) [AddCommGroup V] [Module ℝ V]

/-- The `n`-th power of a real vector `v`, in `Sym(V_ℂ)`. -/
def realPow (p : V × ℕ) : SymmetricAlgebra ℂ (ℂ ⊗[ℝ] V) :=
  SymmetricAlgebra.ι ℂ _ ((1 : ℂ) ⊗ₜ[ℝ] p.1) ^ p.2

variable {V}

theorem ι_one_tmul_add_smul (v w : V) (t : ℝ) :
    SymmetricAlgebra.ι ℂ (ℂ ⊗[ℝ] V) ((1 : ℂ) ⊗ₜ[ℝ] (v + t • w)) =
      SymmetricAlgebra.ι ℂ _ ((1 : ℂ) ⊗ₜ[ℝ] v) +
        (t : ℂ) • SymmetricAlgebra.ι ℂ _ ((1 : ℂ) ⊗ₜ[ℝ] w) := by
  rw [TensorProduct.tmul_add, map_add, ← map_smul, TensorProduct.tmul_smul,
    TensorProduct.smul_tmul', TensorProduct.smul_tmul', Complex.real_smul, smul_eq_mul]

/-- The product of a real vector with a power of a real vector is a combination of powers of real
vectors: the coefficient of `t` in `(v + t w)ⁿ⁺¹`. -/
theorem ι_mul_realPow_mem (w v : V) (n : ℕ) :
    SymmetricAlgebra.ι ℂ (ℂ ⊗[ℝ] V) ((1 : ℂ) ⊗ₜ[ℝ] w) * realPow V (v, n) ∈
      Submodule.span ℂ (Set.range (realPow V)) := by
  by_contra hx
  obtain ⟨φ, hφx, hφ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  have hP : ∀ p, φ (realPow V p) = 0 := fun p => by
    have : φ (realPow V p) ∈ (Submodule.span ℂ (Set.range (realPow V))).map φ :=
      Submodule.mem_map_of_mem (Submodule.subset_span ⟨p, rfl⟩)
    rw [hφ] at this
    exact this
  set a := SymmetricAlgebra.ι ℂ (ℂ ⊗[ℝ] V) ((1 : ℂ) ⊗ₜ[ℝ] v) with ha
  set b := SymmetricAlgebra.ι ℂ (ℂ ⊗[ℝ] V) ((1 : ℂ) ⊗ₜ[ℝ] w) with hb
  let q : Polynomial ℂ := ∑ m ∈ Finset.range (n + 1 + 1),
    Polynomial.C (φ (a ^ m * b ^ (n + 1 - m)) * ((n + 1).choose m : ℂ)) * Polynomial.X ^ (n + 1 - m)
  have hq : ∀ t : ℝ, q.eval (t : ℂ) = 0 := fun t => by
    have h1 : φ (SymmetricAlgebra.ι ℂ (ℂ ⊗[ℝ] V) ((1 : ℂ) ⊗ₜ[ℝ] (v + t • w)) ^ (n + 1)) = 0 :=
      hP (v + t • w, n + 1)
    rw [ι_one_tmul_add_smul, ← ha, ← hb, add_pow, map_sum] at h1
    rw [← h1, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have key : φ (a ^ m * ((t : ℂ) • b) ^ (n + 1 - m) * ((n + 1).choose m : ℕ)) =
        (t : ℂ) ^ (n + 1 - m) * (φ (a ^ m * b ^ (n + 1 - m)) * ((n + 1).choose m : ℂ)) := by
      rw [smul_pow, mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul, ← nsmul_eq_mul',
        map_nsmul, nsmul_eq_mul, mul_comm (((n + 1).choose m : ℕ) : ℂ)]
    rw [key, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      mul_comm]
  have hq0 : q = 0 := Polynomial.eq_zero_of_infinite_isRoot q
    ((Set.infinite_range_of_injective Complex.ofReal_injective).mono (by
      rintro _ ⟨t, rfl⟩
      exact hq t))
  have hc : q.coeff 1 = φ (a ^ n * b) * ((n + 1 : ℕ) : ℂ) := by
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single n]
    · rw [Polynomial.coeff_C_mul_X_pow, if_pos (by omega), Nat.add_sub_cancel_left, pow_one,
        Nat.choose_succ_self_right]
    · intro m hm hmn
      rw [Polynomial.coeff_C_mul_X_pow, if_neg]
      have := Finset.mem_range.1 hm
      omega
    · intro h
      exact absurd (Finset.mem_range.2 (by omega)) h
  rw [hq0, Polynomial.coeff_zero] at hc
  have hn : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)
  refine hφx ?_
  rw [realPow, ← ha, mul_comm]
  exact (mul_eq_zero.1 hc.symm).resolve_right hn

variable (V) in
/-- Powers of real vectors span `Sym(V_ℂ)` over `ℂ`. -/
theorem span_realPow : Submodule.span ℂ (Set.range (realPow V)) = ⊤ := by
  have key : ∀ a : SymmetricAlgebra ℂ (ℂ ⊗[ℝ] V), ∀ p ∈ Submodule.span ℂ (Set.range (realPow V)),
      a * p ∈ Submodule.span ℂ (Set.range (realPow V)) := by
    intro a
    induction a using SymmetricAlgebra.induction with
    | algebraMap r =>
      intro p hp
      rw [← Algebra.smul_def]
      exact Submodule.smul_mem _ _ hp
    | ι x =>
      intro p hp
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul z w =>
        have hz : (z ⊗ₜ[ℝ] w : ℂ ⊗[ℝ] V) = z • ((1 : ℂ) ⊗ₜ[ℝ] w) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [hz, map_smul, smul_mul_assoc]
        refine Submodule.smul_mem _ _ ?_
        induction hp using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨⟨v, n⟩, rfl⟩ := hx
          exact ι_mul_realPow_mem w v n
        | zero => simp
        | add x y _ _ hx hy =>
          rw [mul_add]
          exact Submodule.add_mem _ hx hy
        | smul c x _ hx =>
          rw [mul_smul_comm]
          exact Submodule.smul_mem _ _ hx
      | add x y hx hy =>
        rw [map_add, add_mul]
        exact Submodule.add_mem _ hx hy
    | mul a b ha hb =>
      intro p hp
      rw [mul_assoc]
      exact ha _ (hb _ hp)
    | add a b ha hb =>
      intro p hp
      rw [add_mul]
      exact Submodule.add_mem _ (ha _ hp) (hb _ hp)
  rw [eq_top_iff]
  intro a _
  have h1 : (1 : SymmetricAlgebra ℂ (ℂ ⊗[ℝ] V)) ∈ Submodule.span ℂ (Set.range (realPow V)) :=
    Submodule.subset_span ⟨(0, 0), by simp [realPow]⟩
  simpa using key a 1 h1

end SymmetricAlgebra
