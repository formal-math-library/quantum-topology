/-
The image of a product of rank-one perturbations of the identity, minus the identity.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.LinearCombination

/-!
# Products of rank-one perturbations of the identity

Let `M` be the product of the matrices `1 + s l • u l (f l)ᵀ`, in the order of the indices, with
units `s l`.  Then `M x - x = ∑ c l • u l`, where `c` is the unique solution of the triangular
system `(s k)⁻¹ c k - ∑_{l > k} (f k ⬝ u l) c l = f k ⬝ x`.

## Main results

* `Matrix.existsUnique_triangularSystem_eq`: the triangular system has one solution for every right
  side.
* `Matrix.exists_sum_smul_eq_rankOneProduct_sub`,
  `Matrix.mem_range_rankOneProduct_sub_one_iff`: the image of `M - 1`.
-/

open scoped Matrix

namespace Matrix

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The product of the matrices `1 + s l • u l (f l)ᵀ`, in the order of the indices. -/
def rankOneProduct {L : ℕ} (u f : Fin L → ι → R) (s : Fin L → Rˣ) : Matrix ι ι R :=
  (List.ofFn fun l => 1 + (s l : R) • vecMulVec (u l) (f l)).prod

/-- The left side of the triangular system of a product of rank-one perturbations. -/
def triangularSystem {L : ℕ} (u f : Fin L → ι → R) (s : Fin L → Rˣ) (c : Fin L → R)
    (k : Fin L) : R :=
  ↑(s k)⁻¹ * c k - ∑ l, if k < l then (f k ⬝ᵥ u l) * c l else 0

omit [DecidableEq ι] in
/-- The first equation. -/
theorem triangularSystem_zero {L : ℕ} (u f : Fin (L + 1) → ι → R) (s : Fin (L + 1) → Rˣ)
    (c : Fin (L + 1) → R) :
    triangularSystem u f s c 0 =
      ↑(s 0)⁻¹ * c 0 - ∑ l : Fin L, (f 0 ⬝ᵥ u l.succ) * c l.succ := by
  simp [triangularSystem, Fin.sum_univ_succ]

omit [DecidableEq ι] in
/-- The other equations are those of the other factors. -/
theorem triangularSystem_succ {L : ℕ} (u f : Fin (L + 1) → ι → R) (s : Fin (L + 1) → Rˣ)
    (c : Fin (L + 1) → R) (k : Fin L) :
    triangularSystem u f s c k.succ =
      triangularSystem (fun l => u l.succ) (fun l => f l.succ) (fun l => s l.succ)
        (fun l => c l.succ) k := by
  simp [triangularSystem, Fin.sum_univ_succ]

omit [DecidableEq ι] in
/-- The triangular system has exactly one solution for every right side. -/
theorem existsUnique_triangularSystem_eq {L : ℕ} (u f : Fin L → ι → R) (s : Fin L → Rˣ)
    (q : Fin L → R) : ∃! c : Fin L → R, ∀ k, triangularSystem u f s c k = q k := by
  induction L with
  | zero => exact ⟨0, fun k => k.elim0, fun c _ => funext fun k => k.elim0⟩
  | succ L ih =>
    obtain ⟨c', hc', huniq⟩ := ih (fun l => u l.succ) (fun l => f l.succ) (fun l => s l.succ)
      (fun l => q l.succ)
    refine ⟨Fin.cons ((s 0 : R) * (q 0 + ∑ l : Fin L, (f 0 ⬝ᵥ u l.succ) * c' l)) c', ?_, ?_⟩
    · refine Fin.cases ?_ fun k => ?_
      · rw [triangularSystem_zero]
        simp only [Fin.cons_zero, Fin.cons_succ, ← mul_assoc, Units.inv_mul, one_mul]
        ring
      · rw [triangularSystem_succ]
        simpa using hc' k
    · intro c hc
      have ht : (fun l => c l.succ) = c' := huniq _ fun k => by
        rw [← triangularSystem_succ]; exact hc k.succ
      refine funext (Fin.cases ?_ fun k => ?_)
      · have h0 := hc 0
        rw [triangularSystem_zero] at h0
        rw [Fin.cons_zero, ← ht, ← h0, sub_add_cancel, ← mul_assoc, Units.mul_inv, one_mul]
      · rw [Fin.cons_succ]; exact congrFun ht k

/-- The product minus the identity, applied to a vector, is a combination of the vectors `u l`
whose coefficients solve the triangular system. -/
theorem exists_sum_smul_eq_rankOneProduct_sub {L : ℕ} (u f : Fin L → ι → R) (s : Fin L → Rˣ)
    (x : ι → R) :
    ∃ c : Fin L → R, (∀ k, triangularSystem u f s c k = f k ⬝ᵥ x) ∧
      rankOneProduct u f s *ᵥ x = x + ∑ l, c l • u l := by
  induction L with
  | zero => exact ⟨0, fun k => k.elim0, by simp [rankOneProduct]⟩
  | succ L ih =>
    obtain ⟨c', hc', hx⟩ := ih (fun l => u l.succ) (fun l => f l.succ) (fun l => s l.succ)
    set y := x + ∑ l : Fin L, c' l • u l.succ with hy
    refine ⟨Fin.cons ((s 0 : R) * (f 0 ⬝ᵥ y)) c', fun k => ?_, ?_⟩
    · cases k using Fin.cases with
      | zero => ?_
      | succ k => ?_
      · rw [triangularSystem_zero]
        simp only [Fin.cons_zero, Fin.cons_succ, ← mul_assoc, Units.inv_mul, one_mul, hy,
          dotProduct_add, dotProduct_sum, dotProduct_smul, smul_eq_mul]
        rw [Finset.sum_congr rfl fun l _ => mul_comm (c' l) (f 0 ⬝ᵥ u l.succ),
          add_sub_cancel_right]
      · rw [triangularSystem_succ]
        simpa using hc' k
    · simp only [rankOneProduct] at hx ⊢
      rw [List.ofFn_succ, List.prod_cons, ← mulVec_mulVec, hx, add_mulVec, one_mulVec,
        smul_mulVec, vecMulVec_mulVec, Fin.sum_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ, hy]
      rw [op_smul_eq_smul, smul_smul]
      abel

/-- The image of the product minus the identity. -/
theorem mem_range_rankOneProduct_sub_one_iff {L : ℕ} (u f : Fin L → ι → R) (s : Fin L → Rˣ)
    (p : ι → R) :
    p ∈ LinearMap.range (rankOneProduct u f s - 1).mulVecLin ↔
      ∃ (x : ι → R) (c : Fin L → R),
        (∀ k, triangularSystem u f s c k = f k ⬝ᵥ x) ∧ p = ∑ l, c l • u l := by
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨c, hc, hx⟩ := exists_sum_smul_eq_rankOneProduct_sub u f s x
    exact ⟨x, c, hc, by rw [mulVecLin_apply, sub_mulVec, one_mulVec, hx, add_sub_cancel_left]⟩
  · rintro ⟨x, c, hc, rfl⟩
    obtain ⟨c', hc', hx⟩ := exists_sum_smul_eq_rankOneProduct_sub u f s x
    obtain ⟨c₀, -, huniq⟩ := existsUnique_triangularSystem_eq u f s fun k => f k ⬝ᵥ x
    refine ⟨x, ?_⟩
    rw [mulVecLin_apply, sub_mulVec, one_mulVec, hx, add_sub_cancel_left, huniq c hc,
      huniq c' hc']

end Matrix
