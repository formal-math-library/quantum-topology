/-
Representations with cyclic finite image are diagonalisable.
-/
import Canon.Lemmas.CharacterVariety.SL2
import Canon.Lemmas.Skein.DehnFillingCount.FigureEight.Representations

/-!
# Representations in `SL₂(ℂ)` with cyclic finite image

A matrix of finite order in `SL₂(ℂ)` is diagonalisable, so a representation all of whose values are
powers of one such matrix is conjugate to a diagonal one.

## Main results

* `FarTopology.SkeinFloer.exists_conj_diag_of_pow_eq_one`: one matrix.
* `FarTopology.SkeinFloer.exists_conj_diag_of_forall_mem_zpowers`: a representation with cyclic
  image.
-/

open Matrix Skein.FigureEightFilling
open scoped MatrixGroups

namespace FarTopology.SkeinFloer

/-- The corner entry of a power of an upper triangular matrix with equal diagonal entries. -/
theorem upperMatrix_self_pow_apply {m c : ℂ} (h : m * m = 1) (k : ℕ) :
    (upperMatrix m m c h ^ k).1 0 1 = k * m ^ (k - 1) * c ∧
      (upperMatrix m m c h ^ k).1 0 0 = m ^ k ∧ (upperMatrix m m c h ^ k).1 1 0 = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨h01, h00, h10⟩ := ih
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [pow_succ, SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, h00,
        h10, coe_upperMatrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, h01, zero_mul, mul_zero, add_zero]
    rcases k with _ | k
    · simp
    · simp only [Nat.add_sub_cancel, pow_succ]
      push_cast
      ring

/-- **A matrix of finite order in `SL₂(ℂ)` is diagonalisable.** -/
theorem exists_conj_diag_of_pow_eq_one {A : SL(2, ℂ)} {N : ℕ} (hN : N ≠ 0) (hA : A ^ N = 1) :
    ∃ (P : SL(2, ℂ)) (m n : ℂ) (h : m * n = 1), P * A * P⁻¹ = upperMatrix m n 0 h := by
  obtain ⟨m, hm, htr⟩ := CharacterVariety.exists_add_inv_eq (A : Matrix (Fin 2) (Fin 2) ℂ).trace
  have h : m * m⁻¹ = 1 := mul_inv_cancel₀ hm
  obtain ⟨P, c, hP⟩ := exists_conj_upperMatrix_complex A h htr.symm
  by_cases hne : m⁻¹ - m = 0
  · have h' : m * m = 1 := by
      rw [sub_eq_zero] at hne
      simpa [hne] using h
    have hP' : P * A * P⁻¹ = upperMatrix m m c h' := by
      rw [hP]
      apply Subtype.ext
      simp [coe_upperMatrix, sub_eq_zero.1 hne]
    refine ⟨P, m, m, h', ?_⟩
    have hc : (upperMatrix m m c h' ^ N).1 0 1 = 0 := by
      rw [← hP', ← MulAut.conj_apply, ← map_pow, hA, map_one]
      simp
    rw [(upperMatrix_self_pow_apply h' N).1, mul_eq_zero] at hc
    rw [hP', hc.resolve_left (mul_ne_zero (Nat.cast_ne_zero.2 hN) (pow_ne_zero _ hm))]
  · refine ⟨upperMatrix 1 1 (-c / (m⁻¹ - m)) (one_mul 1) * P, m, m⁻¹, h, ?_⟩
    have h0 : c + -c / (m⁻¹ - m) * (m⁻¹ - m) = 0 := by rw [div_mul_cancel₀ _ hne, add_neg_cancel]
    rw [← h0, ← conj_upperMatrix m m⁻¹ c _ h, ← hP]
    simp only [_root_.mul_inv_rev, mul_assoc]

/-- **A representation with cyclic finite image is diagonalisable.** -/
theorem exists_conj_diag_of_forall_mem_zpowers {Γ : Type*} [Group Γ] (ρ : Γ →* SL(2, ℂ)) {m : Γ}
    {N : ℕ} (hN : N ≠ 0) (hm : ρ m ^ N = 1) (hgen : ∀ γ, ρ γ ∈ Subgroup.zpowers (ρ m)) :
    ∃ P : SL(2, ℂ), ∀ γ, (P * ρ γ * P⁻¹).1 0 1 = 0 ∧ (P * ρ γ * P⁻¹).1 1 0 = 0 := by
  obtain ⟨P, u, v, h, hP⟩ := exists_conj_diag_of_pow_eq_one hN hm
  refine ⟨P, fun γ => ?_⟩
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 (hgen γ)
  have hpow : ∀ k : ℕ, (upperMatrix u v 0 h ^ k).1 = !![u ^ k, 0; 0, v ^ k] := fun k => by
    induction k with
    | zero => simp [Matrix.one_fin_two]
    | succ k ih =>
      rw [pow_succ, SpecialLinearGroup.coe_mul, ih, coe_upperMatrix, Matrix.mul_fin_two]
      simp [pow_succ]
  rw [← hj, ← MulAut.conj_apply, map_zpow, MulAut.conj_apply, hP]
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg j
  · rw [zpow_natCast, hpow]
    simp
  · rw [zpow_neg, zpow_natCast, SpecialLinearGroup.coe_inv, hpow, Matrix.adjugate_fin_two_of]
    simp

end FarTopology.SkeinFloer
