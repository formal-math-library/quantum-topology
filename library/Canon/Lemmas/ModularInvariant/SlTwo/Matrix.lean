import Canon.AffineSl2.ModularInvariant
import Canon.Lemmas.ModularInvariant.SlTwo.SineMatrix
import Mathlib.Algebra.BigOperators.Fin

/-!
# Invariant matrices and modular invariants

A modular invariant of affine `sl₂` at level `k` is the matrix on the labels `0, …, k` of an
invariant on the shifted labels `0 < a < k + 2`, and conversely.

## Main results

* `ModularInvariant.SlTwo.isModularInvariant_toMatrix`: from an invariant to a modular invariant.
* `ModularInvariant.SlTwo.exists_isInvariant`: from a modular invariant to an invariant.
-/

open Finset Matrix

namespace ModularInvariant.SlTwo

/-- An entry of `S` through the sine kernel. -/
theorem sMatrix_apply (k : ℕ) (a b : Fin (k + 1)) : AffineSl2.sMatrix k a b =
    ((Real.sqrt (2 / (k + 2)) *
      sn (k + 2) (((a + 1 : ℕ) : ℤ) * ((b + 1 : ℕ) : ℤ)) : ℝ) : ℂ) := by
  simp [AffineSl2.sMatrix, sn]

/-- Two entries of `T` agree exactly when the squares of the shifted labels agree modulo `4n`. -/
theorem tMatrix_diag_eq_iff (k : ℕ) (a b : Fin (k + 1)) :
    AffineSl2.tMatrix k a a = AffineSl2.tMatrix k b b ↔
      (a + 1 : ℕ) * (a + 1) ≡ (b + 1) * (b + 1) [MOD 4 * (k + 2)] := by
  have hn : (k : ℂ) + 2 ≠ 0 := by exact_mod_cast (show k + 2 ≠ 0 by omega)
  simp only [AffineSl2.tMatrix, Matrix.diagonal_apply_eq, Complex.exp_eq_exp_iff_exists_int,
    Nat.modEq_iff_dvd]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨-t, ?_⟩
    have h : ((((a : ℕ) : ℂ) + 1) ^ 2 - (((b : ℕ) : ℂ) + 1) ^ 2 - 4 * (k + 2) * t) = 0 := by
      field_simp at ht
      linear_combination ht / 8
    have h' : (((a : ℕ) : ℤ) + 1) ^ 2 - (((b : ℕ) : ℤ) + 1) ^ 2 - 4 * ((k : ℤ) + 2) * t = 0 := by
      exact_mod_cast h
    push_cast; linear_combination -h'
  · rintro ⟨t, ht⟩
    refine ⟨-t, ?_⟩
    push_cast at ht ⊢
    have h : ((((b : ℕ) : ℂ) + 1) * ((b : ℕ) + 1) - ((((a : ℕ) : ℂ) + 1) * ((a : ℕ) + 1))) =
        4 * ((k : ℂ) + 2) * t := by exact_mod_cast congrArg (fun x : ℤ => (x : ℂ)) ht
    field_simp
    linear_combination -8 * h

/-- An invariant on shifted labels gives a modular invariant. -/
theorem isModularInvariant_toMatrix {k : ℕ} {z : ℕ → ℕ → ℤ} (h : IsInvariant (k + 2) z) :
    AffineSl2.IsModularInvariant k (toMatrix k z) where
  exists_natCast a b := by
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (h.nonneg (a + 1) (b + 1))
    exact ⟨m, by simp [toMatrix, hm]⟩
  vacuum := by simp [toMatrix, h.vacuum]
  mul_sMatrix := (toMatrix_commute_sine h _).eq
  mul_tMatrix := by
    have hT : AffineSl2.tMatrix k = Matrix.diagonal fun a => AffineSl2.tMatrix k a a := by
      ext a b
      by_cases hab : a = b
      · subst hab; simp
      · simp [AffineSl2.tMatrix, hab]
    ext a b
    rw [hT, Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hz : z (a + 1) (b + 1) = 0
    · simp [toMatrix, hz]
    · rw [(tMatrix_diag_eq_iff k a b).2
        (h.sq_modEq _ _ (by omega) (by omega) (by omega) (by omega) hz), mul_comm]

/-- A modular invariant comes from an invariant on shifted labels. -/
theorem exists_isInvariant {k : ℕ} {Z : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ}
    (h : AffineSl2.IsModularInvariant k Z) :
    ∃ z, IsInvariant (k + 2) z ∧ Z = toMatrix k z := by
  choose f hf using h.exists_natCast
  let z : ℕ → ℕ → ℤ := fun a b =>
    if hab : (0 < a ∧ a < k + 2) ∧ (0 < b ∧ b < k + 2) then
      (f ⟨a - 1, by omega⟩ ⟨b - 1, by omega⟩ : ℤ) else 0
  have hz : ∀ a b : Fin (k + 1), (z (a + 1) (b + 1) : ℂ) = Z a b := by
    intro a b
    simp only [z]
    rw [dif_pos (by omega), hf]
    simp
  refine ⟨z, ⟨fun a b => ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp only [z]; split_ifs <;> positivity
  · have := hz 0 0
    rw [h.vacuum] at this
    simpa using this
  · intro a b ha₀ ha hb₀ hb hne
    obtain ⟨a', rfl⟩ : ∃ a' : Fin (k + 1), (a' : ℕ) + 1 = a :=
      ⟨⟨a - 1, by omega⟩, by simp; omega⟩
    obtain ⟨b', rfl⟩ : ∃ b' : Fin (k + 1), (b' : ℕ) + 1 = b :=
      ⟨⟨b - 1, by omega⟩, by simp; omega⟩
    rw [← tMatrix_diag_eq_iff]
    have := congrFun (congrFun h.mul_tMatrix a') b'
    simp only [AffineSl2.tMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Matrix.diagonal_apply_eq] at this ⊢
    have hne' : Z a' b' ≠ 0 := by rw [← hz]; exact_mod_cast hne
    exact (mul_left_cancel₀ hne' (this.trans (mul_comm _ _))).symm
  · intro a b ha₀ ha hb₀ hb
    obtain ⟨a', rfl⟩ : ∃ a' : Fin (k + 1), (a' : ℕ) + 1 = a :=
      ⟨⟨a - 1, by omega⟩, by simp; omega⟩
    obtain ⟨b', rfl⟩ : ∃ b' : Fin (k + 1), (b' : ℕ) + 1 = b :=
      ⟨⟨b - 1, by omega⟩, by simp; omega⟩
    have := congrFun (congrFun h.mul_sMatrix.symm a') b'
    simp only [Matrix.mul_apply, sMatrix_apply, ← hz] at this
    rw [sum_shift k (fun c => ((Real.sqrt (2 / (k + 2)) *
        sn (k + 2) (((a' + 1 : ℕ) : ℤ) * (c : ℤ)) : ℝ) : ℂ) * (z c (b' + 1) : ℂ)),
      sum_shift k (fun c => (z (a' + 1) c : ℂ) * ((Real.sqrt (2 / (k + 2)) *
        sn (k + 2) ((c : ℤ) * ((b' + 1 : ℕ) : ℤ)) : ℝ) : ℂ))] at this
    have hs : Real.sqrt (2 / ((k : ℝ) + 2)) ≠ 0 := by positivity
    refine mul_left_cancel₀ hs ?_
    rw [mul_sum, mul_sum]
    apply Complex.ofReal_injective
    push_cast at this ⊢
    refine Eq.trans ?_ (this.trans ?_) <;> exact sum_congr rfl fun c _ => by ring
  · ext a b; exact (hz a b).symm

end ModularInvariant.SlTwo
