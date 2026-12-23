import Canon.AffineSl2.ModularInvariant
import Canon.Lemmas.ModularInvariant.SlTwo.SignRule
import Mathlib.Algebra.BigOperators.Fin

/-!
# The multiplicities of a modular invariant on shifted labels

The arithmetic of modular invariants of affine `sl₂` at level `k` is that of the shifted labels
`0 < a < k + 2`, one more than the highest weights. The conditions on a modular invariant are read
here on its multiplicities at shifted labels.

## Main results

* `SharedLemmas.SlTwo.mult_sq_modEq`: commutation with `T` as a congruence of squares.
* `SharedLemmas.SlTwo.sum_sn_mul_mult`: commutation with `S` as an identity of sums of sines.
* `SharedLemmas.SlTwo.isModularInvariant_transpose`: the transpose of a modular invariant is one.
-/

open Finset Matrix AffineSl2 ModularInvariant.SlTwo

namespace SharedLemmas.SlTwo

variable {k n : ℕ}

/-- Sums over labels and over shifted labels agree. -/
theorem sum_shiftedLabel {M : Type*} [AddCommMonoid M] (k : ℕ) (f : ℕ → M) :
    ∑ c : Fin (k + 1), f (c + 1) = ∑ c ∈ Ioo 0 (k + 2), f c := by
  rw [Fin.sum_univ_eq_sum_range (fun i => f (i + 1)) (k + 1)]
  refine sum_nbij' (fun i => i + 1) (fun c => c - 1) ?_ ?_ ?_ ?_ (fun _ _ => rfl) <;>
    intro c hc <;> simp only [mem_range, mem_Ioo] at hc ⊢ <;> omega

/-- An entry of `S` through the sine kernel. -/
theorem sMatrix_eq_sn (k : ℕ) (a b : Fin (k + 1)) : sMatrix k a b =
    ((Real.sqrt (2 / (k + 2)) *
      sn (k + 2) (((a + 1 : ℕ) : ℤ) * ((b + 1 : ℕ) : ℤ)) : ℝ) : ℂ) := by
  simp [sMatrix, sn]

/-- A product of two indicators of sets of labels. -/
theorem labelVector_mul_labelVector (J K : Finset ℕ) (a b : Fin (k + 1)) :
    labelVector k J a * labelVector k K b =
      ((if (a : ℕ) ∈ J ∧ (b : ℕ) ∈ K then 1 else 0 : ℤ) : ℂ) := by
  by_cases ha : (a : ℕ) ∈ J <;> by_cases hb : (b : ℕ) ∈ K <;> simp [labelVector, ha, hb]

/-- The matrix `S` is symmetric. -/
theorem sMatrix_transpose (k : ℕ) : (sMatrix k)ᵀ = sMatrix k := by
  ext a b
  simp [sMatrix, mul_comm]

/-- Two diagonal entries of `T` agree exactly when the squares of the shifted labels agree modulo
`4 (k + 2)`. -/
theorem tMatrix_apply_eq_iff (k : ℕ) (a b : Fin (k + 1)) :
    tMatrix k a a = tMatrix k b b ↔
      (a + 1 : ℕ) * (a + 1) ≡ (b + 1) * (b + 1) [MOD 4 * (k + 2)] := by
  have hn : (k : ℂ) + 2 ≠ 0 := by exact_mod_cast (show k + 2 ≠ 0 by omega)
  simp only [tMatrix, Matrix.diagonal_apply_eq, Complex.exp_eq_exp_iff_exists_int,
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

/-- The transpose of a modular invariant is a modular invariant. -/
theorem isModularInvariant_transpose {Z : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ}
    (hZ : IsModularInvariant k Z) : IsModularInvariant k Zᵀ where
  exists_natCast a b := hZ.exists_natCast b a
  vacuum := hZ.vacuum
  mul_sMatrix := by
    have h := congrArg Matrix.transpose hZ.mul_sMatrix
    rw [transpose_mul, transpose_mul, sMatrix_transpose] at h
    exact h.symm
  mul_tMatrix := by
    have h := congrArg Matrix.transpose hZ.mul_tMatrix
    rw [transpose_mul, transpose_mul, tMatrix, diagonal_transpose] at h
    exact h.symm

/-- The multiplicity of a matrix on the labels `0, …, k` at two shifted labels `0 < a, b < k + 2`,
as an integer. -/
noncomputable def mult (Z : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) (a b : ℕ) : ℤ :=
  ⌊(Z (Fin.ofNat (k + 1) (a - 1)) (Fin.ofNat (k + 1) (b - 1))).re⌋

variable {Z : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ}

/-- The multiplicities of the transpose. -/
theorem mult_transpose (Z : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) (a b : ℕ) :
    mult Zᵀ a b = mult Z b a := rfl

/-- The multiplicities of a modular invariant are its entries. -/
theorem cast_mult (hZ : IsModularInvariant k Z) (a b : Fin (k + 1)) :
    (mult Z (a + 1) (b + 1) : ℂ) = Z a b := by
  obtain ⟨m, hm⟩ := hZ.exists_natCast a b
  simp [mult, hm]

/-- Multiplicities are not negative. -/
theorem mult_nonneg (hZ : IsModularInvariant k Z) (a b : ℕ) : 0 ≤ mult Z a b := by
  obtain ⟨m, hm⟩ := hZ.exists_natCast (Fin.ofNat (k + 1) (a - 1)) (Fin.ofNat (k + 1) (b - 1))
  rw [mult, hm, Complex.natCast_re, Int.floor_natCast]
  exact Int.natCast_nonneg m

/-- The vacuum occurs once. -/
theorem mult_one_one (hZ : IsModularInvariant k Z) : mult Z 1 1 = 1 := by
  have h := cast_mult hZ 0 0
  rw [hZ.vacuum] at h
  exact_mod_cast h

/-- A shifted label is one more than a label. -/
theorem exists_label {a : ℕ} (hk : k + 2 = n) (ha₀ : 0 < a) (ha : a < n) :
    ∃ a' : Fin (k + 1), (a' : ℕ) + 1 = a :=
  ⟨⟨a - 1, by omega⟩, by simp; omega⟩

/-- Commutation with `T`: a multiplicity that does not vanish relates the squares of its labels. -/
theorem mult_sq_modEq (hZ : IsModularInvariant k Z) (hk : k + 2 = n) (a b : ℕ) (ha₀ : 0 < a)
    (ha : a < n) (hb₀ : 0 < b) (hb : b < n) (h : mult Z a b ≠ 0) :
    a * a ≡ b * b [MOD 4 * n] := by
  obtain ⟨a, rfl⟩ := exists_label hk ha₀ ha
  obtain ⟨b, rfl⟩ := exists_label hk hb₀ hb
  rw [← hk, ← tMatrix_apply_eq_iff]
  have hT := congrFun (congrFun hZ.mul_tMatrix a) b
  simp only [tMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.diagonal_apply_eq] at hT ⊢
  have hne : Z a b ≠ 0 := by rw [← cast_mult hZ]; exact_mod_cast h
  exact (mul_left_cancel₀ hne (hT.trans (mul_comm _ _))).symm

/-- Commutation with `S` on multiplicities. -/
theorem sum_sn_mul_mult (hZ : IsModularInvariant k Z) (hk : k + 2 = n) (a b : ℕ) (ha₀ : 0 < a)
    (ha : a < n) (hb₀ : 0 < b) (hb : b < n) :
    ∑ c ∈ Ioo 0 n, sn n ((a : ℤ) * c) * mult Z c b =
      ∑ c ∈ Ioo 0 n, (mult Z a c : ℝ) * sn n ((c : ℤ) * b) := by
  obtain ⟨a, rfl⟩ := exists_label hk ha₀ ha
  obtain ⟨b, rfl⟩ := exists_label hk hb₀ hb
  subst hk
  have hS := congrFun (congrFun hZ.mul_sMatrix.symm a) b
  simp only [Matrix.mul_apply, sMatrix_eq_sn, ← cast_mult hZ] at hS
  rw [sum_shiftedLabel k (fun c => ((Real.sqrt (2 / (k + 2)) *
      sn (k + 2) (((a + 1 : ℕ) : ℤ) * (c : ℤ)) : ℝ) : ℂ) * (mult Z c (b + 1) : ℂ)),
    sum_shiftedLabel k (fun c => (mult Z (a + 1) c : ℂ) * ((Real.sqrt (2 / (k + 2)) *
      sn (k + 2) ((c : ℤ) * ((b + 1 : ℕ) : ℤ)) : ℝ) : ℂ))] at hS
  have hs : Real.sqrt (2 / ((k : ℝ) + 2)) ≠ 0 := by positivity
  refine mul_left_cancel₀ hs ?_
  rw [mul_sum, mul_sum]
  apply Complex.ofReal_injective
  push_cast at hS ⊢
  refine Eq.trans ?_ (hS.trans ?_) <;> exact sum_congr rfl fun c _ => by ring

end SharedLemmas.SlTwo
