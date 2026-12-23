/-
Parameters for parabolic and for arbitrary matrices of determinant 1.
-/
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Parameters for the matrices of a relative representation

Over a commutative ring the products of four elementary matrices and the matrices
`-(1 + N(u))`, with `N(u)` the nilpotent matrix of the vector `u`, are polynomial in their
parameters.  Over `ℂ` the first reach every matrix of determinant `1` and the second every one of
trace `-2`.  The trace of a commutator followed by a matrix is a quadratic form in the second
matrix, `commForm`.

## Main results

* `exists_fourElementary_eq`, `exists_negUnipotent_eq`: surjectivity over `ℂ`.
* `commForm_coe`: the quadratic form on matrices of determinant `1`.
-/

open Matrix
open scoped commutatorElement

namespace Skein.RogerYang.RelativeVariety

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The upper unitriangular matrix with entry `a`. -/
def upperUni (a : R) : SpecialLinearGroup (Fin 2) R :=
  ⟨!![1, a; 0, 1], by simp [det_fin_two]⟩

/-- The lower unitriangular matrix with entry `a`. -/
def lowerUni (a : R) : SpecialLinearGroup (Fin 2) R :=
  ⟨!![1, 0; a, 1], by simp [det_fin_two]⟩

/-- A product of four elementary matrices, alternately upper and lower. -/
def fourElementary (v : Fin 4 → R) : SpecialLinearGroup (Fin 2) R :=
  upperUni (v 0) * lowerUni (v 1) * upperUni (v 2) * lowerUni (v 3)

/-- The nilpotent matrix of a vector `u`, with image and kernel spanned by `u`. -/
def nilOfVec (u : Fin 2 → R) : Matrix (Fin 2) (Fin 2) R :=
  !![-(u 0 * u 1), u 0 ^ 2; -u 1 ^ 2, u 0 * u 1]

/-- The matrix `-(1 + t N(u))`, of trace `-2` and determinant `1`. -/
def negUnipotent (t : R) (u : Fin 2 → R) : SpecialLinearGroup (Fin 2) R :=
  ⟨-(1 + t • nilOfVec u), by simp [nilOfVec, det_fin_two]; ring⟩

/-- The matrix of `upperUni a`. -/
theorem coe_upperUni (a : R) : (upperUni a : Matrix (Fin 2) (Fin 2) R) = !![1, a; 0, 1] := rfl

/-- The matrix of `lowerUni a`. -/
theorem coe_lowerUni (a : R) : (lowerUni a : Matrix (Fin 2) (Fin 2) R) = !![1, 0; a, 1] := rfl

/-- The matrix of `negUnipotent t u`. -/
theorem coe_negUnipotent (t : R) (u : Fin 2 → R) :
    (negUnipotent t u : Matrix (Fin 2) (Fin 2) R) = -(1 + t • nilOfVec u) := rfl

/-- Ring homomorphisms respect the products of elementary matrices. -/
theorem map_fourElementary (f : R →+* S) (v : Fin 4 → R) :
    SpecialLinearGroup.map f (fourElementary v) = fourElementary (f ∘ v) := by
  have hU : ∀ a, SpecialLinearGroup.map f (upperUni a) = upperUni (f a) := fun a => by
    apply Subtype.ext
    ext i j
    change f (upperUni a i j) = _
    fin_cases i <;> fin_cases j <;> simp [coe_upperUni]
  have hL : ∀ a, SpecialLinearGroup.map f (lowerUni a) = lowerUni (f a) := fun a => by
    apply Subtype.ext
    ext i j
    change f (lowerUni a i j) = _
    fin_cases i <;> fin_cases j <;> simp [coe_lowerUni]
  simp [fourElementary, hU, hL]

/-- Ring homomorphisms respect the matrices of trace `-2`. -/
theorem map_negUnipotent (f : R →+* S) (t : R) (u : Fin 2 → R) :
    SpecialLinearGroup.map f (negUnipotent t u) = negUnipotent (f t) (f ∘ u) := by
  apply Subtype.ext
  ext i j
  change f (negUnipotent t u i j) = _
  fin_cases i <;> fin_cases j <;> simp [coe_negUnipotent, nilOfVec]

/-- The trace of `negUnipotent` is `-2`. -/
theorem trace_negUnipotent (t : R) (u : Fin 2 → R) :
    Matrix.trace (negUnipotent t u : Matrix (Fin 2) (Fin 2) R) = -2 := by
  simp [coe_negUnipotent, nilOfVec, trace_fin_two]

/-- At the zero vector the matrix of trace `-2` is `-1`. -/
theorem negUnipotent_zero (t : R) : negUnipotent t 0 = -1 := by
  apply Subtype.ext
  ext i j; fin_cases i <;> fin_cases j <;> simp [coe_negUnipotent, nilOfVec]

/-- At the zero vector the product of elementary matrices is `1`. -/
theorem fourElementary_zero : fourElementary (0 : Fin 4 → R) = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fourElementary, coe_upperUni, coe_lowerUni, Matrix.mul_apply, Fin.sum_univ_two]

/-- The last of the four parameters acts by multiplication from the right. -/
theorem fourElementary_eq_mul (v : Fin 4 → R) :
    fourElementary v = fourElementary (Function.update v 3 0) * lowerUni (v 3) := by
  have h : lowerUni (0 : R) = 1 := by
    apply Subtype.ext
    ext i j; fin_cases i <;> fin_cases j <;> simp [coe_lowerUni]
  simp [fourElementary, h]

/-- Every complex matrix of determinant `1` is a product of four elementary matrices. -/
theorem exists_fourElementary_eq (M : SpecialLinearGroup (Fin 2) ℂ) :
    ∃ v, fourElementary v = M := by
  have key : ∀ N : SpecialLinearGroup (Fin 2) ℂ, N 1 0 ≠ 0 →
      ∃ p q r, upperUni p * lowerUni q * upperUni r = N := by
    intro N hc
    refine ⟨(N 0 0 - 1) / N 1 0, N 1 0, (N 1 1 - 1) / N 1 0, Subtype.ext ?_⟩
    have hd : (N 0 0 : ℂ) * N 1 1 - N 0 1 * N 1 0 = 1 := by
      rw [← det_fin_two]; exact N.2
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [coe_upperUni, coe_lowerUni, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp
    · ring
    · linear_combination hd
    · ring
  have hd : (M 0 0 : ℂ) * M 1 1 - M 0 1 * M 1 0 = 1 := by
    rw [← det_fin_two]; exact M.2
  by_cases hc : M 1 0 = 0
  · obtain ⟨p, q, r, h⟩ := key (M * lowerUni (-1)) (by
      simp [coe_lowerUni, Matrix.mul_apply, Fin.sum_univ_two, hc]
      intro h0
      simp [h0, hc] at hd)
    refine ⟨![p, q, r, 1], ?_⟩
    have h1 : lowerUni (-1 : ℂ) * lowerUni 1 = 1 := by
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp [coe_lowerUni, Matrix.mul_apply, Fin.sum_univ_two]
    simp [fourElementary, h, mul_assoc M, h1]
  · obtain ⟨p, q, r, h⟩ := key M hc
    have h1 : lowerUni (0 : ℂ) = 1 := by
      apply Subtype.ext
      ext i j; fin_cases i <;> fin_cases j <;> simp [coe_lowerUni]
    exact ⟨![p, q, r, 0], by simp [fourElementary, h, h1]⟩

/-- Every complex matrix of determinant `1` and trace `-2` is some `negUnipotent 1 u`. -/
theorem exists_negUnipotent_eq (M : SpecialLinearGroup (Fin 2) ℂ)
    (hM : Matrix.trace (M : Matrix (Fin 2) (Fin 2) ℂ) = -2) : ∃ u, negUnipotent 1 u = M := by
  have hd : (M 0 0 : ℂ) * M 1 1 - M 0 1 * M 1 0 = 1 := by
    rw [← det_fin_two]; exact M.2
  rw [trace_fin_two] at hM
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (-(M 0 1 : ℂ)) two_pos
  obtain ⟨b, hb, hab⟩ : ∃ b : ℂ, b ^ 2 = M 1 0 ∧ a * b = 1 + M 0 0 := by
    by_cases h0 : a = 0
    · obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (M 1 0 : ℂ) two_pos
      have h1 : (1 + (M 0 0 : ℂ)) ^ 2 = 0 := by
        linear_combination (M 0 0 : ℂ) * hM - hd - M 1 0 * ha + a * M 1 0 * h0
      exact ⟨b, hb, by rw [h0, zero_mul, pow_eq_zero_iff two_ne_zero |>.1 h1]⟩
    · refine ⟨(1 + M 0 0) / a, ?_, by field_simp⟩
      field_simp
      linear_combination (M 0 0 : ℂ) * hM - hd - M 1 0 * ha
  refine ⟨![a, b], Subtype.ext ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coe_negUnipotent, nilOfVec]
  · linear_combination hab
  · linear_combination -ha
  · linear_combination hb
  · linear_combination -hab - hM

/-- `tr (Y A B adj A adj B) + 2 det B`, a quadratic form in `B`. -/
def commForm (Y A B : Matrix (Fin 2) (Fin 2) R) : R :=
  Matrix.trace (Y * (A * B * adjugate A * adjugate B)) + 2 * det B

/-- Ring homomorphisms respect the quadratic form. -/
theorem map_commForm (f : R →+* S) (Y A B : Matrix (Fin 2) (Fin 2) R) :
    f (commForm Y A B) = commForm (Y.map f) (A.map f) (B.map f) := by
  simp [commForm, trace_fin_two, det_fin_two, adjugate_fin_two, Matrix.mul_apply,
    Fin.sum_univ_two, map_ofNat]

/-- On matrices of determinant `1` the form is the trace of the word plus `2`. -/
theorem commForm_coe (Y A B : SpecialLinearGroup (Fin 2) R) :
    commForm (Y : Matrix (Fin 2) (Fin 2) R) A B =
      Matrix.trace ((Y * ⁅A, B⁆ : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) +
        2 := by
  simp [commForm, commutatorElement_def, SpecialLinearGroup.coe_inv, Matrix.mul_assoc]

end Skein.RogerYang.RelativeVariety
