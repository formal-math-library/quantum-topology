/-
Matrices that satisfy the relations of the quantized enveloping algebra of `𝔰𝔩₂`.
-/
import Canon.Lemmas.QuantumGroup.QuantizedEnvelopingSeries
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# The vector representation of `U_h(𝔰𝔩₂)` in matrices

The Cartan subalgebra of `𝔰𝔩₂` is the line of the multiples `z · diag(1, -1)`; in the
coordinate `z` its trace form is `(x, y) = 2 x y`, the element that corresponds to the simple
root is `1`, and the Cartan matrix is `(2)`.  This file records these data
(`QuantumGroup.quantizedEnveloping.SlTwo.form`, `SlTwo.coroot`, `SlTwo.cartanMatrix`) and proves
that the matrices

* `z · diag(1, -1)` for the element `z` of the Cartan subalgebra,
* `!![0, 1; 0, 0]` for `X⁺` and `!![0, 0; κ, 0]` for `X⁻`, with `κ = 2 sinh(h / 2) / h`,

over `ℂ⟦X⟧`, `h = X`, satisfy the relations of the quantized enveloping algebra: see
`SlTwo.cartanMat_mul_posMat_sub`, `SlTwo.cartanMat_mul_negMat_sub`, `SlTwo.posMat_mul_negMat_sub`.
The exponentials `e^{s h · diag(1, -1)}` are computed in `SlTwo.expEval_cartanMat_one`.  The last
lemma, `sinhEval_eq_zero_iff`, says that `2 sinh(h x / 2) / h` vanishes only at `x = 0` in
`ℂ⟦X⟧`; with it the characters of `U_h(𝔰𝔩₂)` are found.
-/

open PowerSeries

namespace QuantumGroup

namespace quantizedEnveloping

namespace SlTwo

/-- The trace form of `𝔰𝔩₂` on its Cartan subalgebra, in the coordinate `z` of
`z · diag(1, -1)`: `(x, y) = 2 x y`. -/
noncomputable def form : LinearMap.BilinForm ℂ ℂ :=
  (2 : ℂ) • LinearMap.mul ℂ ℂ

/-- The trace form takes `x` and `y` to `2 x y`. -/
theorem form_apply (x y : ℂ) : form x y = 2 * (x * y) :=
  rfl

/-- The trace form is symmetric. -/
theorem form_isSymm : form.IsSymm :=
  ⟨fun x y => by rw [form_apply, form_apply, mul_comm x y]⟩

/-- The element of the Cartan subalgebra of `𝔰𝔩₂` that corresponds to the simple root under the
trace form: the matrix `diag(1, -1)`, of coordinate `1`. -/
def coroot : Unit → ℂ :=
  fun _ => 1

/-- The Cartan matrix `(2)` of `𝔰𝔩₂`. -/
def cartanMatrix : Matrix Unit Unit ℤ :=
  fun _ _ => 2

/-- The Cartan matrix `(2)` and the trace form satisfy `a i j * (H i, H i) = 2 * (H i, H j)`, with
`H i = coroot i`. -/
theorem cartanMatrix_mul_form (i j : Unit) :
    (cartanMatrix i j : ℂ) * form (coroot i) (coroot i) = 2 * form (coroot i) (coroot j) := by
  simp [cartanMatrix]

/-- The power series `κ = 2 sinh(h / 2) / h = ∑ₘ h^{2m} / (2^{2m} (2m+1)!)`. -/
noncomputable def kappa : ℂ⟦X⟧ :=
  PowerSeries.mk fun m => if Even m then ((2 : ℂ) ^ m * (m + 1).factorial)⁻¹ else 0

/-- The constant coefficient of `κ` is `1`. -/
theorem constantCoeff_kappa : constantCoeff kappa = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, kappa, coeff_mk]
  simp

/-- The coefficient of `h²` in `κ` is `1 / 24`. -/
theorem coeff_two_kappa : coeff 2 kappa = 1 / 24 := by
  rw [kappa, coeff_mk]
  simp [Nat.factorial]
  norm_num

/-- The power series `κ` is not zero. -/
theorem kappa_ne_zero : kappa ≠ 0 := fun h => by
  have h1 := constantCoeff_kappa
  rw [h, map_zero] at h1
  exact zero_ne_one h1

/-- The power series `κ` is not `1`. -/
theorem kappa_ne_one : kappa ≠ 1 := fun h => by
  have h1 := coeff_two_kappa
  rw [h, coeff_one] at h1
  norm_num at h1

/-- The matrix `z · diag(1, -1)` of the element of coordinate `z` of the Cartan subalgebra. -/
noncomputable def cartanMat (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ⟦X⟧ :=
  Matrix.diagonal fun i => (C (![z, -z] i) : ℂ⟦X⟧)

/-- The matrix of `X⁺` in the vector representation. -/
noncomputable def posMat : Matrix (Fin 2) (Fin 2) ℂ⟦X⟧ :=
  !![0, 1; 0, 0]

/-- The matrix of `X⁻` in the vector representation. -/
noncomputable def negMat : Matrix (Fin 2) (Fin 2) ℂ⟦X⟧ :=
  !![0, 0; kappa, 0]

/-- The matrix of the element of coordinate `z` of the Cartan subalgebra is `!![z, 0; 0, -z]`. -/
theorem cartanMat_eq (z : ℂ) : cartanMat z = !![C z, 0; 0, -C z] := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [cartanMat]

/-- The matrix of the element of coordinate `1` of the Cartan subalgebra is `diag(1, -1)`. -/
theorem cartanMat_one : cartanMat 1 = !![1, 0; 0, -1] := by
  rw [cartanMat_eq, map_one]

/-- The matrix of the sum of two elements of the Cartan subalgebra is the sum of their matrices. -/
theorem cartanMat_add (a b : ℂ) : cartanMat (a + b) = cartanMat a + cartanMat b := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [cartanMat_eq]
  ring

/-- The matrix of `c • a` is the matrix of `a` multiplied by the constant series `c`. -/
theorem cartanMat_smul (c a : ℂ) : cartanMat (c • a) = (C c : ℂ⟦X⟧) • cartanMat a := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [cartanMat_eq]

/-- The matrices of two elements of the Cartan subalgebra commute. -/
theorem cartanMat_mul_cartanMat (a b : ℂ) :
    cartanMat a * cartanMat b = cartanMat b * cartanMat a := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [cartanMat_eq, mul_comm]

/-- Relation (2) for `X⁺`: `[z · diag(1, -1), X⁺] = 2 z X⁺`. -/
theorem cartanMat_mul_posMat_sub (a : ℂ) :
    cartanMat a * posMat - posMat * cartanMat a = (C (form 1 a) : ℂ⟦X⟧) • posMat := by
  ext i j : 1
  have h2 : (C (2 : ℂ) : ℂ⟦X⟧) = 2 := map_ofNat C 2
  fin_cases i <;> fin_cases j <;> simp [cartanMat_eq, posMat, form_apply, h2]
  ring

/-- Relation (2) for `X⁻`: `[z · diag(1, -1), X⁻] = -2 z X⁻`. -/
theorem cartanMat_mul_negMat_sub (a : ℂ) :
    cartanMat a * negMat - negMat * cartanMat a = -((C (form 1 a) : ℂ⟦X⟧) • negMat) := by
  ext i j : 1
  have h2 : (C (2 : ℂ) : ℂ⟦X⟧) = 2 := map_ofNat C 2
  fin_cases i <;> fin_cases j <;> simp [cartanMat_eq, negMat, form_apply, h2]
  ring

/-- The series `2 sinh(h b / 2) / h` at `b = diag(1, -1)` is `κ · diag(1, -1)`. -/
theorem sinhEval_cartanMat_one : sinhEval (cartanMat 1) = !![kappa, 0; 0, -kappa] := by
  rw [cartanMat, sinhEval_diagonal]
  ext i j : 1
  fin_cases i <;> fin_cases j
  · simp [kappa]
  · simp
  · simp
  · simp only [Fin.mk_one, Fin.isValue, Matrix.diagonal_apply_eq, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.of_apply, Matrix.cons_val']
    ext m
    rw [coeff_mk, kappa, map_neg, coeff_mk]
    split_ifs with hm
    · rw [hm.add_one.neg_one_pow, neg_one_mul]
    · rw [neg_zero]

/-- Relation (3): `[X⁺, X⁻] = 2 sinh(h · diag(1, -1) / 2) / h`. -/
theorem posMat_mul_negMat_sub :
    posMat * negMat - negMat * posMat = sinhEval (cartanMat 1) := by
  rw [sinhEval_cartanMat_one]
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [posMat, negMat]

/-- Relation (3) with half its right side fails for the matrices of `X⁺` and `X⁻`. -/
theorem posMat_mul_negMat_sub_ne_smul :
    posMat * negMat - negMat * posMat ≠ (C (2⁻¹ : ℂ) : ℂ⟦X⟧) • sinhEval (cartanMat 1) :=
  fun h => by
    rw [posMat_mul_negMat_sub, sinhEval_cartanMat_one] at h
    have h1 := congrArg constantCoeff (congrFun (congrFun h 0) 0)
    simp [constantCoeff_kappa] at h1

/-- The matrices of `X⁺` and `X⁻` do not commute. -/
theorem posMat_mul_negMat_ne : posMat * negMat ≠ negMat * posMat := fun h => by
  have h1 := congrFun (congrFun h 0) 0
  simp [posMat, negMat] at h1
  exact kappa_ne_zero h1

/-- The undeformed matrices of `𝔰𝔩₂` do not satisfy relation (3). -/
theorem classical_mul_sub_ne :
    posMat * (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ⟦X⟧) - !![0, 0; 1, 0] * posMat ≠
      sinhEval (cartanMat 1) := fun h => by
  rw [sinhEval_cartanMat_one] at h
  have h1 := congrFun (congrFun h 0) 0
  simp [posMat] at h1
  exact kappa_ne_one h1.symm

/-- The exponential `e^{s h · diag(1, -1)}` is `diag(e^{s h}, e^{-s h})`. -/
theorem expEval_cartanMat_one (s : ℂ) :
    expEval s (cartanMat 1) = !![rescale s (exp ℂ), 0; 0, rescale (-s) (exp ℂ)] := by
  rw [cartanMat, expEval_diagonal]
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp

/-- In the vector representation `X⁺ e^{s h · diag(1, -1)} = e^{-s h} X⁺`. -/
theorem posMat_mul_expEval (s : ℂ) :
    posMat * expEval s (cartanMat 1) = rescale (-s) (exp ℂ) • posMat := by
  rw [expEval_cartanMat_one]
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [posMat]

/-- In the vector representation `e^{s h · diag(1, -1)} X⁺ = e^{s h} X⁺`. -/
theorem expEval_mul_posMat (s : ℂ) :
    expEval s (cartanMat 1) * posMat = rescale s (exp ℂ) • posMat := by
  rw [expEval_cartanMat_one]
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [posMat]

/-- Two power series whose multiples of the matrix of `X⁺` agree are equal. -/
theorem smul_posMat_injective {a b : ℂ⟦X⟧} (h : a • posMat = b • posMat) : a = b := by
  have h1 := congrFun (congrFun h 0) 1
  simpa [posMat] using h1

/-- The coefficient of `h` in `e^{s h}` is `s`. -/
theorem coeff_one_rescale_exp (s : ℂ) : coeff 1 (rescale s (exp ℂ)) = s := by
  rw [coeff_rescale, coeff_exp]
  simp

/-- The two candidate values `X⁺ e^{t h H} + e^{-t h H} X⁺` of the product of the tensor factors,
for `t = 1/4` and `t = -1/4`, differ in the vector representation. -/
theorem posMat_mul_expEval_add_ne :
    posMat * expEval (1 / 4) (cartanMat 1) + expEval (-(1 / 4)) (cartanMat 1) * posMat ≠
      posMat * expEval (-(1 / 4)) (cartanMat 1) + expEval (1 / 4) (cartanMat 1) * posMat :=
  fun h => by
    rw [posMat_mul_expEval, expEval_mul_posMat, posMat_mul_expEval, expEval_mul_posMat,
      ← add_smul, ← add_smul] at h
    have h1 := congrArg (coeff 1) (smul_posMat_injective h)
    rw [map_add, map_add, coeff_one_rescale_exp, coeff_one_rescale_exp] at h1
    norm_num at h1

end SlTwo

/-- In `ℂ⟦X⟧` the series `2 sinh(h x / 2) / h` is `x` times a unit, so it vanishes only at
`x = 0`. -/
theorem sinhEval_eq_zero_iff {x : ℂ⟦X⟧} : sinhEval x = 0 ↔ x = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, sinhEval_zero]⟩
  set g : ℕ → ℂ⟦X⟧ := fun n =>
    if Even n then (C (((2 : ℂ) ^ n * (n + 1).factorial)⁻¹) : ℂ⟦X⟧) • x ^ n else 0 with hg
  have e1 : sinhEval x = x * Hadic.hsum (X : ℂ⟦X⟧) g := by
    rw [sinhEval, Hadic.mul_hsum]
    refine Hadic.hsum_congr _ fun n => ?_
    simp only [hg]
    split_ifs
    · rw [mul_smul_comm, pow_succ']
    · rw [mul_zero]
  have e2 : Hadic.hsum (X : ℂ⟦X⟧) g =
      1 + (X : ℂ⟦X⟧) • Hadic.hsum (X : ℂ⟦X⟧) fun n => g (n + 1) := by
    rw [Hadic.hsum_succ]
    simp [hg]
  rw [e1, e2] at h
  rcases mul_eq_zero.1 h with h0 | h0
  · exact h0
  · exfalso
    have h1 := congrArg (constantCoeff (R := ℂ)) h0
    simp at h1

end quantizedEnveloping

end QuantumGroup
