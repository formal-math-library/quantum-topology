/-
The complexification of a real algebra.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The complexification of a real algebra

An element of the complexification `ℂ ⊗ A` of a real algebra `A` is a sum `a + i b` with unique real
and imaginary parts `a` and `b` in `A`.

## Main definitions

* `Published5.ComplexTensor.re`, `Published5.ComplexTensor.im`: the real and imaginary part.
-/

open TensorProduct

noncomputable section

namespace Published5.ComplexTensor

variable {A B : Type*} [Ring A] [Algebra ℝ A] [Ring B] [Algebra ℝ B]

/-- The real part of an element of the complexification. -/
def re : ℂ ⊗[ℝ] A →ₗ[ℝ] A :=
  (TensorProduct.lid ℝ A).toLinearMap ∘ₗ LinearMap.rTensor A Complex.reLm

/-- The imaginary part of an element of the complexification. -/
def im : ℂ ⊗[ℝ] A →ₗ[ℝ] A :=
  (TensorProduct.lid ℝ A).toLinearMap ∘ₗ LinearMap.rTensor A Complex.imLm

@[simp]
theorem re_tmul (c : ℂ) (a : A) : re (c ⊗ₜ[ℝ] a) = c.re • a := rfl

@[simp]
theorem im_tmul (c : ℂ) (a : A) : im (c ⊗ₜ[ℝ] a) = c.im • a := rfl

theorem eq_re_add_im (z : ℂ ⊗[ℝ] A) : z = 1 ⊗ₜ re z + Complex.I ⊗ₜ im z := by
  induction z with
  | zero => simp
  | tmul c a =>
    rw [re_tmul, im_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul, ← add_tmul]
    congr 1
    simp
  | add z w hz hw =>
    conv_lhs => rw [hz, hw]
    simp only [map_add, tmul_add]
    abel

theorem ext {z w : ℂ ⊗[ℝ] A} (h : re z = re w) (h' : im z = im w) : z = w := by
  rw [eq_re_add_im z, eq_re_add_im w, h, h']

theorem re_map (f : A →ₐ[ℝ] B) (z : ℂ ⊗[ℝ] A) :
    re (Algebra.TensorProduct.map (AlgHom.id ℂ ℂ) f z) = f (re z) := by
  induction z with
  | zero => simp
  | tmul c a => simp
  | add z w hz hw => simp only [map_add, hz, hw]

theorem im_map (f : A →ₐ[ℝ] B) (z : ℂ ⊗[ℝ] A) :
    im (Algebra.TensorProduct.map (AlgHom.id ℂ ℂ) f z) = f (im z) := by
  induction z with
  | zero => simp
  | tmul c a => simp
  | add z w hz hw => simp only [map_add, hz, hw]

end Published5.ComplexTensor
