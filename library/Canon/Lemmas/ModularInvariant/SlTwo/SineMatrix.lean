import Canon.Lemmas.ModularInvariant.SlTwo.Invariant
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Mul

/-!
# Invariants on shifted labels as matrices

A function on the shifted labels `0 < a < k + 2` gives a matrix on the labels `0, …, k`. That of
an invariant commutes with every multiple of the matrix of the sine kernel.

## Main results

* `ModularInvariant.SlTwo.toMatrix_commute_sine`: commutation with the sine matrix.
* `ModularInvariant.SlTwo.ite_mem_mul_ite_mem`: products of indicators as blocks on shifted labels.
-/

open Finset Matrix

namespace ModularInvariant.SlTwo

/-- The matrix on the labels `0, …, k` of a function on shifted labels. -/
def toMatrix (k : ℕ) (z : ℕ → ℕ → ℤ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
  Matrix.of fun a b => (z (a + 1) (b + 1) : ℂ)

/-- Sums over labels and over shifted labels agree. -/
theorem sum_shift {M : Type*} [AddCommMonoid M] (k : ℕ) (f : ℕ → M) :
    ∑ c : Fin (k + 1), f (c + 1) = ∑ c ∈ Ioo 0 (k + 2), f c := by
  rw [Fin.sum_univ_eq_sum_range (fun i => f (i + 1)) (k + 1)]
  refine sum_nbij' (fun i => i + 1) (fun c => c - 1) ?_ ?_ ?_ ?_ (fun _ _ => rfl) <;>
    intro c hc <;> simp only [mem_range, mem_Ioo] at hc ⊢ <;> omega

/-- A product of two indicators of sets of labels is a block on shifted labels. -/
theorem ite_mem_mul_ite_mem (J K : Finset ℕ) (a b : ℕ) :
    (if a ∈ J then (1 : ℂ) else 0) * (if b ∈ K then 1 else 0) =
      (block (J.image (· + 1)) (K.image (· + 1)) (a + 1) (b + 1) : ℂ) := by
  by_cases ha : a ∈ J <;> by_cases hb : b ∈ K <;> simp [block, ha, hb]

/-- The matrix of an invariant commutes with every multiple of the sine matrix. -/
theorem toMatrix_commute_sine {k : ℕ} {z : ℕ → ℕ → ℤ} (h : IsInvariant (k + 2) z) (t : ℝ) :
    Commute (toMatrix k z) (Matrix.of fun a b : Fin (k + 1) =>
      ((t * Real.sin (Real.pi * (((a : ℕ) + 1) * ((b : ℕ) + 1)) / (k + 2)) : ℝ) : ℂ)) := by
  have hsn : ∀ a b : Fin (k + 1),
      Real.sin (Real.pi * (((a : ℕ) + 1) * ((b : ℕ) + 1)) / (k + 2)) =
        sn (k + 2) (((a + 1 : ℕ) : ℤ) * ((b + 1 : ℕ) : ℤ)) := fun a b => by simp [sn]
  ext a b
  have hc := h.comm (a + 1) (b + 1) (by omega) (by omega) (by omega) (by omega)
  simp only [Matrix.mul_apply, toMatrix, Matrix.of_apply, hsn]
  rw [sum_shift k (fun c => (z (a + 1) c : ℂ) * ((t *
      sn (k + 2) ((c : ℤ) * ((b + 1 : ℕ) : ℤ)) : ℝ) : ℂ)),
    sum_shift k (fun c => ((t *
      sn (k + 2) (((a + 1 : ℕ) : ℤ) * (c : ℤ)) : ℝ) : ℂ) * (z c (b + 1) : ℂ))]
  have := congrArg (fun x : ℝ => (t : ℂ) * (x : ℂ)) hc.symm
  simp only [Complex.ofReal_sum, mul_sum, Complex.ofReal_mul, Complex.ofReal_intCast] at this
  refine Eq.trans ?_ (this.trans ?_) <;> exact sum_congr rfl fun c _ => by push_cast; ring

end ModularInvariant.SlTwo
