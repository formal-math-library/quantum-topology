/-
Matrix valued functions with smooth entries on a manifold.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.Algebra.Monoid
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Matrices with smooth entries

A matrix valued function on a manifold is treated entry by entry: products and conjugate
transposes of matrices with smooth complex entries have smooth entries, and the derivative of a
product obeys the Leibniz rule.

## Main definition

* `Manifold.matrixDeriv I P x v`: the matrix of the derivatives of the entries of `P`.

## Main results

* `Manifold.contMDiffAt_matrix_mul`, `Manifold.contMDiffAt_matrix_conjTranspose`.
* `Manifold.matrixDeriv_mul`, `Manifold.matrixDeriv_conjTranspose`.
-/

open Matrix
open scoped Manifold ContDiff

namespace Manifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {k l m : Type} {n : ℕ∞ω}

/-- Products of matrices with smooth entries have smooth entries. -/
theorem contMDiffAt_matrix_mul [Fintype l] {P : M → Matrix k l ℂ} {Q : M → Matrix l m ℂ} {x : M}
    (hP : ∀ a b, ContMDiffAt I 𝓘(ℝ, ℂ) n (fun y => P y a b) x)
    (hQ : ∀ a b, ContMDiffAt I 𝓘(ℝ, ℂ) n (fun y => Q y a b) x) (a : k) (b : m) :
    ContMDiffAt I 𝓘(ℝ, ℂ) n (fun y => (P y * Q y) a b) x := by
  simp only [Matrix.mul_apply]
  exact ContMDiffAt.sum fun c _ => ((contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.contMDiffAt).comp x
    ((hP a c).prodMk_space (hQ c b))

/-- Conjugate transposes of matrices with smooth entries have smooth entries. -/
theorem contMDiffAt_matrix_conjTranspose {P : M → Matrix k l ℂ} {x : M}
    (hP : ∀ a b, ContMDiffAt I 𝓘(ℝ, ℂ) n (fun y => P y a b) x) (a : l) (b : k) :
    ContMDiffAt I 𝓘(ℝ, ℂ) n (fun y => (P y)ᴴ a b) x :=
  (Complex.conjCLE : ℂ →L[ℝ] ℂ).contMDiff.contMDiffAt.comp x (hP b a)

/-- The derivatives of the entries of a matrix valued function, in a direction. -/
noncomputable def matrixDeriv (I : ModelWithCorners ℝ E H) (P : M → Matrix k l ℂ) (x : M)
    (v : TangentSpace I x) : Matrix k l ℂ :=
  Matrix.of fun a b => (show ℂ from mfderiv I 𝓘(ℝ, ℂ) (fun y => P y a b) x v)

/-- The value of the matrix of derivatives. -/
theorem matrixDeriv_apply (P : M → Matrix k l ℂ) (x : M) (v : TangentSpace I x) (a : k) (b : l) :
    matrixDeriv I P x v a b = (show ℂ from mfderiv I 𝓘(ℝ, ℂ) (fun y => P y a b) x v) :=
  rfl

/-- Functions which agree near a point have the same derivatives. -/
theorem matrixDeriv_congr {P P' : M → Matrix k l ℂ} {x : M} (h : P =ᶠ[nhds x] P')
    (v : TangentSpace I x) : matrixDeriv I P x v = matrixDeriv I P' x v := by
  ext a b
  have e : (fun y => P y a b) =ᶠ[nhds x] fun y => P' y a b := h.fun_comp fun A => A a b
  exact congrArg (fun L : TangentSpace I x →L[ℝ] ℂ => L v) e.mfderiv_eq

/-- A constant has derivative zero. -/
theorem matrixDeriv_const (A : Matrix k l ℂ) (x : M) (v : TangentSpace I x) :
    matrixDeriv I (fun _ => A) x v = 0 := by
  ext a b
  rw [matrixDeriv_apply, mfderiv_const]
  rfl

/-- **The Leibniz rule for products of matrices.** -/
theorem matrixDeriv_mul [Fintype l] {P : M → Matrix k l ℂ} {Q : M → Matrix l m ℂ} {x : M}
    (hP : ∀ a b, MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y => P y a b) x)
    (hQ : ∀ a b, MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y => Q y a b) x) (v : TangentSpace I x) :
    matrixDeriv I (fun y => P y * Q y) x v =
      matrixDeriv I P x v * Q x + P x * matrixDeriv I Q x v := by
  ext a b
  have hprod : ∀ c, HasMFDerivAt I 𝓘(ℝ, ℂ) (fun y => P y a c * Q y c b) x
      ((show TangentSpace I x →L[ℝ] ℂ from P x a c •
          (show TangentSpace I x →L[ℝ] ℂ from mfderiv I 𝓘(ℝ, ℂ) (fun y => Q y c b) x)) +
        (show TangentSpace I x →L[ℝ] ℂ from Q x c b •
          (show TangentSpace I x →L[ℝ] ℂ from mfderiv I 𝓘(ℝ, ℂ) (fun y => P y a c) x))) :=
    fun c => (hP a c).hasMFDerivAt.mul (hQ c b).hasMFDerivAt
  have e : (fun y => (P y * Q y) a b) = ∑ c, fun y => P y a c * Q y c b := by
    funext y
    rw [Finset.sum_apply]
    rfl
  have h := HasMFDerivAt.sum (t := Finset.univ) fun c _ => hprod c
  rw [← e] at h
  refine ((congrArg (fun L : TangentSpace I x →L[ℝ] ℂ => L v) h.mfderiv).trans
    (_root_.sum_apply _ _ _)).trans ?_
  simp only [Matrix.add_apply, Matrix.mul_apply, matrixDeriv_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ =>
    (add_comm _ _).trans (congrArg₂ (· + ·) (mul_comm _ _) rfl)

/-- The derivative of the conjugate transpose. -/
theorem matrixDeriv_conjTranspose {P : M → Matrix k l ℂ} {x : M}
    (hP : ∀ a b, MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y => P y a b) x) (v : TangentSpace I x) :
    matrixDeriv I (fun y => (P y)ᴴ) x v = (matrixDeriv I P x v)ᴴ := by
  ext a b
  exact congrArg (fun L : TangentSpace I x →L[ℝ] ℂ => L v)
    ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.hasMFDerivAt.comp x (hP b a).hasMFDerivAt).mfderiv

/-- The derivative of the determinant of a two by two matrix. -/
theorem mfderiv_det_fin_two {P : M → Matrix (Fin 2) (Fin 2) ℂ} {x : M}
    (hP : ∀ a b, MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y => P y a b) x) (v : TangentSpace I x) :
    (show ℂ from mfderiv I 𝓘(ℝ, ℂ) (fun y => (P y).det) x v) =
      ((P x).adjugate * matrixDeriv I P x v).trace := by
  have h := ((hP 0 0).hasMFDerivAt.mul (hP 1 1).hasMFDerivAt).sub
    ((hP 0 1).hasMFDerivAt.mul (hP 1 0).hasMFDerivAt)
  have e : (fun y => (P y).det) =
      (fun y => P y 0 0) * (fun y => P y 1 1) - (fun y => P y 0 1) * fun y => P y 1 0 :=
    funext fun y => Matrix.det_fin_two (P y)
  rw [e]
  refine (congrArg (fun L : TangentSpace I x →L[ℝ] ℂ => L v) h.mfderiv).trans ?_
  simp only [adjugate_fin_two, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, neg_mul]
  have key : ∀ a b c d q r s t : ℂ,
      a * q + d * r - (b * s + c * t) = (d * r + -(b * s)) + (-(c * t) + a * q) := by
    intros; ring
  exact key _ _ _ _ _ _ _ _

end Manifold
