import Canon.Other.Proofs.Category.BasedRing.Basic
import Mathlib.Algebra.Algebra.Spectrum.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Frobenius–Perron dimensions in based rings, and gradings

For a ring with a finite `ℤ₊`-basis the Frobenius–Perron dimension of a basis element is the
largest non-negative eigenvalue of the matrix of left multiplication by it; it is extended
additively to the whole ring. The main properties, among them that it is a ring homomorphism on a
fusion ring, are proved in `Canon.Lemmas.Category.BasedRing.FPDim`.

## Main definitions

* `Canon.BasedRing.fpDim`, `Canon.BasedRing.fpDimTotal`;
* `Canon.BasedRing.IsIntegral`, `Canon.BasedRing.IsWeaklyIntegral`;
* `Canon.BasedRing.IsGrading`, `Canon.BasedRing.IsFaithfulGrading`.
-/

noncomputable section

namespace Canon.BasedRing

open Module

variable {ι A : Type*} [Ring A]

/-- The matrix of left multiplication by `x` in the basis `b`, with real entries. -/
def realLeftMulMatrix [Fintype ι] [DecidableEq ι] (b : Basis ι ℤ A) (x : A) :
    Matrix ι ι ℝ :=
  (Algebra.leftMulMatrix b x).map (↑)

/-- The Frobenius–Perron dimension, as an additive map to the real numbers. Its value at a basis
element is the largest non-negative eigenvalue of the matrix of left multiplication by that
element.


-/
def fpDim [Finite ι] (b : Basis ι ℤ A) : A →ₗ[ℤ] ℝ :=
  letI := Fintype.ofFinite ι
  letI := Classical.decEq ι
  b.constr ℤ fun i => sSup {μ : ℝ | 0 ≤ μ ∧ μ ∈ spectrum ℝ (realLeftMulMatrix b (b i))}

/-- The Frobenius–Perron dimension of the ring: the sum of the squares of the dimensions of the
basis elements, which is the dimension of the canonical regular element.


-/
def fpDimTotal [Finite ι] (b : Basis ι ℤ A) : ℝ :=
  ∑ᶠ i, fpDim b (b i) ^ 2

/-- A fusion ring is weakly integral when its Frobenius–Perron dimension is an integer.


-/
def IsWeaklyIntegral [Finite ι] (b : Basis ι ℤ A) : Prop :=
  ∃ n : ℤ, fpDimTotal b = n

/-- A fusion ring is integral when the Frobenius–Perron dimension of each element is an integer.


-/
protected def IsIntegral [Finite ι] (b : Basis ι ℤ A) : Prop :=
  ∀ x : A, ∃ n : ℤ, fpDim b x = n

/-- A grading by a group `G`: a partition of the basis, given by the function `deg` which assigns
to each basis element its part, such that a basis element occurring in a product of basis
elements of degrees `g` and `h` has degree `g * h`.

-/
structure IsGrading {G : Type*} [Group G] (b : Basis ι ℤ A) (deg : ι → G) : Prop where
  /-- Degrees multiply on products. -/
  deg_mul : ∀ i j k, b.repr (b i * b j) k ≠ 0 → deg k = deg i * deg j

/-- A grading is faithful when none of its components is empty.

-/
structure IsFaithfulGrading {G : Type*} [Group G] (b : Basis ι ℤ A) (deg : ι → G) : Prop
    extends IsGrading b deg where
  /-- Every degree occurs. -/
  surjective : Function.Surjective deg

theorem fpDim_basis [Fintype ι] [DecidableEq ι] (b : Basis ι ℤ A) (i : ι) :
    fpDim b (b i) =
      sSup {μ : ℝ | 0 ≤ μ ∧ μ ∈ spectrum ℝ (realLeftMulMatrix b (b i))} := by
  rw [fpDim, Basis.constr_basis]
  congr!

theorem fpDimTotal_eq_sum [Fintype ι] (b : Basis ι ℤ A) :
    fpDimTotal b = ∑ i, fpDim b (b i) ^ 2 :=
  finsum_eq_sum_of_fintype _

end Canon.BasedRing
