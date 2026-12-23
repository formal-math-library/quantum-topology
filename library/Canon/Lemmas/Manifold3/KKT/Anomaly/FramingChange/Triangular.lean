/-
Triangular changes of frame.
-/
import Canon.Lemmas.Manifold3.KKT.Anomaly.FramingChange.MaurerCartan
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Triangular changes of frame

For a change of frame `g` whose matrix is triangular for one order of the basis, the form
`tr (a ∧ a ∧ a)` of `a = g⁻¹ dg` vanishes: the diagonal of a product of triangular matrices is
the product of the diagonals, and these commute.

* `Manifold3.KKT.cubeTraceForm_eq_zero_of_blockTriangular`: the vanishing.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Module Manifold Matrix
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold3.KKT

/-- The matrix of an endomorphism in the standard basis. -/
def endMatrix : EndThree ≃ₐ[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
  (Module.End.toContinuousLinearMap VecThree (𝕜 := ℝ)).symm.trans
    (LinearMap.toMatrixAlgEquiv (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis)

/-- The matrix has the coordinates of the images of the basis as columns. -/
theorem endMatrix_apply (X : EndThree) (i j : Fin 3) :
    endMatrix X i j = X (EuclideanSpace.single j 1) i := by
  show LinearMap.toMatrixAlgEquiv _ (X : VecThree →ₗ[ℝ] VecThree) i j = _
  rw [LinearMap.toMatrixAlgEquiv_apply]
  simp

/-- The trace is the sum of the diagonal. -/
theorem traceThree_eq_sum (X : EndThree) : traceThree X = ∑ i, endMatrix X i i := by
  rw [clmTrace_apply, LinearMap.trace_eq_matrix_trace ℝ
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
  rfl

/-- The diagonal of a product of triangular matrices is the product of the diagonals. -/
theorem diag_mul_of_blockTriangular {n α R : Type*} [Fintype n] [DecidableEq n] [LinearOrder α]
    [NonUnitalNonAssocSemiring R] {A B : Matrix n n R} {b : n → α} (hb : Function.Injective b)
    (hA : A.BlockTriangular b) (hB : B.BlockTriangular b) (i : n) :
    (A * B) i i = A i i * B i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro k _ hk
    rcases lt_trichotomy (b k) (b i) with h | h | h
    · rw [hA h, zero_mul]
    · exact absurd (hb h) hk
    · rw [hB h, mul_zero]
  · simp

/-- The inverse of an invertible triangular endomorphism is triangular. -/
theorem blockTriangular_ringInverse {X : EndThree} (hX : IsUnit X) {α : Type*} [LinearOrder α]
    {b : Fin 3 → α} (h : (endMatrix X).BlockTriangular b) :
    (endMatrix (Ring.inverse X)).BlockTriangular b := by
  let := (hX.map endMatrix).invertible
  rw [← Matrix.inv_eq_left_inv (A := endMatrix X) (B := endMatrix (Ring.inverse X))
    (by rw [← map_mul, Ring.inverse_mul_cancel X hX, map_one])]
  exact Matrix.blockTriangular_inv_of_blockTriangular h

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {g : M → EndThree} {α : Type*} [LinearOrder α] {b : Fin 3 → α}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The Maurer–Cartan form of a triangular change is triangular. -/
theorem blockTriangular_maurerCartan {x : M}
    (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, EndThree) g x) (hx : Function.Bijective (g x))
    (htri : ∀ y, (endMatrix (g y)).BlockTriangular b) (v : TangentSpace (𝓡 3) x) :
    (endMatrix (maurerCartan g x v)).BlockTriangular b := by
  rw [maurerCartan_apply, map_mul]
  refine (blockTriangular_ringInverse (isUnit_of_bijective hx) (htri x)).mul fun i j hij => ?_
  let L : EndThree →L[ℝ] ℝ := (EuclideanSpace.proj i).comp
    (ContinuousLinearMap.apply ℝ VecThree (EuclideanSpace.single j 1))
  have hz : (fun y => L (g y)) = fun _ => (0 : ℝ) :=
    funext fun y => (endMatrix_apply (g y) i j).symm.trans (htri y hij)
  have hd := (L.hasFDerivAt.hasMFDerivAt.comp x hg.hasMFDerivAt).mfderiv
  rw [show L ∘ g = fun y => L (g y) from rfl, hz, mfderiv_const] at hd
  rw [endMatrix_apply]
  exact (congrArg (fun T => T v) hd).symm

omit [IsManifold (𝓡 3) ∞ M] in
/-- **Triangular changes have vanishing three-form.** -/
theorem cubeTraceForm_eq_zero_of_blockTriangular {x : M}
    (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, EndThree) g x) (hx : Function.Bijective (g x))
    (hb : Function.Injective b) (htri : ∀ y, (endMatrix (g y)).BlockTriangular b) :
    cubeTraceForm g x = 0 := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  refine (cubeTraceForm_apply g x v).trans ?_
  show _ = (0 : ℝ)
  have htr : ∀ e : Equiv.Perm (Fin 3),
      traceThree (maurerCartan g x (v (e 0)) * maurerCartan g x (v (e 1)) *
        maurerCartan g x (v (e 2))) =
      ∑ i, ∏ k, endMatrix (maurerCartan g x (v k)) i i := by
    intro e
    rw [traceThree_eq_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have ht := fun w => blockTriangular_maurerCartan hg hx htri w
    rw [map_mul, map_mul, diag_mul_of_blockTriangular hb ((ht _).mul (ht _)) (ht _),
      diag_mul_of_blockTriangular hb (ht _) (ht _),
      ← Equiv.prod_comp e, Fin.prod_univ_three]
  simp only [htr, ← Finset.sum_mul]
  have hsum : ∑ e : Equiv.Perm (Fin 3), (Equiv.Perm.sign e : ℤ) = 0 := by decide
  rw [← Int.cast_sum, hsum, Int.cast_zero, zero_mul]

end Manifold3.KKT

end
