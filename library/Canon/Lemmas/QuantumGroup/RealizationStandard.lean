/-
Standard realizations of nonsingular Cartan matrices and of affine `A₁`.
-/
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Canon.Lemmas.QuantumGroup.CartanRank
import Canon.QuantumGroup.Realization

/-!
# Standard realizations

* `Realization.ofDetNeZero`: for a Cartan datum with nonsingular Cartan matrix (finite type),
  the realization on `ℂ^I` whose simple coroots are the coordinate vectors and whose `j`-th
  simple root is the `j`-th column of the Cartan matrix, read as a linear form.
* `Realization.affineSpace`: a realization of the affine Cartan matrix `A₁⁽¹⁾` on `ℂ³`.

These serve as examples in tests and counter-proofs of the notions built on realizations.
-/

namespace QuantumGroup

namespace Realization

open Module

section Nonsingular

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The standard realization of a Cartan datum with nonsingular Cartan matrix on `ℂ^I`: the
simple coroots are the coordinate vectors and the `j`-th simple root is the linear form
`x ↦ ∑ i, a i j * x i`. -/
noncomputable def ofDetNeZero (C : CartanDatum I)
    (hdet : (C.cartan.map (Int.cast : ℤ → ℂ)).det ≠ 0) : Realization C (I → ℂ) where
  root := fun j => ∑ i, (C.cartan i j : ℂ) • LinearMap.proj i
  coroot := fun i => Pi.single i 1
  linearIndependent_root := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hmul : (C.cartan.map (Int.cast : ℤ → ℂ)).mulVec c = 0 := by
      ext i
      have := LinearMap.congr_fun hc (Pi.single i 1)
      simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
        Pi.single_apply, smul_eq_mul, LinearMap.zero_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply]
      rw [← this]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hc0 : c = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hmul
    intro i
    rw [hc0]
    rfl
  linearIndependent_coroot := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have := congrFun hc i
    simpa [Finset.sum_apply, Pi.single_apply] using this
  root_coroot := by
    intro i j
    simp [Pi.single_apply]
  rank_add_rank := by
    rw [Matrix.rank_of_det_ne_zero hdet, rank_fun']
    push_cast
    ring

/-- The simple coroots of the standard realization are the coordinate vectors. -/
@[simp]
theorem ofDetNeZero_coroot (C : CartanDatum I)
    (hdet : (C.cartan.map (Int.cast : ℤ → ℂ)).det ≠ 0) (i : I) :
    (ofDetNeZero C hdet).coroot i = Pi.single i 1 :=
  rfl

/-- The simple roots of the standard realization are the columns of the Cartan matrix. -/
theorem ofDetNeZero_root_apply (C : CartanDatum I)
    (hdet : (C.cartan.map (Int.cast : ℤ → ℂ)).det ≠ 0) (j : I) (x : I → ℂ) :
    (ofDetNeZero C hdet).root j x = ∑ i, (C.cartan i j : ℂ) * x i := by
  simp [ofDetNeZero]

end Nonsingular

section Examples

/-- The Cartan matrix of type `A₁` is nonsingular over the complex numbers. -/
theorem det_typeA_one_ne_zero :
    ((CartanDatum.typeA 1).cartan.map (Int.cast : ℤ → ℂ)).det ≠ 0 := by
  simp [CartanDatum.typeA, CartanDatum.ofSymm, CartanMatrix.A, Matrix.det_unique]

/-- The Cartan matrix of type `B₂` is nonsingular over the complex numbers. -/
theorem det_typeB2_ne_zero : (CartanDatum.typeB2.cartan.map (Int.cast : ℤ → ℂ)).det ≠ 0 := by
  simp [CartanDatum.typeB2, CartanMatrix.B, Matrix.det_fin_two]
  norm_num

/-- A realization of the affine Cartan matrix `A₁⁽¹⁾` on `ℂ³`: the simple coroots are the first
two coordinate vectors and the simple roots are the linear forms `(2, -2, 1)` and
`(-2, 2, 0)`. -/
noncomputable def affineSpace : Realization CartanDatum.affineA1 (Fin 3 → ℂ) where
  root := ![(2 : ℂ) • LinearMap.proj 0 - (2 : ℂ) • LinearMap.proj 1 + LinearMap.proj 2,
    (2 : ℂ) • LinearMap.proj 1 - (2 : ℂ) • LinearMap.proj 0]
  coroot := ![Pi.single 0 1, Pi.single 1 1]
  linearIndependent_root := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h2 := LinearMap.congr_fun hc (Pi.single 2 1)
    have h0 := LinearMap.congr_fun hc (Pi.single 0 1)
    simp [Fin.sum_univ_two] at h2 h0
    intro i
    fin_cases i
    · simpa using h2
    · simp [h2] at h0
      simpa using h0
  linearIndependent_coroot := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    simp [Fin.sum_univ_two] at h0 h1
    intro i
    fin_cases i
    · simpa using h0
    · simpa using h1
  root_coroot := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [CartanDatum.affineA1, CartanDatum.ofSymm]
  rank_add_rank := by
    rw [CartanDatum.rank_affineA1, rank_fin_fun]
    norm_num

end Examples

end Realization

end QuantumGroup
