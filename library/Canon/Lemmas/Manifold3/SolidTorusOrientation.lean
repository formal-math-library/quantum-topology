/-
The standard orientation of the space `ℝ × ℂ` which parametrizes solid tori.
-/
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Orientation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Determinant

/-!
# The standard orientation of `ℝ × ℂ`

A solid torus in a 3-manifold is parametrized by `ℝ × ℂ`: the first coordinate runs along the
core and the second one is the coordinate of a meridian disc.  This file fixes the orientation of
the real vector space `ℝ × ℂ` used for such parametrizations, and computes determinants of
endomorphisms of `ℝ × ℂ` in the coordinates `(t, x + i y)`.
-/

open Module

noncomputable section

namespace Manifold3

/-- The real vector space `ℝ × ℂ` has dimension three. -/
theorem finrank_real_prod_complex : finrank ℝ (ℝ × ℂ) = 3 := by
  simp [Module.finrank_prod, Complex.finrank_real_complex]

/-- The standard orientation of `ℝ × ℂ`: the one of the ordered basis `(1, 0)`, `(0, 1)`,
`(0, i)`, that is the direction of the line followed by the counterclockwise orientation of the
plane. -/
def stdOrientationRealComplex : _root_.Orientation ℝ (ℝ × ℂ) (Fin (finrank ℝ (ℝ × ℂ))) :=
  (((Basis.singleton (Fin 1) ℝ).prod Complex.basisOneI).reindex
    (finSumFinEquiv.trans (finCongr finrank_real_prod_complex.symm))).orientation

/-- The ordered basis `(1, 0)`, `(0, 1)`, `(0, i)` of `ℝ × ℂ`. -/
def realComplexBasis : Basis (Fin 3) ℝ (ℝ × ℂ) :=
  ((Basis.singleton (Fin 1) ℝ).prod Complex.basisOneI).reindex finSumFinEquiv

/-- The first vector of the basis is `(1, 0)`. -/
theorem realComplexBasis_zero : realComplexBasis 0 = (1, 0) := by
  have h : (finSumFinEquiv (m := 1) (n := 2)).symm 0 = Sum.inl 0 := by
    rw [Equiv.symm_apply_eq]; rfl
  simp [realComplexBasis, h]

/-- The second vector of the basis is `(0, 1)`. -/
theorem realComplexBasis_one : realComplexBasis 1 = (0, 1) := by
  have h : (finSumFinEquiv (m := 1) (n := 2)).symm 1 = Sum.inr 0 := by
    rw [Equiv.symm_apply_eq]; rfl
  simp [realComplexBasis, h]

/-- The third vector of the basis is `(0, i)`. -/
theorem realComplexBasis_two : realComplexBasis 2 = (0, Complex.I) := by
  have h : (finSumFinEquiv (m := 1) (n := 2)).symm 2 = Sum.inr 1 := by
    rw [Equiv.symm_apply_eq]; rfl
  simp [realComplexBasis, h]

/-- The standard orientation of `ℝ × ℂ` is the orientation of the ordered basis `(1, 0)`, `(0, 1)`,
`(0, i)`. -/
theorem stdOrientationRealComplex_eq :
    stdOrientationRealComplex =
      (realComplexBasis.reindex (finCongr finrank_real_prod_complex.symm)).orientation := by
  unfold stdOrientationRealComplex realComplexBasis
  congr 1
  apply Basis.eq_of_apply_eq
  intro i
  simp [Basis.reindex_apply]

/-- The first coordinate of a vector of `ℝ × ℂ` in the basis `(1, 0)`, `(0, 1)`, `(0, i)`. -/
theorem realComplexBasis_repr_zero (x : ℝ × ℂ) : realComplexBasis.repr x 0 = x.1 := by
  have h : (finSumFinEquiv (m := 1) (n := 2)).symm 0 = Sum.inl 0 := by
    rw [Equiv.symm_apply_eq]; rfl
  simp [realComplexBasis, h]

/-- The second coordinate of a vector of `ℝ × ℂ` in the basis `(1, 0)`, `(0, 1)`, `(0, i)`. -/
theorem realComplexBasis_repr_one (x : ℝ × ℂ) : realComplexBasis.repr x 1 = x.2.re := by
  have h : (finSumFinEquiv (m := 1) (n := 2)).symm 1 = Sum.inr 0 := by
    rw [Equiv.symm_apply_eq]; rfl
  simp [realComplexBasis, h]

/-- The third coordinate of a vector of `ℝ × ℂ` in the basis `(1, 0)`, `(0, 1)`, `(0, i)`. -/
theorem realComplexBasis_repr_two (x : ℝ × ℂ) : realComplexBasis.repr x 2 = x.2.im := by
  have h : (finSumFinEquiv (m := 1) (n := 2)).symm 2 = Sum.inr 1 := by
    rw [Equiv.symm_apply_eq]; rfl
  simp [realComplexBasis, h]

/-- The determinant of a linear endomorphism of `ℝ × ℂ` in the coordinates `(t, x + i y)`. -/
theorem det_eq_det_matrix (f : (ℝ × ℂ) →ₗ[ℝ] (ℝ × ℂ)) :
    LinearMap.det f = Matrix.det (Matrix.of fun i j : Fin 3 =>
      realComplexBasis.repr (f (realComplexBasis j)) i) := by
  rw [← LinearMap.det_toMatrix realComplexBasis]
  congr 1
  ext i j
  simp [LinearMap.toMatrix_apply]

end Manifold3
