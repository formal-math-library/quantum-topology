/-
Representations of rank greater than one of the fundamental group of the boundary of a triangle.
-/
import Canon.Lemmas.Triangulation.HollowTriangle
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Representations of the boundary of a triangle by powers of a matrix

The fundamental group of the boundary of a triangle is infinite cyclic.  The representations by
scalar matrices of `Canon.Lemmas.Triangulation.HollowTriangle` cannot tell a matrix from its
transpose.  Here the loop of winding number `m` acts by the `m`-th power of any invertible matrix
`U`.

* `AbstractSimplicialComplex.hollowTriangleZPowersRep U`: the representation `m ↦ U ^ m`.
* `AbstractSimplicialComplex.shearUnit F`: the shear `!![1, 1; 0, 1]`, which is neither symmetric
  nor equal to its inverse, and `AbstractSimplicialComplex.hollowTriangleShearRep F`, its
  representation.
* `AbstractSimplicialComplex.cyclicUnit F`: the matrix of the cyclic permutation `eⱼ ↦ eⱼ₊₁` of
  three basis vectors, that is, of left multiplication by the generator on the group ring of the
  cyclic group of order three, and `AbstractSimplicialComplex.hollowTriangleCyclicRep F`: the
  regular representation of that quotient of the fundamental group.
-/

namespace AbstractSimplicialComplex

/-- The representation of the fundamental group of the boundary of a triangle in which the loop
of winding number `m` acts as the `m`-th power of the invertible matrix `U`. -/
noncomputable def hollowTriangleZPowersRep {F : Type*} [Field F] {k : ℕ}
    (U : Matrix.GeneralLinearGroup (Fin k) F) :
    FundamentalGroup hollowTriangle.stdRealization (hollowTriangle.vertex 0) →*
      Matrix.GeneralLinearGroup (Fin k) F :=
  (zpowersHom (Matrix.GeneralLinearGroup (Fin k) F) U).comp hollowTriangleWinding

/-- A loop of winding number `1` on the boundary of a triangle acts as `U` in the representation
by the powers of `U`. -/
theorem hollowTriangleZPowersRep_of_winding_one {F : Type*} [Field F] {k : ℕ}
    (U : Matrix.GeneralLinearGroup (Fin k) F)
    (g : FundamentalGroup hollowTriangle.stdRealization (hollowTriangle.vertex 0))
    (hg : hollowTriangleWinding g = Multiplicative.ofAdd 1) :
    hollowTriangleZPowersRep U g = U := by
  change zpowersHom (Matrix.GeneralLinearGroup (Fin k) F) U (hollowTriangleWinding g) = U
  rw [hg, zpowersHom_apply, toAdd_ofAdd, zpow_one]

/-- The shear `!![1, 1; 0, 1]` as an invertible matrix, with inverse `!![1, -1; 0, 1]`. -/
def shearUnit (F : Type*) [Field F] : Matrix.GeneralLinearGroup (Fin 2) F where
  val := !![1, 1; 0, 1]
  inv := !![1, -1; 0, 1]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The representation of the fundamental group of the boundary of a triangle in which the loop
of winding number `m` acts as the `m`-th power of the shear `!![1, 1; 0, 1]`. -/
noncomputable def hollowTriangleShearRep (F : Type*) [Field F] :
    FundamentalGroup hollowTriangle.stdRealization (hollowTriangle.vertex 0) →*
      Matrix.GeneralLinearGroup (Fin 2) F :=
  hollowTriangleZPowersRep (shearUnit F)

/-- A loop of winding number `1` on the boundary of a triangle acts as the shear
`!![1, 1; 0, 1]` in the shear representation. -/
theorem hollowTriangleShearRep_of_winding_one (F : Type*) [Field F]
    (g : FundamentalGroup hollowTriangle.stdRealization (hollowTriangle.vertex 0))
    (hg : hollowTriangleWinding g = Multiplicative.ofAdd 1) :
    (hollowTriangleShearRep F g : Matrix (Fin 2) (Fin 2) F) = !![1, 1; 0, 1] :=
  congrArg Units.val (hollowTriangleZPowersRep_of_winding_one (shearUnit F) g hg)

/-- The matrix of the cyclic permutation `e₀ ↦ e₁ ↦ e₂ ↦ e₀` of three basis vectors, as an
invertible matrix: its entry `(i, j)` is `1` when `i = j + 1` modulo three.  It is the matrix of
left multiplication by the generator on the group ring of the cyclic group of order three, in
the basis of the group elements. -/
def cyclicUnit (F : Type*) [Field F] : Matrix.GeneralLinearGroup (Fin 3) F where
  val := !![0, 0, 1; 1, 0, 0; 0, 1, 0]
  inv := !![0, 1, 0; 0, 0, 1; 1, 0, 0]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- The entries of the cyclic permutation matrix: `1` at `(j + 1, j)`, else `0`. -/
theorem cyclicUnit_apply (F : Type*) [Field F] (i j : Fin 3) :
    (cyclicUnit F : Matrix (Fin 3) (Fin 3) F) i j = if i = j + 1 then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

/-- The third power of the cyclic permutation matrix is the identity. -/
theorem cyclicUnit_pow_three (F : Type*) [Field F] : cyclicUnit F ^ 3 = 1 := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, Units.val_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cyclicUnit, pow_succ, Matrix.mul_apply, Fin.sum_univ_three]

/-- The regular representation of the quotient of order three of the fundamental group of the
boundary of a triangle: the loop of winding number `m` acts on the three basis vectors, the
elements of the cyclic group of order three, by the cyclic permutation `eⱼ ↦ eⱼ₊ₘ`. -/
noncomputable def hollowTriangleCyclicRep (F : Type*) [Field F] :
    FundamentalGroup hollowTriangle.stdRealization (hollowTriangle.vertex 0) →*
      Matrix.GeneralLinearGroup (Fin 3) F :=
  hollowTriangleZPowersRep (cyclicUnit F)

/-- The regular representation of the quotient of order three is trivial on the loops whose
winding number is a multiple of three. -/
theorem hollowTriangleCyclicRep_of_winding_three_mul (F : Type*) [Field F]
    (g : FundamentalGroup hollowTriangle.stdRealization (hollowTriangle.vertex 0)) (m : ℤ)
    (hg : hollowTriangleWinding g = Multiplicative.ofAdd (3 * m)) :
    hollowTriangleCyclicRep F g = 1 := by
  change zpowersHom (Matrix.GeneralLinearGroup (Fin 3) F) (cyclicUnit F)
    (hollowTriangleWinding g) = 1
  rw [hg, zpowersHom_apply, toAdd_ofAdd, zpow_mul]
  have h : cyclicUnit F ^ (3 : ℤ) = 1 := by
    rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast]
    exact cyclicUnit_pow_three F
  rw [h, one_zpow]

end AbstractSimplicialComplex
