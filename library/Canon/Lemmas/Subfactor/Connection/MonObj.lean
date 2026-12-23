/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Sector.MonObjOfBasis
import Canon.Lemmas.Subfactor.Connection.BigBasis
import Canon.Lemmas.Subfactor.Connection.Category

/-!
# The algebra structure of the product of a connection with its conjugate

Let `α` be a biunitary connection from a graph `K` to a graph `L`. The vertical strings
`α.basis` form a basis of the large algebra `α.Big` over the string algebra of `K`, along the
sector of the product `α ᾱ` of the connection with its conjugate: the coordinates of an element
are the expectations of its products with the adjoints of the dual family. The ring structure of
the large algebra therefore makes `α ᾱ` an algebra object of the category of the connections of
`K` to itself; its unit is the cup and its multiplication is the cap in the middle.

## Main definitions

* `Subfactor.Connection.monObj`: the algebra structure of `α ᾱ`.

## Main results

* `Subfactor.Connection.isBasis`: the vertical strings are a basis of the large algebra along the
  sector of `α ᾱ`.
-/

open Matrix CategoryTheory MonoidalCategory
open scoped ComplexConjugate

namespace Subfactor

namespace Connection

variable {K L : StringGraph} (α : Connection K L)

/-- The expectation of the large algebra is additive. -/
theorem expect_add (y z : α.Big) : α.expect (y + z) = α.expect y + α.expect z := by
  unfold expect
  rw [← smul_add, ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun f _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun f' _ => ?_
  rw [Big.coe_add, Matrix.add_apply, map_add, Matrix.add_apply, smul_add]

/-- The expectations of the products of the dual family with the basis are the entries of the
idempotent of the sector of `α ᾱ`. -/
theorem expect_star_basis_mul_basis_eq_sector (j k : (α.comp α.dual).E) :
    α.expect (star ((α.dim : ℂ) • α.basis j) * α.basis k) = (α.comp α.dual).sector 1 j k := by
  rw [expect_star_basis_mul_basis, sector_one, Matrix.diagonal_apply]

/-- The vertical strings form a basis of the large algebra over the string algebra of `K`, along
the sector of `α ᾱ`; the coordinates are the expectations of the products with the adjoints of
the dual family. -/
theorem isBasis : Sect.IsBasis ((ConnCat.toSect K).obj (α.comp α.dual)) α.ι α.basis
    fun j x => α.expect (star ((α.dim : ℂ) • α.basis j) * x) where
  coord_add j x y := by rw [mul_add, expect_add]
  coord_mul j x n := by rw [← mul_assoc, expect_mul_ι]
  expand := α.sum_basis_mul
  coord_basis := α.expect_star_basis_mul_basis_eq_sector
  map_mul_basis := α.ι_mul_basis

/-- The algebra structure of `α ᾱ` (unit: the cup; multiplication: the cap in the middle),
defined from the products of the basis of the large algebra. -/
noncomputable instance monObj : MonObj (C := ConnCat K) (α.comp α.dual) :=
  α.isBasis.monObjOfFunctor (ConnCat.toSect K) (α.comp α.dual)

end Connection

end Subfactor
