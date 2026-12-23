import Canon.Lemmas.ZPlusRing.Examples

/-!
# A ring with a basis that is transitive on one side only

The ring of upper triangular integer matrices of size two, with the basis `E₁₁`,
`E₁₁ + E₁₂ + E₂₂`, `E₁₁ + E₁₂ + 2 E₂₂`, given by its table of structure constants
(`StructureConstants.skewTriangular`). Every basis element occurs in a right multiple of every
basis element by a basis element (`StructureConstants.skewTriangular_exists_repr_mul_ne_zero`),
while every left multiple of the first basis element by a basis element is the first basis
element (`StructureConstants.skewTriangular_repr_mul_basis_zero`). So the two halves of the
transitivity of a ring with a basis are independent.

The file imports Mathlib only, through `Canon.Lemmas.ZPlusRing.Examples`.
-/

namespace StructureConstants

/-- The ring of upper triangular integer matrices of size two with the basis `E₁₁`,
`E₁₁ + E₁₂ + E₂₂`, `E₁₁ + E₁₂ + 2 E₂₂`, by its structure constants. -/
def skewTriangular : StructureConstants (Fin 3) where
  c := ![![![1, 0, 0], ![0, 2, -1], ![0, 2, -1]],
         ![![1, 0, 0], ![-1, 3, -1], ![-2, 4, -1]],
         ![![1, 0, 0], ![-1, 2, 0], ![-2, 2, 1]]]
  u := ![1, -1, 1]
  assoc := by decide
  unit_mul := by decide
  mul_unit := by decide

/-- In the basis of `skewTriangular` every basis element occurs in a right multiple of every
basis element by a basis element. -/
theorem skewTriangular_exists_repr_mul_ne_zero (x z : Fin 3) :
    ∃ y, skewTriangular.basis.repr (skewTriangular.basis x * skewTriangular.basis y) z ≠ 0 := by
  have h : ∀ x z : Fin 3, ∃ y, skewTriangular.c x y z ≠ 0 := by decide
  obtain ⟨y, hy⟩ := h x z
  exact ⟨y, by rwa [basis_repr, basis_mul_basis]⟩

/-- In the basis of `skewTriangular` the second basis element occurs in no left multiple of the
first basis element by a basis element: all of these are the first basis element. -/
theorem skewTriangular_repr_mul_basis_zero (y : Fin 3) :
    skewTriangular.basis.repr (skewTriangular.basis y * skewTriangular.basis 0) 1 = 0 := by
  rw [basis_repr, basis_mul_basis]
  revert y
  decide

end StructureConstants
