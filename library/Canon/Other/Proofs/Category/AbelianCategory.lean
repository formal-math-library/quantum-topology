import Mathlib.CategoryTheory.Abelian.Basic

/-!
# Being abelian, as a property of a preadditive category

Mathlib's `Abelian` carries the preadditive structure. We record the remaining axioms as a
property of a given preadditive category, so that it can be imposed on a bundled linear category
without a second preadditive structure.
-/

universe v u

namespace Canon

open CategoryTheory Limits

/-- A preadditive category is abelian if it has finite products, kernels and cokernels and every
monomorphism and every epimorphism is normal.

-/
class IsAbelianCategory (C : Type u) [Category.{v} C] [Preadditive C] : Prop
    extends IsNormalMonoCategory C, IsNormalEpiCategory C where
  hasFiniteProducts : HasFiniteProducts C
  hasKernels : HasKernels C
  hasCokernels : HasCokernels C

/-- The abelian structure of an abelian preadditive category, with the given preadditive
structure. -/
@[instance_reducible]
noncomputable def IsAbelianCategory.abelian {C : Type u} [Category.{v} C] [P : Preadditive C]
    (h : IsAbelianCategory C) : Abelian C where
  toPreadditive := P
  toIsNormalMonoCategory := h.toIsNormalMonoCategory
  toIsNormalEpiCategory := h.toIsNormalEpiCategory
  has_finite_products := h.hasFiniteProducts
  has_kernels := h.hasKernels
  has_cokernels := h.hasCokernels

end Canon
