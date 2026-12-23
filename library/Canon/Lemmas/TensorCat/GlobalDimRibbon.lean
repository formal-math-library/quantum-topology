import Canon.TensorCat.GlobalDim
import Canon.Lemmas.TensorCat.GlobalDimSpherical
import Canon.Lemmas.TensorCat.Premodular
import Canon.Lemmas.TensorCat.SquaredNormValues

/-!
# The global dimension of a ribbon fusion category

In a fusion category over an algebraically closed field with a ribbon structure `θ`, the
squared norm of a simple object is the square of its dimension, so the global dimension is
the sum of the squares of the dimensions of the simple objects.

* `TensorCat.IsRibbon.squaredNormOf_eq`: for a simple object `X` and any isomorphism
  `ψ : X ≅ Xᘁᘁ`, the scalar `d₊(ψ) d₋(ψ)` is `dim(X)^2`.
* `TensorCat.IsRibbon.squaredNorm_eq`: the squared norm of a simple object.
* `TensorCat.IsRibbon.globalDim_eq_sum`, `TensorCat.IsRibbon.globalDim_eq_premodularDim`: the
  global dimension.

The comparison of `ψ` with the isomorphism `u_X ∘ θ_X` is
`TensorCat.IsRibbon.endScalar_quantumTrace_mul_eq`.
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace TensorCat

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

variable [BraidedCategory C] [RightRigidCategory C] [IsAlgClosed k] [IsFusion k C]

/-- In a fusion category over an algebraically closed field with a ribbon structure `θ`, for
every isomorphism `ψ : X ≅ Xᘁᘁ` of a simple object with its double dual the product of the
quantum traces of `ψ` and of the dual of `ψ⁻¹` is the square of the dimension of `X`. -/
theorem IsRibbon.squaredNormOf_eq {θ : 𝟭 C ≅ 𝟭 C} (h : IsRibbon θ) {X : C} [Simple X]
    (ψ : X ≅ ((Xᘁ : C)ᘁ : C)) : squaredNormOf k ψ = ribbonScalarDim k θ X ^ 2 := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  rw [TensorCat.squaredNormOf_eq]
  exact h.endScalar_quantumTrace_mul_eq k IsTensor.unit_end
    (IsLocallyFinite.bijective_algebraMap_end k X) ψ

/-- In a fusion category over an algebraically closed field with a ribbon structure, the
squared norm of a simple object is the square of its dimension. -/
theorem IsRibbon.squaredNorm_eq {θ : 𝟭 C ≅ 𝟭 C} (h : IsRibbon θ) (X : C) [Simple X] :
    squaredNorm k X = ribbonScalarDim k θ X ^ 2 := by
  rw [squaredNorm_eq_squaredNormOf k X
    (PivotalCategoryB.isoOfLeftDualPairing (twistedPairing θ X))]
  exact h.squaredNormOf_eq k _

/-- The global dimension of a fusion category over an algebraically closed field with a
ribbon structure and finitely many classes of simple objects is the sum of the squares of the
dimensions of the simple objects. -/
theorem IsRibbon.globalDim_eq_sum [Fintype (SimpleClass C)] {θ : 𝟭 C ≅ 𝟭 C} (h : IsRibbon θ) :
    globalDim k C = ∑ a : SimpleClass C, ribbonScalarDim k θ a.out ^ 2 := by
  rw [globalDim_eq_finsum, finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun a _ => h.squaredNorm_eq k a.out

/-- The global dimension of a fusion category over an algebraically closed field with a
ribbon structure is its dimension as a pre-modular category. -/
theorem IsRibbon.globalDim_eq_premodularDim {θ : 𝟭 C ≅ 𝟭 C} (h : IsRibbon θ) :
    globalDim k C = premodularDim k θ := by
  rw [globalDim_eq_finsum, premodularDim, if_pos ⟨inferInstance, h⟩]
  exact finsum_congr fun a => h.squaredNorm_eq k a.out

end TensorCat
