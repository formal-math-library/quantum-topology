/-
Sums of dimensions weighted by fusion multiplicities in a braided fusion category.
-/
import Canon.Lemmas.Semisimple.Fusion
import Canon.Lemmas.TensorCat.Premodular
import Canon.Lemmas.TensorCat.RibbonDimSum
import Canon.Lemmas.TensorCat.RibbonScalarDim

/-!
# Dimensions and fusion multiplicities

Let `C` be a braided fusion category over an algebraically closed field `k` with a ribbon
structure `θ`, let `d` be the dimension with respect to `θ`, and let `S a` be a simple object
in each class `a` of simple objects. Write `N_{p,Y}^Z` for the dimension of the space of
morphisms `S p ⊗ Y ⟶ Z`.

* `TensorCat.sum_finrank_tensor_hom_mul_ribbonScalarDim`: `∑_p N_{p,Y}^Z d(S p) = d(Z) d(Y)`.
  The morphisms `S p ⊗ Y ⟶ Z` are the morphisms `S p ⟶ Z ⊗ Y*`, the dimension is additive
  over the simple summands of `Z ⊗ Y*` and multiplicative, and `d(Y*) = d(Y)`.
* `TensorCat.sum_sum_finrank_tensor_hom_mul_ribbonScalarDim`:
  `∑_{p,r} N_{p,r}^Z d(S p) d(S r) = (∑_a d(S a)²) d(Z)`.
-/

open CategoryTheory MonoidalCategory Module

universe w v u

namespace TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [IsFusion k C]
  {θ : 𝟭 C ≅ 𝟭 C} [Fintype (SimpleClass C)]

/-- In a braided fusion category over an algebraically closed field with a ribbon structure,
`∑_p dim Hom(S p ⊗ Y, Z) d(S p) = d(Z) d(Y)`, the sum over the classes `p` of simple objects
with a simple object `S p` in each. -/
theorem sum_finrank_tensor_hom_mul_ribbonScalarDim (hθ : IsRibbon θ) {S : SimpleClass C → C}
    (hS : ∀ a, Nonempty (S a ≅ a.out)) (Y Z : C) :
    ∑ p : SimpleClass C, (finrank k (S p ⊗ Y ⟶ Z) : k) * ribbonScalarDim k θ (S p) =
      ribbonScalarDim k θ Z * ribbonScalarDim k θ Y := by
  have hU := IsTensor.unit_end (k := k) (C := C)
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have hY : ribbonScalarDim k θ (Yᘁ : C) = ribbonScalarDim k θ Y :=
    congrArg (endScalar k) (ribbonDim_eq_of_exactPairing hθ Y (Yᘁ : C))
  rw [← hY, ← hθ.1.ribbonScalarDim_tensor k hU, ribbonScalarDim_eq_sum k θ (Z ⊗ (Yᘁ : C))]
  refine Finset.sum_congr rfl fun p _ => ?_
  obtain ⟨e⟩ := hS p
  rw [ribbonScalarDim_eq_of_iso k θ e,
    (Semisimple.tensorRightHomLinearEquiv (k := k) (S p) Y (Yᘁ : C) Z).finrank_eq,
    (Linear.homCongr k e (Iso.refl (Z ⊗ (Yᘁ : C)))).finrank_eq]

/-- In a braided fusion category over an algebraically closed field with a ribbon structure,
`∑_{p,r} dim Hom(S p ⊗ S r, Z) d(S p) d(S r) = (∑_a d(S a)²) d(Z)`, the sums over the classes
of simple objects with a simple object `S a` in each class `a`. -/
theorem sum_sum_finrank_tensor_hom_mul_ribbonScalarDim (hθ : IsRibbon θ)
    {S : SimpleClass C → C} (hS : ∀ a, Nonempty (S a ≅ a.out)) (Z : C) :
    ∑ p : SimpleClass C, ∑ r : SimpleClass C,
        (finrank k (S p ⊗ S r ⟶ Z) : k) *
          (ribbonScalarDim k θ (S p) * ribbonScalarDim k θ (S r)) =
      (∑ a : SimpleClass C, ribbonScalarDim k θ (S a) ^ 2) * ribbonScalarDim k θ Z := by
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  have h := sum_finrank_tensor_hom_mul_ribbonScalarDim k hθ hS (S r) Z
  calc ∑ p : SimpleClass C, (finrank k (S p ⊗ S r ⟶ Z) : k) *
          (ribbonScalarDim k θ (S p) * ribbonScalarDim k θ (S r))
      = (∑ p : SimpleClass C, (finrank k (S p ⊗ S r ⟶ Z) : k) * ribbonScalarDim k θ (S p)) *
          ribbonScalarDim k θ (S r) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun p _ => (mul_assoc _ _ _).symm
    _ = ribbonScalarDim k θ (S r) ^ 2 * ribbonScalarDim k θ Z := by rw [h]; ring

end TensorCat
