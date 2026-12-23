/-
The global dimension of a fusion category: independence of the duals, and the spherical case.
-/
import Canon.TensorCat.GlobalDim
import Canon.TensorCat.SemisimpleSpherical
import Canon.Lemmas.SquaredNorm.Fusion
import Canon.Lemmas.TensorCat.SimpleClassSum

/-!
# The global dimension: independence of the duals, and the spherical case

The squared norm of an object is the scalar `d₊ d₋` common to all its isomorphisms with the
double dual, and the global dimension is defined for fusion categories. The first lemmas unfold
these definitions.

* `TensorCat.squaredNorm_eq_of_forall`: the squared norm when all isomorphisms give one scalar.
* `TensorCat.squaredNorm_eq_squaredNormOf`: the squared norm of a simple object of a fusion
  category over an algebraically closed field, from any isomorphism with the double dual.
* `TensorCat.globalDim_eq_finsum`: the global dimension of a fusion category as a sum.

In a fusion category over an algebraically closed field with a spherical structure, the
squared norm of a simple object, which is defined without any pivotal structure, is the square
of its dimension. Hence the global dimension is the sum of the squares of the dimensions of the
simple objects.

* `TensorCat.squaredNorm_eq_scalarDim_sq`: the squared norm of a simple object.
* `TensorCat.globalDim_eq_categoryDim`: the global dimension.

That this sum is not zero in characteristic zero is
`CategoryTheory.PivotalCategoryB.categoryDim_out_ne_zero`.

Without a pivotal structure, the squared norm of a simple object is the product of its left and
right dimensions for any two-sided dual, so that neither it nor the global dimension depends on
the right duals chosen for the category.

* `TensorCat.squaredNorm_eq_mul_of_exactPairing`: the squared norm from any two-sided dual.
* `TensorCat.squaredNorm_eq_of_rightRigidCategory`,
  `TensorCat.globalDim_eq_of_rightRigidCategory`: independence of the right duals.
* `TensorCat.globalDim_eq_sum_of_complete`: the global dimension as a sum over a finite system
  of representatives of the simple objects with any two-sided duals.
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace TensorCat

section Unfold

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C]

/-- The scalar `d₊ d₋` computed with `ψ : X ≅ Xᘁᘁ` is the product of the quantum trace of `ψ`
and of that of the dual of `ψ⁻¹`. -/
theorem squaredNormOf_eq [IsFusion k C] {X : C} [Simple X] (ψ : X ≅ ((Xᘁ : C)ᘁ : C)) :
    squaredNormOf k ψ =
      endScalar k (quantumTraceB ψ.hom) * endScalar k (quantumTraceB (ψ.invᘁ)) := by
  unfold squaredNormOf quantumTraceB
  rw [rightAdjointMate_comp_evaluation]

/-- If every isomorphism of `X` with its double dual gives the same scalar `d₊ d₋` as `ψ`, then
the squared norm of `X` is that scalar. -/
theorem squaredNorm_eq_of_forall [IsFusion k C] {X : C} [Simple X] (ψ : X ≅ ((Xᘁ : C)ᘁ : C))
    (h : ∀ φ : X ≅ ((Xᘁ : C)ᘁ : C), squaredNormOf k φ = squaredNormOf k ψ) :
    squaredNorm k X = squaredNormOf k ψ := by
  unfold squaredNorm
  exact dite_range_eq_singleton_of_forall _ ψ h

/-- The squared norm of a simple object of a fusion category over an algebraically closed field
is the scalar `d₊ d₋` of any isomorphism with the double dual. -/
theorem squaredNorm_eq_squaredNormOf [IsAlgClosed k] [IsFusion k C] (X : C) [Simple X]
    (ψ : X ≅ ((Xᘁ : C)ᘁ : C)) : squaredNorm k X = squaredNormOf k ψ :=
  squaredNorm_eq_of_forall k ψ fun φ => by
    rw [squaredNormOf_eq, squaredNormOf_eq]
    exact endScalar_quantumTrace_mul_eq_of_iso k (Iso.refl X) ψ φ

variable (C) in
/-- The global dimension of a fusion category is the sum of the squared norms of the
representatives of the classes of simple objects. -/
theorem globalDim_eq_finsum [IsFusion k C] :
    globalDim k C = ∑ᶠ a : SimpleClass C, squaredNorm k a.out := by
  unfold globalDim
  exact dif_pos ‹IsFusion k C›

end Unfold

section Spherical

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [IsFusion k C] [PivotalCategoryB C]
  [IsSpherical C]

omit [IsAlgClosed k] in
/-- In a spherical fusion category, the scalar `d₊ d₋` of a simple object computed with its
pivotal isomorphism is the square of its dimension. -/
theorem squaredNormOf_pivotalIso (X : C) [Simple X] :
    squaredNormOf k (PivotalCategoryB.pivotalIso X) = PivotalCategoryB.scalarDim k X ^ 2 := by
  have hl : quantumTraceB ((PivotalCategoryB.pivotalIso X).invᘁ) = PivotalCategoryB.dim X := by
    unfold quantumTraceB PivotalCategoryB.dim PivotalCategoryB.leftTrace
    rw [rightAdjointMate_comp_evaluation, Category.comp_id]
  have hr : quantumTraceB (PivotalCategoryB.pivotalIso X).hom = PivotalCategoryB.dim X := by
    unfold PivotalCategoryB.dim
    rw [IsSpherical.leftTrace_eq_rightTrace]
    unfold quantumTraceB PivotalCategoryB.rightTrace
    rw [Category.id_comp]
  rw [squaredNormOf_eq]
  unfold PivotalCategoryB.scalarDim
  rw [hl, hr, sq]

/-- In a spherical fusion category over an algebraically closed field, the squared norm of a
simple object is the square of its dimension. -/
theorem squaredNorm_eq_scalarDim_sq (X : C) [Simple X] :
    squaredNorm k X = PivotalCategoryB.scalarDim k X ^ 2 := by
  rw [squaredNorm_eq_squaredNormOf k X (PivotalCategoryB.pivotalIso X), squaredNormOf_pivotalIso]

/-- The global dimension of a spherical fusion category over an algebraically closed field is
the sum of the squares of the dimensions of the simple objects, one from each isomorphism
class. -/
theorem globalDim_eq_categoryDim :
    globalDim k C = PivotalCategoryB.categoryDim k (fun a : SimpleClass C => a.out) := by
  rw [globalDim_eq_finsum]
  unfold PivotalCategoryB.categoryDim
  exact finsum_congr fun a => squaredNorm_eq_scalarDim_sq k a.out

end Spherical

section Pairing

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C]

/-- **The squared norm does not depend on the duals.** In a fusion category over an
algebraically closed field, with any right duals, the squared norm of a simple object `X` is
the product of the scalars of the left and the right trace of the identity of `X` with respect
to any two-sided dual `X'` of `X`. -/
theorem squaredNorm_eq_mul_of_exactPairing [RightRigidCategory C] [IsFusion k C] (X : C)
    [Simple X] (X' : C) [ExactPairing X X'] [ExactPairing X' X] {dL dR : k}
    (hL : Pivotal.leftTrace X X' (𝟙 X) = dL • 𝟙 (𝟙_ C))
    (hR : Pivotal.rightTrace X X' (𝟙 X) = dR • 𝟙 (𝟙_ C)) : squaredNorm k X = dL * dR := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have h1 : SquaredNorm.IsSplit k (𝟙_ C) := isSplit_unit k
  have hX : SquaredNorm.IsSplit k X := isSplit_of_simple k X
  obtain ⟨ψ⟩ := nonempty_iso_rightDual_rightDual k X
  have key := @SquaredNorm.rightTrace_mul_leftTrace_eq_of_iso k _ C _ _ _ _ _ _ X (Xᘁ : C) X X'
    _ (exactPairingCongrRight ψ) _ _ hX h1 (Iso.refl X)
  rw [squaredNorm_eq_squaredNormOf k X ψ, squaredNormOf_eq,
    quantumTrace_hom_eq_rightTrace, quantumTrace_mate_inv_eq_leftTrace,
    ← coeff_eq_endScalar h1, ← coeff_eq_endScalar h1, ← key, hL, hR, h1.coeff_smul_id,
    h1.coeff_smul_id, mul_comm]

/-- In a fusion category over an algebraically closed field, the squared norm of a simple
object is the same for any two choices of the right duals of the category. -/
theorem squaredNorm_eq_of_rightRigidCategory [IsFusion k C] (R₁ R₂ : RightRigidCategory C)
    (X : C) [Simple X] :
    @squaredNorm k _ C _ _ _ _ R₁ _ X _ = @squaredNorm k _ C _ _ _ _ R₂ _ X _ := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have h1 : SquaredNorm.IsSplit k (𝟙_ C) := isSplit_unit k
  let := R₂
  have hne : Nonempty (X ≅ ((Xᘁ : C)ᘁ : C)) := nonempty_iso_rightDual_rightDual k X
  let : ExactPairing (Xᘁ : C) X := exactPairingCongrRight hne.some
  rw [@squaredNorm_eq_mul_of_exactPairing k _ _ C _ _ _ _ R₁ _ X _ (Xᘁ : C) _ _ _ _
      (h1.eq_smul _) (h1.eq_smul _),
    @squaredNorm_eq_mul_of_exactPairing k _ _ C _ _ _ _ R₂ _ X _ (Xᘁ : C) _ _ _ _
      (h1.eq_smul _) (h1.eq_smul _)]

/-- **The global dimension does not depend on the duals.** In a fusion category over an
algebraically closed field, the global dimension is the same for any two choices of the right
duals of the category. -/
theorem globalDim_eq_of_rightRigidCategory [IsFusion k C] (R₁ R₂ : RightRigidCategory C) :
    @globalDim k _ C _ _ _ _ R₁ = @globalDim k _ C _ _ _ _ R₂ := by
  unfold globalDim
  rw [dif_pos ‹IsFusion k C›, dif_pos ‹IsFusion k C›]
  exact finsum_congr fun a => squaredNorm_eq_of_rightRigidCategory k R₁ R₂ a.out

/-- In a fusion category over an algebraically closed field, isomorphic simple objects have the
same squared norm. -/
theorem squaredNorm_eq_of_iso [RightRigidCategory C] [IsFusion k C] {X Y : C} [Simple X]
    [Simple Y] (e : X ≅ Y) : squaredNorm k X = squaredNorm k Y := by
  obtain ⟨ψ⟩ := nonempty_iso_rightDual_rightDual k X
  obtain ⟨φ⟩ := nonempty_iso_rightDual_rightDual k Y
  rw [squaredNorm_eq_squaredNormOf k X ψ, squaredNorm_eq_squaredNormOf k Y φ, squaredNormOf_eq,
    squaredNormOf_eq]
  exact (endScalar_quantumTrace_mul_eq_of_iso k e ψ φ).symm

/-- **The global dimension on a system of representatives.** In a fusion category over an
algebraically closed field, for a finite family of simple objects that are pairwise
non-isomorphic and contain an isomorphic copy of every simple object, with any two-sided duals,
the global dimension is the sum over the family of the products of the scalars of the left and
the right trace of the identity. -/
theorem globalDim_eq_sum_of_complete [RightRigidCategory C] [IsFusion k C] {ι : Type*}
    [Fintype ι] (S S' : ι → C) [∀ i, Simple (S i)] [∀ i, ExactPairing (S i) (S' i)]
    [∀ i, ExactPairing (S' i) (S i)]
    (hinj : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hsurj : ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ S i)) {dL dR : ι → k}
    (hL : ∀ i, Pivotal.leftTrace (S i) (S' i) (𝟙 (S i)) = dL i • 𝟙 (𝟙_ C))
    (hR : ∀ i, Pivotal.rightTrace (S i) (S' i) (𝟙 (S i)) = dR i • 𝟙 (𝟙_ C)) :
    globalDim k C = ∑ i, dL i * dR i := by
  rw [globalDim_eq_finsum,
    SimpleClass.finsum_eq_sum_of_complete S hinj hsurj fun a => squaredNorm k a.out]
  exact Finset.sum_congr rfl fun i _ =>
    (squaredNorm_eq_of_iso k (SimpleClass.nonempty_out_mk_iso (S i)).some).trans
      (squaredNorm_eq_mul_of_exactPairing k (S i) (S' i) (hL i) (hR i))

end Pairing

end TensorCat
