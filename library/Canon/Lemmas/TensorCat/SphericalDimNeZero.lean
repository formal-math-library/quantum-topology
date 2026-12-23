import Canon.TensorCat.SemisimpleSpherical
import Canon.Lemmas.SquaredNorm.Fusion
import Canon.Lemmas.TensorCat.ModularityCriterion
import Canon.Lemmas.TensorCat.PivotalTwistBalanced
import Canon.Lemmas.TensorCat.PivotalTwistTrace

/-!
# The dimension of a spherical fusion category in characteristic zero

Let `C` be a fusion category over an algebraically closed field `k` of characteristic zero, with
a pivotal structure `ψ`. The two quantum traces that enter the squared norm of an object `X`
for the isomorphism `ψ_X : X ≅ Xᘁᘁ` are the right and the left trace of `𝟙 X`
(`TensorCat.quantumTrace_pivotalIso_hom`, `TensorCat.quantumTrace_rightAdjointMate_pivotalIso_inv`),
so the nonvanishing of the sum of the squared norms (Etingof–Nikshych–Ostrik, Theorem 2.3)
says that the sum over the classes of simple objects of the products of the two dimensions is
not zero (`TensorCat.sum_endScalar_rightTrace_mul_leftTrace_ne_zero`).

For a spherical structure this is the nonvanishing of the dimension of `C`, the sum of the
squares of the dimensions of the simple objects
(`CategoryTheory.PivotalCategoryB.categoryDim_out_ne_zero`); for a braided spherical fusion
category it is the nonvanishing of the dimension for the twist of the spherical structure
(`TensorCat.premodularDim_pivotalTwist_ne_zero`). By Müger's criterion such a category is
therefore modular as soon as its Müger centre is trivial
(`TensorCat.isModular_pivotalTwist_of_hasTrivialMugerCenter`).
-/

open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe w v u

open CategoryTheory MonoidalCategory

namespace TensorCat

section Trace

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The quantum trace of the pivotal isomorphism `X ≅ Xᘁᘁ` is the right trace of `𝟙 X`. -/
theorem quantumTrace_pivotalIso_hom (X : C) :
    quantumTraceB (PivotalCategoryB.pivotalIso X).hom = PivotalCategoryB.rightTrace (𝟙 X) := by
  unfold quantumTraceB PivotalCategoryB.rightTrace
  rw [Category.id_comp]

/-- The quantum trace of the dual `Xᘁ ⟶ Xᘁᘁᘁ` of the inverse of the pivotal isomorphism
`X ≅ Xᘁᘁ` is the left trace of `𝟙 X`. -/
theorem quantumTrace_rightAdjointMate_pivotalIso_inv (X : C) :
    quantumTraceB ((PivotalCategoryB.pivotalIso X).invᘁ) = PivotalCategoryB.leftTrace (𝟙 X) := by
  unfold quantumTraceB PivotalCategoryB.leftTrace
  rw [rightAdjointMate_comp_evaluation, Category.comp_id]

end Trace

section Twist

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [PivotalCategoryB C]

/-- The dimension of an object with respect to the twist of a braided pivotal category is its
right dimension. -/
theorem ribbonDim_pivotalTwist (X : C) :
    ribbonDim (pivotalTwist C pivotalIso pivotalIso_naturality) X =
      PivotalCategoryB.rightTrace (𝟙 X) := by
  rw [ribbonDim, ribbonTrace, Category.id_comp, pivotalTwist_hom_app_comp_drinfeldMorphism,
    quantumTrace_pivotalIso_hom]

end Twist

section Fusion

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsFusion k C]

/-- In a pivotal fusion category over an algebraically closed field of characteristic zero, the
sum over the classes of simple objects of the product of the right and the left dimension of a
representative is not zero. -/
theorem sum_endScalar_rightTrace_mul_leftTrace_ne_zero [Fintype (SimpleClass C)] :
    ∑ a : SimpleClass C, endScalar k (PivotalCategoryB.rightTrace (𝟙 a.out)) *
      endScalar k (PivotalCategoryB.leftTrace (𝟙 a.out)) ≠ 0 := by
  have key := sum_endScalar_quantumTrace_mul_ne_zero k
    fun a : SimpleClass C => PivotalCategoryB.pivotalIso a.out
  simp only [quantumTrace_pivotalIso_hom, quantumTrace_rightAdjointMate_pivotalIso_inv] at key
  exact key

end Fusion

end TensorCat

namespace CategoryTheory.PivotalCategoryB

open TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsSpherical C] [IsFusion k C]

/-- **Nonvanishing of the dimension of a spherical fusion category.** Over an algebraically
closed field of characteristic zero, the sum of the squares of the dimensions of the simple
objects of a spherical fusion category, one from each isomorphism class, is not zero. -/
theorem categoryDim_out_ne_zero :
    categoryDim k (fun a : SimpleClass C => a.out) ≠ 0 := by
  classical
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have key := sum_endScalar_rightTrace_mul_leftTrace_ne_zero k (C := C)
  unfold categoryDim
  rw [finsum_eq_sum_of_fintype]
  convert key using 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [scalarDim, dim, ← IsSpherical.leftTrace_eq_rightTrace, sq]

end CategoryTheory.PivotalCategoryB

namespace TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

/-- **Nonvanishing of the dimension of a braided spherical fusion category.** Over a
field of characteristic zero that is algebraically closed, the dimension `∑ d(X)²` of a braided
spherical fusion category, computed with the twist of the spherical structure, is not zero. -/
theorem premodularDim_pivotalTwist_ne_zero : premodularDim k (pivotalTwist C
    pivotalIso pivotalIso_naturality) ≠ 0 := by
  classical
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have key := sum_endScalar_rightTrace_mul_leftTrace_ne_zero k (C := C)
  have hC : IsPremodular k (pivotalTwist C pivotalIso pivotalIso_naturality) :=
    ⟨inferInstance, isRibbon_pivotalTwist_of_isTwist k (isTwist_pivotalTwist C) fun X _ =>
      exists_eq_smul_id_of_surjective_algebraMap
        (IsLocallyFinite.bijective_algebraMap_end k X).2⟩
  rw [premodularDim, if_pos hC, premodularDimAux, finsum_eq_sum_of_fintype]
  convert key using 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [ribbonScalarDim, ribbonDim_pivotalTwist, IsSpherical.leftTrace_eq_rightTrace, sq]

/-- A braided spherical fusion category over an algebraically closed field of characteristic
zero whose Müger centre is trivial is modular, for the twist of the spherical structure. -/
theorem isModular_pivotalTwist_of_hasTrivialMugerCenter (h : HasTrivialMugerCenter C) :
    IsModular k (pivotalTwist C pivotalIso pivotalIso_naturality) := by
  have hsplit : ∀ X : C, Simple X → Function.Bijective (algebraMap k (End X)) := fun X _ =>
    IsLocallyFinite.bijective_algebraMap_end k X
  have hC : IsPremodular k (pivotalTwist C pivotalIso pivotalIso_naturality) :=
    ⟨inferInstance, isRibbon_pivotalTwist_of_isTwist k (isTwist_pivotalTwist C) fun X hX =>
      exists_eq_smul_id_of_surjective_algebraMap (hsplit X hX).2⟩
  exact (isModular_iff_premodularDim_ne_zero_and_hasTrivialMugerCenter k (pivotalTwist C
    pivotalIso pivotalIso_naturality) hC
    hsplit).mpr ⟨premodularDim_pivotalTwist_ne_zero k, h⟩

end TensorCat
