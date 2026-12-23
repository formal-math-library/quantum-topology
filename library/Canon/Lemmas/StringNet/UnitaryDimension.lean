import Canon.Lemmas.StringNet.DaggerPivotal
import Canon.Lemmas.StringNet.Weights
import Canon.Lemmas.TensorCat.CStar.Inner
import Canon.Lemmas.TensorCat.TracePairing
import Canon.TensorCat.UnitaryEquivalence

/-!
# Dimensions in a unitary fusion category

In a unitary fusion category with the spherical structure of its dagger the dimensions of the
simple objects are positive.

## Main results

* `StringNet.scalarDim_pos`, `StringNet.scalarDim_re_pos`: the dimensions are positive.
-/

universe v u

open CategoryTheory MonoidalCategory Autonomous TensorCat DaggerCategory
open scoped ComplexOrder

namespace StringNet

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategoryB C]
  [IsSpherical C] [DaggerCategory C] [IsFusion ℂ C] [IsCStarFusion C]
  (hU : ∀ X : C, dagger (η_ X (Xᘁ : C)) = pivotalEvaluation X)

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [IsSpherical C] [IsCStarFusion C] in
include hU in
/-- The dimension is the squared norm of the coevaluation. -/
theorem scalarDim_eq_daggerInner [IsSpherical C] (X : C) :
    PivotalCategoryB.scalarDim ℂ X = daggerInner (η_ X (Xᘁ : C)) (η_ X (Xᘁ : C)) := by
  have := IsFusion.simple_unit ℂ C
  refine smul_id_injective ℂ (id_nonzero (𝟙_ C)) ?_
  dsimp only
  rw [scalarDim_smul_id, ← comp_dagger_eq_daggerInner_smul, hU, PivotalCategoryB.dim,
    IsSpherical.leftTrace_eq_rightTrace, PivotalCategoryB.rightTrace, Category.id_comp]
  rfl

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
include hU in
/-- The dimensions of the simple objects are positive numbers. -/
theorem scalarDim_pos (i : SimpleClass C) : 0 < PivotalCategoryB.scalarDim ℂ i.out := by
  have := IsFusion.simple_unit ℂ C
  rw [scalarDim_eq_daggerInner hU]
  refine (daggerInner_self_nonneg _).lt_of_ne' fun h => ?_
  exact scalarDim_ne_zero_of_simple ℂ ‹_› i.out ((scalarDim_eq_daggerInner hU _).trans h)

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
include hU in
/-- The dimensions of the simple objects have positive real parts. -/
theorem scalarDim_re_pos (i : SimpleClass C) :
    0 < (PivotalCategoryB.scalarDim ℂ i.out).re :=
  (Complex.pos_iff.1 (scalarDim_pos hU i)).1

end StringNet
