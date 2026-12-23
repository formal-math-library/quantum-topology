/-
The trivial component of a grading of a rigid abelian monoidal category is a tensor Serre
subcategory.
-/
import Canon.CategoryTheory.Monoidal.Fusion.Grading
import Canon.Lemmas.TensorCat.GradingSerreClass
import Canon.Lemmas.TensorCat.GroupGradingBridge

/-!
# The trivial component of a grading is a tensor Serre subcategory

In a rigid abelian monoidal category whose tensor product is additive, the component of degree `1`
of a grading is a tensor Serre subcategory in the sense of
`CategoryTheory.ObjectProperty.IsTensorSerreClass`.

* `CategoryTheory.MonoidalCategory.GroupGrading.isTensorSerreClass_component_one`: for a grading
  given by its components.
-/

namespace CategoryTheory.MonoidalCategory.GroupGrading

open CategoryTheory.Limits

universe w v u

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C]
  [MonoidalPreadditive C] [HasFiniteBiproducts C] [RightRigidCategory C] [LeftRigidCategory C]
  (γ : GroupGrading G C)

/-- In a rigid abelian monoidal category with additive tensor product, the component of degree
`1` of a grading is a tensor Serre subcategory: a Serre class that contains the unit object and
is closed under tensor products and under right and left duals. -/
theorem isTensorSerreClass_component_one : (γ.component 1).IsTensorSerreClass :=
  { γ.toGrading.isSerreClass_component 1 with
    prop_unit := γ.toGrading.unit_mem
    prop_tensor := fun _ _ hX hY => by
      have h := γ.tensor_mem hX hY
      rwa [mul_one] at h
    prop_rightDual := fun hX => γ.toGrading.rightDual_mem hX
    prop_leftDual := fun hX => γ.toGrading.leftDual_mem hX }

end CategoryTheory.MonoidalCategory.GroupGrading
