/-
In a rigid linear monoidal category the tensor product is right exact in each variable.
-/
import Canon.TensorCat.LinearFunctor
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# The tensor product of a rigid linear monoidal category is bilinear

Tensoring with an object that has a dual on the appropriate side is a left adjoint, so it
preserves all colimits. Together with additivity and linearity of the tensor product on
morphisms this gives right exactness and linearity in each variable, and conversely.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- In a rigid monoidal category whose tensor product is additive and `k`-linear on
morphisms, the tensor product is right exact and linear in each variable: tensoring with a
fixed object on either side is a left adjoint. -/
theorem isRightExactBilinear_curriedTensor_of_rigid [MonoidalPreadditive C] [MonoidalLinear k C]
    (h : Nonempty (RigidCategory C)) : IsRightExactBilinear k (curriedTensor C) := by
  obtain ⟨_⟩ := h
  refine ⟨fun X => ⟨inferInstanceAs (tensorLeft X).Additive,
      inferInstanceAs ((tensorLeft X).Linear k), ?_⟩,
    fun Y => ⟨inferInstanceAs (tensorRight Y).Additive,
      inferInstanceAs ((tensorRight Y).Linear k), ?_⟩⟩
  · have : PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
      (tensorLeftAdjunction (ᘁX) X).leftAdjoint_preservesColimits
    exact PreservesFiniteColimits.mk fun J _ _ => inferInstance
  · have : PreservesColimitsOfSize.{0, 0} (tensorRight Y) :=
      (tensorRightAdjunction Y (Yᘁ)).leftAdjoint_preservesColimits
    exact PreservesFiniteColimits.mk fun J _ _ => inferInstance

/-- If the tensor product is right exact and linear in each variable, it is additive in
each variable on morphisms. -/
theorem monoidalPreadditive_of_isRightExactBilinear
    (h : IsRightExactBilinear k (curriedTensor C)) : MonoidalPreadditive C where
  whiskerLeft_zero {X Y Z} := by
    have := (h.1 X).1
    exact ((curriedTensor C).obj X).map_zero Y Z
  zero_whiskerRight {X Y Z} := by
    have := (h.2 X).1
    exact ((curriedTensor C).flip.obj X).map_zero Y Z
  whiskerLeft_add {X Y Z} f g := by
    have := (h.1 X).1
    exact ((curriedTensor C).obj X).map_add
  add_whiskerRight {X Y Z} f g := by
    have := (h.2 X).1
    exact ((curriedTensor C).flip.obj X).map_add

/-- If the tensor product is right exact and linear in each variable, it is `k`-linear in
each variable on morphisms. -/
theorem monoidalLinear_of_isRightExactBilinear
    (h : IsRightExactBilinear k (curriedTensor C)) :
    @MonoidalLinear k _ C _ _ _ _ (monoidalPreadditive_of_isRightExactBilinear k C h) := by
  let _ := monoidalPreadditive_of_isRightExactBilinear k C h
  exact
    { whiskerLeft_smul := fun X {Y Z} r f => by
        have := (h.1 X).2.1
        exact ((curriedTensor C).obj X).map_smul r f
      smul_whiskerRight := fun r {Y Z} f X => by
        have := (h.2 X).2.1
        exact ((curriedTensor C).flip.obj X).map_smul r f }

end TensorCat
