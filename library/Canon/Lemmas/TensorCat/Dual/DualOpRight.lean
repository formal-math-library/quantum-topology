/-
The opposite of a finite bimodule category, with the actions twisted by right duals.
-/
import Canon.Lemmas.TensorCat.Dual.ActionExact
import Canon.Lemmas.TensorCat.Dual.DualOp
import Canon.Lemmas.TensorCat.Dual.DualOpRightBimodule

/-!
# The opposite of a finite bimodule category, twisted by right duals

Let `M` be a finite bimodule category, with a finite tensor category `A` acting on the left
and a finite tensor category `B` acting on the right. The opposite category `Mᵒᵖ` is a
bimodule category with `B` acting on the left and `A` on the right through the right duals:
`b ⊙ₗ op m = op (m ⊙ᵣ bᘁ)` and `op m ⊙ᵣ a = op (aᘁ ⊙ₗ m)` (`TensorCat.dualOpLeftAction'`,
`TensorCat.dualOpRightAction'`, `TensorCat.dualOpBimoduleCategory'`). No semisimplicity is
assumed.

* `CategoryTheory.rightDualOpFunctor_isEquivalence_of_rigid`: the duality functor `X ↦ Xᘁ` of
  a rigid monoidal category is an equivalence from the opposite category to the category
  with the reversed tensor product.
* `TensorCat.isRightExactBilinear_dualOpLeftAction'`,
  `TensorCat.isRightExactBilinear_dualOpRightAction'`: the two actions on `Mᵒᵖ` are right
  exact linear in each variable when those of `M` are. In the variable of `Mᵒᵖ` the action
  of an object is the opposite of a right adjoint; in the variable of the tensor category it
  is the duality functor, an equivalence, followed by the action on a fixed object of `M`,
  which preserves finite limits.
* `TensorCat.FinBimodCat.dualOp' M`: the opposite category as a finite bimodule category from
  `B` to `A`, for the rigid structures `TensorCat.FinTensorCat.rigidCategory`.

This is the mirror of `TensorCat.FinBimodCat.dualOp`, which uses the left duals: the two are
the two dual bimodule categories of Douglas, Schommer-Pries and Snyder, *Dualizable tensor
categories*, Definition 2.4.4.
-/

namespace CategoryTheory

open MonoidalCategory MonoidalOpposite Opposite

universe v u

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

/-- The duality functor `X ↦ Xᘁ` of a rigid monoidal category, from the opposite category to
the category with the reversed tensor product, is an equivalence: every object `X` is a right
dual of its left dual. -/
theorem rightDualOpFunctor_isEquivalence_of_rigid : (rightDualOpFunctor C).IsEquivalence :=
  have : (rightDualOpFunctor C).EssSurj :=
    ⟨fun Y => ⟨op (ᘁ(unmop Y)), ⟨(rightDualIso
      (@HasRightDual.exact C _ _ (ᘁ(unmop Y)) (RightRigidCategory.rightDual _))
      (HasLeftDual.exact (Y := unmop Y))).mop⟩⟩⟩
  {}

end CategoryTheory

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite

open scoped MonoidalLeftAction MonoidalRightAction

universe v u

section Exact

variable (k : Type v) [Field k]

attribute [local instance] opLinear FinTensorCat.rigidCategory

section Left

variable (B : FinTensorCat.{v, v, u} k) {M : Type u} [Category.{v} M]
  [MonoidalRightAction B.carrier M] [Preadditive M] [Linear k M]

/-- The action of a finite tensor category `B` on the opposite of `M` through right duals is
right exact linear in each variable, when the action of `B` on `M` is. -/
theorem isRightExactBilinear_dualOpLeftAction'
    (hab : ∃ a : Abelian M, a.toPreadditive = ‹Preadditive M›)
    (hM : IsRightExactBilinear k (MonoidalRightAction.curriedAction B.carrier M)) :
    letI := dualOpLeftAction' B.carrier M
    IsRightExactBilinear k (MonoidalLeftAction.curriedAction B.carrier Mᵒᵖ) := by
  let _ := dualOpLeftAction' B.carrier M
  have hG := B.preservesFiniteLimits_rightAction_flip_obj hab hM
  obtain ⟨a, rfl⟩ := hab
  refine ⟨fun b => ?_, fun n => ?_⟩
  · have hF := hM.1 (bᘁ : B.carrier)
    have := hF.1
    have := hF.2.1
    have := (actionRightAdjunction M b (bᘁ : B.carrier)).rightAdjoint_preservesLimits
    change IsRightExactLinear k (MonoidalRightAction.actionRight M (bᘁ : B.carrier)).op
    exact ⟨inferInstance, op_linear k _, preservesFiniteColimits_op _⟩
  · have hF := hM.2 n.unop
    have hadd : ((MonoidalLeftAction.curriedAction B.carrier Mᵒᵖ).flip.obj n).Additive :=
      ⟨fun {b b'} {f g} => Quiver.Hom.unop_inj (by
        change n.unop ⊴ᵣ (f + g)ᘁ = n.unop ⊴ᵣ fᘁ + n.unop ⊴ᵣ gᘁ
        rw [rightAdjointMate_add]
        exact hF.1.map_add)⟩
    have hlin : ((MonoidalLeftAction.curriedAction B.carrier Mᵒᵖ).flip.obj n).Linear k :=
      ⟨fun {b b'} f r => Quiver.Hom.unop_inj (by
        change n.unop ⊴ᵣ (r • f)ᘁ = r • n.unop ⊴ᵣ fᘁ
        rw [rightAdjointMate_smul]
        exact hF.2.1.map_smul _ _)⟩
    have := rightDualOpFunctor_isEquivalence_of_rigid B.carrier
    have : (unmopFunctor B.carrier).IsEquivalence := {}
    have : PreservesLimitsOfSize.{0, 0} (rightDualOpFunctor B.carrier ⋙ unmopFunctor B.carrier) :=
      inferInstance
    have : PreservesFiniteLimits (rightDualOpFunctor B.carrier ⋙ unmopFunctor B.carrier) :=
      ⟨fun _ _ _ => inferInstance⟩
    have := hG n.unop
    have := comp_preservesFiniteLimits (rightDualOpFunctor B.carrier ⋙ unmopFunctor B.carrier)
      ((MonoidalRightAction.curriedAction B.carrier M).flip.obj n.unop)
    exact ⟨hadd, hlin, preservesFiniteColimits_rightOp
      ((rightDualOpFunctor B.carrier ⋙ unmopFunctor B.carrier) ⋙
        (MonoidalRightAction.curriedAction B.carrier M).flip.obj n.unop)⟩

end Left

section Right

variable (A : FinTensorCat.{v, v, u} k) {M : Type u} [Category.{v} M]
  [MonoidalLeftAction A.carrier M] [Preadditive M] [Linear k M]

/-- The right action of a finite tensor category `A` on the opposite of `M` through right
duals is right exact linear in each variable, when the action of `A` on `M` is. -/
theorem isRightExactBilinear_dualOpRightAction'
    (hab : ∃ a : Abelian M, a.toPreadditive = ‹Preadditive M›)
    (hM : IsRightExactBilinear k (MonoidalLeftAction.curriedAction A.carrier M)) :
    letI := dualOpRightAction' A.carrier M
    IsRightExactBilinear k (MonoidalRightAction.curriedAction A.carrier Mᵒᵖ) := by
  let _ := dualOpRightAction' A.carrier M
  have hG := A.preservesFiniteLimits_leftAction_flip_obj hab hM
  obtain ⟨a, rfl⟩ := hab
  refine ⟨fun a => ?_, fun n => ?_⟩
  · have hF := hM.1 (aᘁ : A.carrier)
    have := hF.1
    have := hF.2.1
    have := (actionLeftAdjunction M (aᘁ : A.carrier)
      ((aᘁ : A.carrier)ᘁ : A.carrier)).rightAdjoint_preservesLimits
    change IsRightExactLinear k (MonoidalLeftAction.actionLeft M (aᘁ : A.carrier)).op
    exact ⟨inferInstance, op_linear k _, preservesFiniteColimits_op _⟩
  · have hF := hM.2 n.unop
    have hadd : ((MonoidalRightAction.curriedAction A.carrier Mᵒᵖ).flip.obj n).Additive :=
      ⟨fun {a a'} {f g} => Quiver.Hom.unop_inj (by
        change (f + g)ᘁ ⊵ₗ n.unop = fᘁ ⊵ₗ n.unop + gᘁ ⊵ₗ n.unop
        rw [rightAdjointMate_add]
        exact hF.1.map_add)⟩
    have hlin : ((MonoidalRightAction.curriedAction A.carrier Mᵒᵖ).flip.obj n).Linear k :=
      ⟨fun {a a'} f r => Quiver.Hom.unop_inj (by
        change (r • f)ᘁ ⊵ₗ n.unop = r • fᘁ ⊵ₗ n.unop
        rw [rightAdjointMate_smul]
        exact hF.2.1.map_smul _ _)⟩
    have := rightDualOpFunctor_isEquivalence_of_rigid A.carrier
    have : (unmopFunctor A.carrier).IsEquivalence := {}
    have : PreservesLimitsOfSize.{0, 0} (rightDualOpFunctor A.carrier ⋙ unmopFunctor A.carrier) :=
      inferInstance
    have : PreservesFiniteLimits (rightDualOpFunctor A.carrier ⋙ unmopFunctor A.carrier) :=
      ⟨fun _ _ _ => inferInstance⟩
    have := hG n.unop
    have := comp_preservesFiniteLimits (rightDualOpFunctor A.carrier ⋙ unmopFunctor A.carrier)
      ((MonoidalLeftAction.curriedAction A.carrier M).flip.obj n.unop)
    exact ⟨hadd, hlin, preservesFiniteColimits_rightOp
      ((rightDualOpFunctor A.carrier ⋙ unmopFunctor A.carrier) ⋙
        (MonoidalLeftAction.curriedAction A.carrier M).flip.obj n.unop)⟩

end Right

end Exact

namespace FinBimodCat

variable {k : Type v} [Field k] {A B : FinTensorCat.{v, v, u} k}

attribute [local instance] FinTensorCat.rigidCategory

/-- The opposite of a finite bimodule category `M` between finite tensor categories `A` and
`B`, twisted by right duals: the opposite category of `M`, as a finite bimodule category from
`B` to `A`, with `b ⊙ₗ op m = op (m ⊙ᵣ bᘁ)`, `op m ⊙ᵣ a = op (aᘁ ⊙ₗ m)` and the middle
associator of `M` at the right duals. The prime distinguishes it from
`TensorCat.FinBimodCat.dualOp`, which uses the left duals. -/
noncomputable def dualOp' (M : FinBimodCat k A B) : FinBimodCat k B A :=
  letI := opLinear k M.carrier
  letI := dualOpLeftAction' B.carrier M.carrier
  letI := dualOpRightAction' A.carrier M.carrier
  { carrier := M.carrierᵒᵖ
    category := inferInstance
    preadditive := inferInstance
    linear := opLinear k M.carrier
    leftAction := dualOpLeftAction' B.carrier M.carrier
    rightAction := dualOpRightAction' A.carrier M.carrier
    bimodule := dualOpBimoduleCategory' A.carrier B.carrier M.carrier
    isFiniteAbelian := IsFiniteAbelian.op k M.carrier
    leftAction_bilinear :=
      isRightExactBilinear_dualOpLeftAction' k B (IsLocallyFinite.abelian (k := k))
        M.rightAction_bilinear
    rightAction_bilinear :=
      isRightExactBilinear_dualOpRightAction' k A (IsLocallyFinite.abelian (k := k))
        M.leftAction_bilinear }

end FinBimodCat

end TensorCat
