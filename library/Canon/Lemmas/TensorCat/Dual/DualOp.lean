/-
The opposite of a finite bimodule category, with the actions twisted by left duals.
-/
import Canon.Lemmas.CategoryTheory.LeftDualExact
import Canon.Lemmas.TensorCat.ActionAdjunctionRight
import Canon.Lemmas.TensorCat.Dual.ActionExact
import Canon.Lemmas.TensorCat.Dual.DualOpBimodule
import Canon.Lemmas.TensorCat.Finite.OppositeSemisimple
import Canon.Lemmas.TensorCat.VecGForgetAction
import Canon.TensorCat.TC.Cells

/-!
# The dual of a finite bimodule category

Let `M` be a bimodule category, with a monoidal category `A` acting on the left and a
monoidal category `B` acting on the right, and let the objects of `A` and `B` have left
duals. The opposite category `Mᵒᵖ` is a bimodule category with `B` acting on the left and
`A` on the right through the left duals: `b ⊙ₗ op m = op (m ⊙ᵣ ᘁb)` and
`op m ⊙ᵣ a = op (ᘁa ⊙ₗ m)` (`TensorCat.dualOpLeftAction`, `TensorCat.dualOpRightAction`,
`TensorCat.dualOpBimoduleCategory`).

* `TensorCat.isRightExactBilinear_dualOpLeftAction`,
  `TensorCat.isRightExactBilinear_dualOpRightAction`: the two actions on `Mᵒᵖ` are right exact
  linear in each variable when those of `M` are, the actions of `M` are exact in the acting
  variable, and the acting category is abelian with a right exact tensor product. Right
  exactness in the acting variable is where the duals enter: `b ↦ ᘁb` is left exact as a
  contravariant functor (`CategoryTheory.ShortComplex.ShortExact.exact_leftAdjointMate`), and
  `b ↦ op (n ⊙ᵣ ᘁb)` is its composite with an exact functor and the passage to opposites.
* `TensorCat.FinBimodCat.dualOp M`: for a finite bimodule category `M` between finite tensor
  categories `A` and `B`, semisimple or not, the opposite category as a finite bimodule
  category from `B` to `A`, for the rigid structures `TensorCat.FinTensorCat.rigidCategory`.
* `TensorCat.FinBimodCat.isSemisimple_dualOp`: it is semisimple when `M` is.

This is a dual bimodule category in the sense of Douglas, Schommer-Pries and Snyder,
*Dualizable tensor categories*, Definition 2.4.4: the opposite category with both actions
twisted by the same kind of dual. By their Proposition 2.4.9 the dual bimodule categories
are the categories of module functors from `M` to `A` and to `B`, which are the adjoints of
`M` in their Proposition 3.2.1.
-/

namespace CategoryTheory

open MonoidalCategory

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [LeftRigidCategory C]
  [Preadditive C] [MonoidalPreadditive C]

/-- Taking the left dual of a morphism is additive. -/
private theorem leftAdjointMate_add' {X Y : C} (f g : X ⟶ Y) : (ᘁ(f + g)) = (ᘁf) + (ᘁg) := by
  simp [leftAdjointMate, MonoidalPreadditive.whiskerLeft_add,
    MonoidalPreadditive.add_whiskerRight, Preadditive.comp_add, Preadditive.add_comp]

/-- Taking the left dual of a morphism commutes with scalar multiplication. -/
theorem leftAdjointMate_smul (k : Type w) [Semiring k] [Linear k C] [MonoidalLinear k C]
    {X Y : C} (a : k) (f : X ⟶ Y) : (ᘁ(a • f)) = a • (ᘁf) := by
  simp [leftAdjointMate]

end CategoryTheory

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite

open scoped MonoidalLeftAction MonoidalRightAction

universe v u

section Exact

variable (k : Type v) [Field k]

attribute [local instance] opLinear

section Left

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] [LeftRigidCategory B]
  [Preadditive B] [Linear k B] [MonoidalPreadditive B] [MonoidalLinear k B]
  {M : Type u} [Category.{v} M] [MonoidalRightAction B M] [Preadditive M] [Linear k M]

/-- The action of `B` on the opposite of `M` through left duals is right exact linear in each
variable, when the action of `B` on `M` is right exact linear in each variable and exact in
the variable of `B`, and tensoring in the abelian category `B` is right exact: the
contravariant functor `b ↦ ᘁb` is left exact, so `b ↦ op (n ⊙ᵣ ᘁb)` is right exact. -/
theorem isRightExactBilinear_dualOpLeftAction
    (habB : ∃ a : Abelian B, a.toPreadditive = ‹Preadditive B›)
    (hB : ∀ Z : B, PreservesFiniteColimits (tensorRight Z))
    (hab : ∃ a : Abelian M, a.toPreadditive = ‹Preadditive M›)
    (hM : IsRightExactBilinear k (MonoidalRightAction.curriedAction B M))
    (hG : ∀ m : M, PreservesFiniteLimits ((MonoidalRightAction.curriedAction B M).flip.obj m)) :
    letI := dualOpLeftAction B M
    IsRightExactBilinear k (MonoidalLeftAction.curriedAction B Mᵒᵖ) := by
  let _ := dualOpLeftAction B M
  obtain ⟨a, rfl⟩ := hab
  obtain ⟨aB, rfl⟩ := habB
  refine ⟨fun b => ?_, fun n => ?_⟩
  · have hF := hM.1 (ᘁb : B)
    have := hF.1
    have := hF.2.1
    have := (actionRightAdjunction M (ᘁ(ᘁb : B) : B) (ᘁb : B)).rightAdjoint_preservesLimits
    change IsRightExactLinear k (MonoidalRightAction.actionRight M (ᘁb : B)).op
    exact ⟨inferInstance, op_linear k _, preservesFiniteColimits_op _⟩
  · have hF := hM.2 n.unop
    have hadd : ((MonoidalLeftAction.curriedAction B Mᵒᵖ).flip.obj n).Additive :=
      ⟨fun {b b'} {f g} => Quiver.Hom.unop_inj (by
        change n.unop ⊴ᵣ (ᘁ(f + g)) = n.unop ⊴ᵣ (ᘁf) + n.unop ⊴ᵣ (ᘁg)
        rw [leftAdjointMate_add']
        exact hF.1.map_add)⟩
    have hlin : ((MonoidalLeftAction.curriedAction B Mᵒᵖ).flip.obj n).Linear k :=
      ⟨fun {b b'} f r => Quiver.Hom.unop_inj (by
        change n.unop ⊴ᵣ (ᘁ(r • f)) = r • n.unop ⊴ᵣ (ᘁf)
        rw [leftAdjointMate_smul]
        exact hF.2.1.map_smul _ _)⟩
    refine ⟨hadd, hlin,
      (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi _).mpr fun S hS => ?_⟩
    have := hF.1
    have h31 := (Functor.preservesFiniteLimits_tfae
      ((MonoidalRightAction.curriedAction B M).flip.obj n.unop)).out 3 1
    have hH := h31.mp (hG n.unop) _ (hS.exact_leftAdjointMate hB)
    have := hH.2
    exact ⟨hH.1.op, inferInstanceAs
      (Epi (((MonoidalRightAction.curriedAction B M).flip.obj n.unop).map (ᘁS.g)).op)⟩

end Left

section Right

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [LeftRigidCategory A]
  [Preadditive A] [Linear k A] [MonoidalPreadditive A] [MonoidalLinear k A]
  {M : Type u} [Category.{v} M] [MonoidalLeftAction A M] [Preadditive M] [Linear k M]

/-- The right action of `A` on the opposite of `M` through left duals is right exact linear in
each variable, when the action of `A` on `M` is right exact linear in each variable and
exact in the variable of `A`, and tensoring in the abelian category `A` is right exact. -/
theorem isRightExactBilinear_dualOpRightAction
    (habA : ∃ a : Abelian A, a.toPreadditive = ‹Preadditive A›)
    (hA : ∀ Z : A, PreservesFiniteColimits (tensorRight Z))
    (hab : ∃ a : Abelian M, a.toPreadditive = ‹Preadditive M›)
    (hM : IsRightExactBilinear k (MonoidalLeftAction.curriedAction A M))
    (hG : ∀ m : M, PreservesFiniteLimits ((MonoidalLeftAction.curriedAction A M).flip.obj m)) :
    letI := dualOpRightAction A M
    IsRightExactBilinear k (MonoidalRightAction.curriedAction A Mᵒᵖ) := by
  let _ := dualOpRightAction A M
  obtain ⟨a, rfl⟩ := hab
  obtain ⟨aA, rfl⟩ := habA
  refine ⟨fun a => ?_, fun n => ?_⟩
  · have hF := hM.1 (ᘁa : A)
    have := hF.1
    have := hF.2.1
    have := (actionLeftAdjunction M (ᘁa : A) a).rightAdjoint_preservesLimits
    change IsRightExactLinear k (MonoidalLeftAction.actionLeft M (ᘁa : A)).op
    exact ⟨inferInstance, op_linear k _, preservesFiniteColimits_op _⟩
  · have hF := hM.2 n.unop
    have hadd : ((MonoidalRightAction.curriedAction A Mᵒᵖ).flip.obj n).Additive :=
      ⟨fun {a a'} {f g} => Quiver.Hom.unop_inj (by
        change (ᘁ(f + g)) ⊵ₗ n.unop = (ᘁf) ⊵ₗ n.unop + (ᘁg) ⊵ₗ n.unop
        rw [leftAdjointMate_add']
        exact hF.1.map_add)⟩
    have hlin : ((MonoidalRightAction.curriedAction A Mᵒᵖ).flip.obj n).Linear k :=
      ⟨fun {a a'} f r => Quiver.Hom.unop_inj (by
        change (ᘁ(r • f)) ⊵ₗ n.unop = r • (ᘁf) ⊵ₗ n.unop
        rw [leftAdjointMate_smul]
        exact hF.2.1.map_smul _ _)⟩
    refine ⟨hadd, hlin,
      (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi _).mpr fun S hS => ?_⟩
    have := hF.1
    have h31 := (Functor.preservesFiniteLimits_tfae
      ((MonoidalLeftAction.curriedAction A M).flip.obj n.unop)).out 3 1
    have hH := h31.mp (hG n.unop) _ (hS.exact_leftAdjointMate hA)
    have := hH.2
    exact ⟨hH.1.op, inferInstanceAs
      (Epi (((MonoidalLeftAction.curriedAction A M).flip.obj n.unop).map (ᘁS.g)).op)⟩

end Right

end Exact

section Bundled

universe w

/-- A rigid structure on a finite tensor category: left and right duals of all objects,
chosen once. -/
@[reducible]
noncomputable def FinTensorCat.rigidCategory {k : Type w} [Field k]
    (A : FinTensorCat.{w, v, u} k) : RigidCategory A.carrier :=
  Classical.choice A.rigid

namespace FinBimodCat

variable {k : Type v} [Field k] {A B : FinTensorCat.{v, v, u} k}

attribute [local instance] FinTensorCat.rigidCategory

/-- The dual of a finite bimodule category `M` between finite tensor categories `A` and
`B`: the opposite category of `M`, as a finite bimodule category from `B` to `A`, with
`b ⊙ₗ op m = op (m ⊙ᵣ ᘁb)`, `op m ⊙ᵣ a = op (ᘁa ⊙ₗ m)` and the middle associator of `M` at
the left duals. No semisimplicity is asked: the actions of `M` are exact in the acting
variable (`TensorCat.FinTensorCat.preservesFiniteLimits_leftAction_flip_obj`) and taking
left duals is left exact. -/
noncomputable def dualOp (M : FinBimodCat k A B) : FinBimodCat k B A :=
  letI := opLinear k M.carrier
  letI := dualOpLeftAction B.carrier M.carrier
  letI := dualOpRightAction A.carrier M.carrier
  { carrier := M.carrierᵒᵖ
    category := inferInstance
    preadditive := inferInstance
    linear := opLinear k M.carrier
    leftAction := dualOpLeftAction B.carrier M.carrier
    rightAction := dualOpRightAction A.carrier M.carrier
    bimodule := dualOpBimoduleCategory A.carrier B.carrier M.carrier
    isFiniteAbelian := IsFiniteAbelian.op k M.carrier
    leftAction_bilinear :=
      isRightExactBilinear_dualOpLeftAction k B.isFiniteAbelian.abelian
        (fun Z => (B.tensor_bilinear.2 Z).2.2) M.isFiniteAbelian.abelian M.rightAction_bilinear
        (B.preservesFiniteLimits_rightAction_flip_obj M.isFiniteAbelian.abelian
          M.rightAction_bilinear)
    rightAction_bilinear :=
      isRightExactBilinear_dualOpRightAction k A.isFiniteAbelian.abelian
        (fun Z => (A.tensor_bilinear.2 Z).2.2) M.isFiniteAbelian.abelian M.leftAction_bilinear
        (A.preservesFiniteLimits_leftAction_flip_obj M.isFiniteAbelian.abelian
          M.leftAction_bilinear) }

variable (M : FinBimodCat k A B)

/-- The dual of a semisimple finite bimodule category is semisimple. -/
theorem isSemisimple_dualOp [IsSemisimple M.carrier] : IsSemisimple M.dualOp.carrier :=
  isSemisimple_op k M.carrier

end FinBimodCat

end Bundled

end TensorCat
