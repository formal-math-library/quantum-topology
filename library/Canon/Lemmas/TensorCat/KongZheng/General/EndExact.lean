/-
Composition of bimodule endofunctors is right exact in each variable.
-/
import Canon.Lemmas.TensorCat.Equivalence.Linear
import Canon.Lemmas.TensorCat.KongZheng.General.Cokernel
import Canon.Lemmas.TensorCat.RightExactLinear
import Canon.TensorCat.BimoduleEndBimodule
import Canon.TensorCat.CentralBimoduleAction

/-!
# Exactness for bimodule endofunctors

Let `M` be a finite bimodule category whose bimodule endofunctors form a finite linear abelian
category. Colimits of endofunctors are then computed at the objects of `M`.

* `TensorCat.FinBimodCat.isRightExactBilinear_curriedTensor_endCat`: composition of endofunctors is
  right exact in each variable.
* `TensorCat.FinBimodCat.isRightExactBilinear_rightAction_endBimodule`,
  `TensorCat.FinBimodCat.isRightExactBilinear_leftAction_endBimodule`: so are the actions of the two
  centres on the endofunctors.
-/

noncomputable section

namespace TensorCat.FinBimodCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open DrinfeldCenter (linearMonoidalCat)

universe w v

section Mop

variable {V : Type*} [Category* V]

/-- A right exact functor stays right exact on the monoidal opposites. -/
theorem preservesFiniteColimits_mop (Φ : V ⥤ V) [PreservesFiniteColimits Φ] :
    PreservesFiniteColimits (unmopFunctor V ⋙ Φ ⋙ mopFunctor V) :=
  have := (MonoidalOpposite.unmopEquiv V).isEquivalence_functor
  have := (MonoidalOpposite.mopEquiv V).isEquivalence_functor
  have : PreservesFiniteColimits (unmopFunctor V) :=
    inferInstanceAs (PreservesFiniteColimits (MonoidalOpposite.unmopEquiv V).functor)
  have : PreservesFiniteColimits (mopFunctor V) :=
    inferInstanceAs (PreservesFiniteColimits (MonoidalOpposite.mopEquiv V).functor)
  have := comp_preservesFiniteColimits Φ (mopFunctor V)
  comp_preservesFiniteColimits _ _

end Mop

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, v, v} k} {M : FinBimodCat k C D}

/-- A functor to the endofunctors preserves finite colimits when its values at the objects do. -/
theorem preservesFiniteColimits_of_comp_evalAt {J : Type*} [Category* J] (F : J ⥤ M.oppositeEndCat)
    [∀ m, PreservesFiniteColimits (F ⋙ M.evalAt m)] : PreservesFiniteColimits F :=
  ⟨fun _ _ _ => ⟨fun {_} => ⟨fun hc =>
    ⟨isColimitOfPointwise fun m => isColimitOfPreserves (F ⋙ M.evalAt m) hc⟩⟩⟩⟩

variable [IsFiniteAbelian k M.endCat]

/-- The value at an object is right exact in the endofunctor. -/
theorem preservesFiniteColimits_evalAt (m : M.carrier) :
    PreservesFiniteColimits (M.evalAt m) := by
  let e : M.endCat ≌ M.oppositeEndCat := MonoidalOpposite.unmopEquiv M.oppositeEndCat.carrier
  have : e.functor.Additive := ⟨rfl⟩
  have : e.functor.Linear k := ⟨fun _ _ => rfl⟩
  have : IsFiniteAbelian k M.oppositeEndCat := IsFiniteAbelian.of_equivalence k e
  let _ := IsLocallyFinite.toAbelian k M.oppositeEndCat
  let _ := IsLocallyFinite.toAbelian k M.carrier
  have : (M.evalAt m).Additive := ⟨rfl⟩
  have {F G : M.oppositeEndCat} (f : F ⟶ G) : PreservesColimit (parallelPair f 0) (M.evalAt m) :=
    BimoduleCokernel.preservesColimit_eval m f
  exact Functor.preservesFiniteColimits_of_preservesCokernels _

/-- Composition with an endofunctor is right exact. -/
theorem preservesFiniteColimits_tensorLeft_oppositeEndCat (F : M.oppositeEndCat) :
    PreservesFiniteColimits (tensorLeft F) := by
  have (m : M.carrier) : PreservesFiniteColimits (tensorLeft F ⋙ M.evalAt m) :=
    preservesFiniteColimits_evalAt (F.toFunctor.obj m)
  exact preservesFiniteColimits_of_comp_evalAt _

theorem preservesFiniteColimits_tensorRight_oppositeEndCat (F : M.oppositeEndCat) :
    PreservesFiniteColimits (tensorRight F) := by
  have (m : M.carrier) : PreservesFiniteColimits (tensorRight F ⋙ M.evalAt m) :=
    have := preservesFiniteColimits_evalAt m
    have := F.isRightExactLinear.2.2
    comp_preservesFiniteColimits (M.evalAt m) F.toFunctor
  exact preservesFiniteColimits_of_comp_evalAt _

/-- Composition before an endofunctor is right exact. -/
theorem preservesFiniteColimits_tensorLeft_endCat (X : M.endCat) :
    PreservesFiniteColimits (tensorLeft X) := by
  have := preservesFiniteColimits_tensorRight_oppositeEndCat (M := M) X.unmop
  exact preservesFiniteColimits_mop (tensorRight X.unmop)

theorem preservesFiniteColimits_tensorRight_endCat (X : M.endCat) :
    PreservesFiniteColimits (tensorRight X) := by
  have := preservesFiniteColimits_tensorLeft_oppositeEndCat (M := M) X.unmop
  exact preservesFiniteColimits_mop (tensorLeft X.unmop)

variable (M)

/-- **Composition of bimodule endofunctors** is right exact and linear in each variable. -/
theorem isRightExactBilinear_curriedTensor_endCat :
    IsRightExactBilinear k (curriedTensor M.endCat) :=
  ⟨fun X => ⟨inferInstanceAs (tensorLeft X).Additive, inferInstanceAs ((tensorLeft X).Linear k),
      preservesFiniteColimits_tensorLeft_endCat X⟩,
    fun X => ⟨inferInstanceAs (tensorRight X).Additive, inferInstanceAs ((tensorRight X).Linear k),
      preservesFiniteColimits_tensorRight_endCat X⟩⟩

/-- The forgetful functor of the centre of the endofunctors is right exact. -/
theorem preservesFiniteColimits_forget_endCat :
    PreservesFiniteColimits (DrinfeldCenter.forget M.endCat.carrier) := by
  let _ := IsLocallyFinite.toAbelian k M.endCat
  have := preservesFiniteColimits_tensorLeft_endCat (M := M)
  have := preservesFiniteColimits_tensorRight_endCat (M := M)
  have : HasFiniteColimits M.endCat := Abelian.hasFiniteColimits
  exact DrinfeldCenter.preservesFiniteColimits_forget

section Actions

attribute [local instance] sectLUnitMonoidal sectRUnitMonoidal endofunctorMonoidalCategory
  CentralBimodule.leftAction CentralBimodule.rightAction

/-- **The right action** of the centre of `D` on the endofunctors is right exact and linear in each
variable. -/
theorem isRightExactBilinear_rightAction_endBimodule : IsRightExactBilinear k
    (MonoidalRightAction.curriedAction (linearMonoidalCat k D.carrier) M.endBimodule.carrier) := by
  have h := isRightExactBilinear_curriedTensor_endCat M
  have hF : IsRightExactLinear k (M.endBimodule.right ⋙ DrinfeldCenter.forget M.endCat.carrier) :=
    IsRightExactLinear.comp (B := linearMonoidalCat k M.endCat.carrier)
      ⟨M.endBimodule.additive_right _, M.endBimodule.linear_right _,
        M.endBimodule.preservesFiniteColimits_right _⟩
      ⟨⟨rfl⟩, ⟨fun _ _ => rfl⟩, preservesFiniteColimits_forget_endCat M⟩
  exact ⟨fun b => h.2 ((DrinfeldCenter.forget M.endCat.carrier).obj (M.endBimodule.right.obj b)),
    fun x => hF.comp (h.1 x)⟩

/-- **The left action** of the centre of `C` on the endofunctors is right exact and linear in each
variable. -/
theorem isRightExactBilinear_leftAction_endBimodule : IsRightExactBilinear k
    (MonoidalLeftAction.curriedAction (linearMonoidalCat k C.carrier) M.endBimodule.carrier) := by
  have h := isRightExactBilinear_curriedTensor_endCat M
  have hF : IsRightExactLinear k (M.endBimodule.left ⋙ DrinfeldCenter.forget M.endCat.carrier) :=
    IsRightExactLinear.comp (B := linearMonoidalCat k M.endCat.carrier)
      ⟨M.endBimodule.additive_left _, M.endBimodule.linear_left _,
        M.endBimodule.preservesFiniteColimits_left _⟩
      ⟨⟨rfl⟩, ⟨fun _ _ => rfl⟩, preservesFiniteColimits_forget_endCat M⟩
  exact ⟨fun b => h.1 ((DrinfeldCenter.forget M.endCat.carrier).obj (M.endBimodule.left.obj b)),
    fun x => hF.comp (h.2 x)⟩

end Actions

end TensorCat.FinBimodCat
