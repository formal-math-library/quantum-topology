import Canon.Other.Proofs.Category.CocontinuousLinear
import Canon.Other.Proofs.Lemmas.Category.LocallyPresentable.LinearAdjoint
import Canon.Other.Proofs.Lemmas.Category.LoopedAction.MarkedPointExtension
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

/-!
# Linearity at a marked point

When the action on the module category is linear and cocontinuous in both variables and the internal
morphisms out of `O` are linear and cocontinuous, so is the bifunctor into the category at a marked
point. A loop balanced bifunctor which is linear in the second variable extends to a linear functor.

## Main results

* `Canon.loopTensor_isCocontinuousBilinear`: the bifunctor is linear and cocontinuous in each
  variable.
* `Canon.LoopBalanced.desc_linear`: the extension is linear.
-/

open CategoryTheory Limits MonoidalCategory MonoidalLeftAction

noncomputable section

namespace Canon

universe w v u u' uE uT

variable {k : Type w} [CommRing k]
  {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]
  {M : Type u'} [Category.{v} M] [MonoidalLeftAction A M] [BraidedModuleCategory A M]
  [Preadditive M] [Linear k M]
  [∀ X : A, (actionLeft M X).Additive] [∀ X : A, (actionLeft M X).Linear k]
  {E : Type uE} [Category.{v} E]

attribute [local instance] endofunctorMonoidalCategory

open RightActionEnd

variable {act : A ⥤ E ⥤ E} [act.Monoidal] {O : E} {G : E ⥤ A} (adj : act.flip.obj O ⊣ G)
  (c : CoendCowedge A) (μB : c.pt ⟶ (algebra adj).X)

instance loopModules_linear : Linear k (LoopModule M c μB) :=
  letI : Linear k (actionMonad (algebra adj) M).Algebra := actionMonad_algebraLinear M k
  inferInstance

variable (hA : RightDualFamily.{v} A) [HasColimitsOfSize.{v, v} M]
  [∀ X : A, PreservesColimitsOfSize.{v, v} (actionLeft M X)]

theorem loopReflect_additive : (loopReflect M c μB hA).Additive :=
  (loopReflectAdjunction M c μB hA).left_adjoint_additive

theorem loopReflect_linear :
    letI : Linear k (actionMonad (algebra adj) M).Algebra := actionMonad_algebraLinear M k
    (loopReflect M c μB hA).Linear k :=
  letI : Linear k (actionMonad (algebra adj) M).Algebra := actionMonad_algebraLinear M k
  linear_leftAdjoint (loopReflectAdjunction M c μB hA)

theorem loopTensor_obj_isCocontinuousLinear (P : E) :
    IsCocontinuousLinear k ((loopTensor adj M c μB hA).obj P) := by
  let _ : Linear k (actionMonad (algebra adj) M).Algebra := actionMonad_algebraLinear M k
  have := loopReflect_additive adj c μB hA (M := M)
  have := loopReflect_linear (k := k) adj c μB hA (M := M)
  have : ((pureModuleFunctor adj M).obj P).Additive :=
    { map_add := fun {_ _ f g} ↦ Monad.Algebra.Hom.ext
        ((actionLeft M (G.obj P)).map_add (f := f) (g := g)) }
  have : ((pureModuleFunctor adj M).obj P).Linear k :=
    { map_smul := fun f r ↦ Monad.Algebra.Hom.ext ((actionLeft M (G.obj P)).map_smul r f) }
  refine ⟨inferInstanceAs ((pureModuleFunctor adj M).obj P ⋙ loopReflect M c μB hA).Additive,
    inferInstanceAs (((pureModuleFunctor adj M).obj P ⋙ loopReflect M c μB hA).Linear k),
    inferInstance⟩

variable [Preadditive A] [Linear k A] [Preadditive E] [Linear k E] [G.Additive] [G.Linear k]
  [∀ m : M, (actionRight A m).Additive] [∀ m : M, (actionRight A m).Linear k]
  [PreservesColimitsOfSize.{v, v} G]
  [∀ m : M, PreservesColimitsOfSize.{v, v} (actionRight A m)]

theorem loopTensor_flip_isCocontinuousLinear (m : M) :
    IsCocontinuousLinear k ((loopTensor adj M c μB hA).flip.obj m) := by
  let _ : Linear k (actionMonad (algebra adj) M).Algebra := actionMonad_algebraLinear M k
  have := loopReflect_additive adj c μB hA (M := M)
  have := loopReflect_linear (k := k) adj c μB hA (M := M)
  have : ((pureModuleFunctor adj M).flip.obj m).Additive :=
    { map_add := fun {_ _ f g} ↦ Monad.Algebra.Hom.ext
        ((G ⋙ actionRight A m).map_add (f := f) (g := g)) }
  have : ((pureModuleFunctor adj M).flip.obj m).Linear k :=
    { map_smul := fun f r ↦ Monad.Algebra.Hom.ext ((G ⋙ actionRight A m).map_smul r f) }
  have : PreservesColimitsOfSize.{v, v}
      ((pureModuleFunctor adj M).flip.obj m ⋙ (actionMonad (algebra adj) M).forget) :=
    inferInstanceAs (PreservesColimitsOfSize.{v, v} (G ⋙ actionRight A m))
  have : PreservesColimitsOfSize.{v, v} ((pureModuleFunctor adj M).flip.obj m) :=
    preservesColimits_of_reflects_of_preserves _ (actionMonad (algebra adj) M).forget
  have : PreservesColimitsOfSize.{v, v} (loopReflect M c μB hA) :=
    (loopReflectAdjunction M c μB hA).leftAdjoint_preservesColimits
  exact ⟨inferInstanceAs ((pureModuleFunctor adj M).flip.obj m ⋙ loopReflect M c μB hA).Additive,
    inferInstanceAs (((pureModuleFunctor adj M).flip.obj m ⋙ loopReflect M c μB hA).Linear k),
    inferInstanceAs (PreservesColimitsOfSize.{v, v}
      ((pureModuleFunctor adj M).flip.obj m ⋙ loopReflect M c μB hA))⟩

/-- The bifunctor into the category at a marked point is linear and cocontinuous in each
variable. -/
theorem loopTensor_isCocontinuousBilinear :
    IsCocontinuousBilinear k (loopTensor adj M c μB hA) :=
  ⟨loopTensor_obj_isCocontinuousLinear adj c μB hA,
    loopTensor_flip_isCocontinuousLinear adj c μB hA⟩

omit [Preadditive M] [Linear k M] [HasColimitsOfSize.{v, v} M] in
/-- A functor into functors which is linear and cocontinuous at each object is so. -/
theorem isCocontinuous_of_flip {T : Type uT} [Category.{v} T] [Preadditive T] [Linear k T]
    [HasColimitsOfSize.{v, v} T] (B : E ⥤ M ⥤ T)
    (h : ∀ m, IsCocontinuousLinear k (B.flip.obj m)) :
    B.Additive ∧ B.Linear k ∧ PreservesColimitsOfSize.{v, v} B := by
  have hadd : B.Additive :=
    ⟨fun {_ _ f g} ↦ NatTrans.ext (funext fun m ↦ (h m).additive.map_add (f := f) (g := g))⟩
  exact ⟨hadd, ⟨fun f r ↦ NatTrans.ext (funext fun m ↦
      haveI := (h m).additive
      (h m).linear.map_smul f r)⟩,
    preservesColimits_of_evaluation B fun m ↦ (h m).preservesColimits⟩

namespace LoopBalanced

variable {L : LoopedAction act} {T : Type uT} [Category.{v} T] [Preadditive T] [Linear k T]
  [HasCoequalizers T] (Q : LoopBalanced M O L T)

omit [HasColimitsOfSize.{v, v} M] [∀ X : A, PreservesColimitsOfSize.{v, v} (actionLeft M X)]
  [Preadditive A] [Linear k A] [Preadditive E] [Linear k E] [G.Additive] [G.Linear k]
  [∀ m : M, (actionRight A m).Additive]
  [∀ m : M, (actionRight A m).Linear k] [PreservesColimitsOfSize.{v, v} G]
  [∀ m : M, PreservesColimitsOfSize.{v, v} (actionRight A m)] in
theorem desc_additive [(Q.functor.obj O).Additive] : (Q.desc M adj c μB).Additive := by
  have : (Q.descModules adj).Additive := additive_coequalizer _ _
  exact inferInstanceAs ((loopModules M c μB).ι ⋙ Q.descModules adj).Additive

omit [HasColimitsOfSize.{v, v} M] [∀ X : A, PreservesColimitsOfSize.{v, v} (actionLeft M X)]
  [Preadditive A] [Linear k A] [Preadditive E] [Linear k E] [G.Additive] [G.Linear k]
  [∀ m : M, (actionRight A m).Additive]
  [∀ m : M, (actionRight A m).Linear k] [PreservesColimitsOfSize.{v, v} G]
  [∀ m : M, PreservesColimitsOfSize.{v, v} (actionRight A m)] in
/-- The extension of a bifunctor linear in the second variable is linear. -/
theorem desc_linear [(Q.functor.obj O).Additive] [(Q.functor.obj O).Linear k] :
    (Q.desc M adj c μB).Linear k := by
  let _ : Linear k (actionMonad (algebra adj) M).Algebra := actionMonad_algebraLinear M k
  have : (actionMonad (algebra adj) M).forget.Linear k := { map_smul := fun _ _ ↦ rfl }
  have : (Q.descModules adj).Linear k := linear_coequalizer _ _ k
  exact inferInstanceAs (((loopModules M c μB).ι ⋙ Q.descModules adj).Linear k)

end LoopBalanced

end Canon

end
