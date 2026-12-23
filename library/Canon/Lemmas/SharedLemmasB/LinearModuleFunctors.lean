/-
Linear module functors, with and without bundled categories.
-/
import Canon.CategoryTheory.Monoidal.Center.Lagrangian
import Canon.DefectTQFT.ModuleCategory.Bicategory

/-!
# Linear module functors

The 1-morphisms of the bicategory of linear module categories are `LinearModuleCat.Hom`; between
categories that are not bundled the same functors are `LinearModuleFunctor`.  They have the same
transformations.

## Main definitions

* `SharedLemmasB.linearModuleFunctorEquiv`: the two kinds of linear module functors agree.
* `SharedLemmasB.linearModuleFunctorHomEquiv`: so do their transformations.
-/

universe w v u v' u'

open CategoryTheory DefectTQFT

namespace SharedLemmasB

variable {k : Type w} [Field k] {C : Type u'} [Category.{v'} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {M N : LinearModuleCat.{w, v, u} k C}

/-- A 1-morphism of linear module categories is a linear module functor between them. -/
def linearModuleFunctorEquiv :
    LinearModuleCat.Hom M N ≃ LinearModuleFunctor k C M.carrier N.carrier where
  toFun F := { toFunctor := F.functor }
  invFun F := { functor := F.toFunctor }

/-- A 2-morphism of linear module categories is a transformation of module functors. -/
def linearModuleFunctorHomEquiv (F G : LinearModuleCat.Hom M N) :
    (F ⟶ G) ≃ ((linearModuleFunctorEquiv F).toModuleFunctor ⟶
      (linearModuleFunctorEquiv G).toModuleFunctor) where
  toFun τ := ⟨τ.1, fun c m => (τ.2 c m).symm⟩
  invFun τ := ⟨τ.natTrans, fun c m => (τ.comm c m).symm⟩

end SharedLemmasB
