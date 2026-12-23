import Canon.Other.Proofs.Category.Semisimple.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Presentable.Finite
import Mathlib.RingTheory.Finiteness.Defs

/-!
# Ind-completions of finite semisimple categories

A linear category is the ind-completion of a finite semisimple category when it is an abelian
category with all small coproducts, generated as such by finitely many compact simple objects
with finite-dimensional spaces of morphisms between them. We also define functors that preserve
compact objects.
-/

universe w v v' u u'

namespace Canon

open CategoryTheory Limits

/-- A functor preserves compact objects if it sends every compact object, that is every object
whose Hom functor commutes with small filtered colimits, to a compact object.


-/
def IsCompactPreserving {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    (F : C ⥤ D) : Prop :=
  ∀ X : C, IsFinitelyPresentable.{v} X → IsFinitelyPresentable.{v'} (F.obj X)

/-- A `k`-linear category is the ind-completion of a finite semisimple category if it is abelian,
has small coproducts, has finitely many classes of simple objects, all of them compact and with
finite-dimensional spaces of morphisms, and each object is a small coproduct of simple objects.


-/
class IsIndFiniteSemisimple (k : Type w) [Field k] (M : Type u) [Category.{v} M] [Abelian M]
    [Linear k M] : Prop where
  hasCoproducts : HasCoproducts.{v} M
  finite_simpleClass : Finite (SimpleClass M)
  finiteDimensional_hom : ∀ S T : M, Simple S → Simple T → Module.Finite k (S ⟶ T)
  isFinitelyPresentable_simple : ∀ S : M, Simple S → IsFinitelyPresentable.{v} S
  exists_simple_cofan : ∀ X : M, ∃ (ι : Type v) (f : ι → M) (c : Cofan f),
    (∀ i, Simple (f i)) ∧ Nonempty (IsColimit c) ∧ Nonempty (c.pt ≅ X)

end Canon
