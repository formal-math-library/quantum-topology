import Canon.Other.Proofs.Category.SemisimpleLinearCategory
import Canon.Other.Proofs.Lemmas.Category.LinearTensor.Splitting
import Canon.Other.Proofs.Lemmas.Category.Modular.SplitFamily
import Mathlib.CategoryTheory.Functor.Currying

/-!
# The tensor product of finite semisimple linear categories

Over an algebraically closed field the Cauchy completion of the tensor product of two finite
semisimple linear categories is again finite semisimple; its simple objects are the pairs of
simple objects.
-/

universe w v u

noncomputable section

namespace Canon.SemisimpleLinearCategory

open CategoryTheory Limits Idempotents

attribute [local instance] karoubiLinear Mat_.linear

variable {k : Type w} [Field k] [IsAlgClosed k]

/-- Over an algebraically closed field the endomorphisms of a simple object of a finite semisimple
linear category are scalars. -/
instance hasScalarEnd_rep (C : SemisimpleLinearCategory.{w, v, u} k) (s : SimpleClass C.carrier) :
    HasScalarEnd_o k s.rep :=
  HasScalarEnd_o.of_finrank k (finrank_endomorphism_simple_eq_one k s.rep)

/-- The Cauchy completion of the tensor product of two finite semisimple linear categories is
split by the pairs of representatives of their simple classes. -/
theorem isSplittingFamily_tensor (C D : SemisimpleLinearCategory.{w, v, u} k) :
    IsSplittingFamily k fun p : SimpleClass C.carrier × SimpleClass D.carrier =>
      (LinearTensor.toCompletion k C.carrier D.carrier).obj ⟨p.1.rep, p.2.rep⟩ :=
  LinearTensor.isSplittingFamily_completion (isSplittingFamily_simpleRep k)
    (isSplittingFamily_simpleRep k)

/-- The tensor product `C ⊠ D` of finite semisimple linear categories: the idempotent completion
of the category of formal finite direct sums of their tensor product of linear categories.


-/
def tensor (C D : SemisimpleLinearCategory.{w, v, u} k) :
    SemisimpleLinearCategory.{w, v, max u v 1} k where
  carrier := Karoubi (Mat_ (LinearTensor k C.carrier D.carrier))
  category := inferInstance
  abelian := abelianOfGeneralisedInverse _ fun f =>
    (isSplittingFamily_tensor C D).exists_generalisedInverse f
  linear := karoubiLinear k (Mat_ (LinearTensor k C.carrier D.carrier))
  isSemisimple := (isSplittingFamily_tensor C D).isSemisimpleCategory
  finiteDimensional_hom := (isSplittingFamily_tensor C D).finite_hom_all
  finite_simpleClass := (isSplittingFamily_tensor C D).finite_simpleClass

/-- The bifunctor that sends a pair of objects to the same pair in the tensor product, and a pair
of morphisms to their tensor product.

-/
def boxTimes (C D : SemisimpleLinearCategory.{w, v, u} k) :
    C.carrier ⥤ D.carrier ⥤ (tensor C D).carrier :=
  LinearTensor.pair k C.carrier D.carrier ⋙
    (Functor.whiskeringRight _ _ _).obj (LinearTensor.toCompletion k C.carrier D.carrier)

end Canon.SemisimpleLinearCategory
