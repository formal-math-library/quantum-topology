import Canon.InfinityCat.Monad
import Canon.Lemmas.CobordismGeneral.Localisation.NatEquiv
import Canon.Lemmas.InfinityCat.Monadicity.OppositeAdjunction
import Canon.Lemmas.InfinityCat.Monadicity.OppositeLimits

/-!
# Comonadicity by opposites

A functor with a right adjoint is comonadic when its opposite, which has a left adjoint, is
monadic: comonads and comodules are monads and modules on the opposite, conservativity is
self-dual and split cosimplicial objects with preserved limits become split simplicial objects
with preserved colimits.

## Main results

* `InfinityCat.comonadic_conditions_iff_opposite`
-/

universe u

open CategoryTheory SSet Simplicial
open CobordismGeneral.Localisation

namespace SatakeTheory.RankOne.InfinityCat

open _root_.InfinityCat

variable {C D : SSet.{u}}

/-- A functor is conservative and has preserved totalisations of the cosimplicial objects that it
splits exactly when its opposite is conservative and has preserved realisations of the simplicial
objects that it splits. -/
theorem comonadic_conditions_iff_opposite [Quasicategory C] [Quasicategory D] (F : C ⟶ D) :
    (IsConservative F ∧
        ∀ V : CosimplicialObjectIn C, IsFSplit F V → HasPreservedTotalization F V) ↔
      (IsConservative (opFunctor.map F) ∧ ∀ V : SimplicialObjectIn C.op,
        IsGSplit (opFunctor.map F) V → HasPreservedRealization (opFunctor.map F) V) := by
  refine and_congr (isConservative_opFunctor_map_iff F).symm ⟨fun h V hV => ?_, fun h V hV => ?_⟩
  · obtain ⟨V, rfl⟩ := opSimplicialObject_surjective V
    exact (hasPreservedTotalization_iff_opposite F V).1
      (h V ((isGSplit_opSimplicialObject_iff F V).1 hV))
  · exact (hasPreservedTotalization_iff_opposite F V).2
      (h _ ((isGSplit_opSimplicialObject_iff F V).2 hV))

end SatakeTheory.RankOne.InfinityCat
