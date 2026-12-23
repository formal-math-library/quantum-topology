import Canon.LanglandsStatement.SatakeFunctor.CrystalFamily
import Canon.Lemmas.DerivedGeometry.AnimatedDG.MappingKan
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.SatakeTheory.Existence.FamilyTuples
import Canon.Lemmas.SatakeTheory.Existence.KeptColours

/-!
# Sheaves over a tuple of colours

The sheaves on spaces over the factorisation operations that lift backwards along the parts of
operators that keep colours are, over a tuple of colours, families of sheaves over the single
colours.

## Main results

* `SatakeTheory.selectsPosition_positionMap`: the map to one colour selects its position.
* `SatakeTheory.hasProductFibre_sheafFamily`
-/

universe u

open CategoryTheory Limits SSet CartesianMonoidalCategory InfinityCat DerivedGeometry
  LanglandsStatement LanglandsTheory
open LanglandsSpectral (hasPartitionExtensions_of_isCoCartesianFamily)

namespace SatakeTheory

/-- The map to the colour at one position selects this position. -/
theorem selectsPosition_positionMap (S : FactorisationOperad.{u + 1}) (b : Fin S.index.card) :
    SelectsPosition FactorisationOperad.toFinPtd (positionMap S b) b where
  card_eq_one := rfl
  eq_some_iff := ⟨eq_of_positionIndex, fun h => h ▸ positionIndex_self b _⟩

variable {k : Type u} [Field k] [CharZero k] {V : SSet.{u + 1}}
  {ω : V ⟶ nerve FactorisationOperation.{u + 1}} {a : V ⟶ animatedAlgebras k}

/-- **The sheaves over a tuple of colours** are families of sheaves over the single colours. -/
theorem hasProductFibre_sheafFamily
    (hV : leftFibrations (lift (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k))))
    {S : FactorisationOperad.{u + 1}}
    (hS : ∀ b, LiftsAlongParts (π := FactorisationOperad.toFinPtd)
      (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k))
      (ComposableArrows.mk₁ (positionMap S b)))
    [h : InnerFibration (sheafFamily.proj ω a)]
    (hq : IsCoCartesianFibration (sheafFamily.proj ω a)) :
    HasProductFibre (sheafFamily.proj ω a) (positionMap S) :=
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have : InnerFibration (correspondenceFamily.proj (π := FactorisationOperad.toFinPtd)
    (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k)) (moduleFamilyProj k)) := h
  hasProductFibre_family Function.bijective_id (selectsPosition_positionMap S) hV hS hm.1
    (hasPartitionExtensions_of_isCoCartesianFamily hm) hq

end SatakeTheory
