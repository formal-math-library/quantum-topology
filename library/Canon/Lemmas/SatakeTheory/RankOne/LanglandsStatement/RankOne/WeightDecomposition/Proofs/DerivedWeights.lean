import Canon.Lemmas.Algebra.Homology.DerivedCategory.SplitClassification
import Canon.Lemmas.InfinityCat.EquivalenceOfHomotopyCategory
import Canon.Lemmas.InfinityCat.LocalizationDescent
import Canon.Lemmas.InfinityCat.ProductColimits
import Canon.Lemmas.InfinityCat.ProductHoEquivalence
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassifyingStack.Sections.Proofs.DerivedColimits
import Canon.Lemmas.SatakeTheory.RankOne.IntegerShape
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.WeightDecomposition.WeightFunctor

/-!
# The derived category of representations of a diagonalisable group splits into weights

If exact functors from split comodules to split comodules over the ground field have exact right
adjoints and are jointly an equivalence, then the functors that they induce on derived
infinity-categories are jointly an equivalence with the product. In particular the derived
category of comodules over `k[X]` is the product over `X` of derived categories of vector spaces.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe u

open CategoryTheory Limits Simplicial SSet InfinityCat
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.IsDerivedRepresentationCategory

open _root_.DerivedGeometry
open _root_.DerivedGeometry.ComoduleTuple SatakeTheory.RankOne.DerivedGeometry.ComoduleTuple
  CobordismGeneral.Localisation

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [Bialgebra k H]

/-- Complexes of comodules, seen in the derived category, are a localisation. -/
theorem isLocalization_toCochainFunctor_comp_Q {H : Type u} [CommRing H]
    [Bialgebra k H] [HasDerivedCategory.{u + 1} (Comod.{u, u, u} k H)] :
    (toCochainFunctor k H ⋙ DerivedCategory.Q).IsLocalization (pointQuasiIsos k H) :=
  let W := HomologicalComplex.quasiIso (Comod.{u, u, u} k H) (ComplexShape.up ℤ)
  let E := (toCochainFunctor k H).asEquivalence
  Functor.IsLocalization.of_equivalence_source DerivedCategory.Q W _ _ E.symm
    (fun _ _ f hf => MorphismProperty.le_isoClosure _ _
      ((W.arrow_mk_iso_iff (((Functor.mapArrowFunctor _ _).mapIso E.counitIso).app
        (Arrow.mk f))).2 hf))
    (fun _ _ _ hf => Localization.inverts DerivedCategory.Q W _ hf)
    ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight E.counitIso _ ≪≫
      Functor.leftUnitor _)

end SatakeTheory.RankOne.DerivedGeometry.IsDerivedRepresentationCategory

end
