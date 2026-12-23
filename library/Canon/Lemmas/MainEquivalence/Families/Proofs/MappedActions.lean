import Canon.Lemmas.LanglandsTheory.Family.KeepColoursCoCartesian
import Canon.Lemmas.MainEquivalence.Families.Proofs.PointActions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.KeptLifts

/-!
# Images of objects with an action

A group acts on an object over an operator.  A functor over a functor of the operators takes it to
an object over the image of the operator with an action.  For example the colours of sheaves on the
spaces of chains on a curve are sheaves on the local spaces with the same actions.

## Main definitions and results

* `SatakeTheory.MainEquivalence.Deck.ActedOver.map`: images of actions.
* `SatakeTheory.MainEquivalence.keepsLifts_automorphicColours`: the colours.
-/

noncomputable section

universe u

open CategoryTheory SSet InfinityCat ClassicalLanglands LanglandsStatement AlgebraicGeometry
  LanglandsTheory
open InfinityCat.SegalFibration (mapHo)

namespace SatakeTheory.MainEquivalence

/-- Functors that keep lifts take actions to actions. -/
def Deck.ActedOver.map {G : Type} [Group G] {𝒳 𝒴 𝒮 𝒯 : Type*} [Category* 𝒳] [Category* 𝒴]
    [Category* 𝒮] [Category* 𝒯] {P : 𝒳 ⥤ 𝒮} {P' : 𝒴 ⥤ 𝒯} {Φ : 𝒮 ⥤ 𝒯} {F : 𝒳 ⥤ 𝒴} {o : 𝒮}
    {ρ : G → (o ⟶ o)} (hF : KeepsLifts P P' Φ F) (X : ActedOver P ρ) :
    ActedOver P' fun σ => Φ.map (ρ σ) where
  obj := F.obj X.obj
  obj_eq := @IsHomLift.domain_eq _ _ _ _ P' _ _ _ _ _ _ (hF.isHomLift (IsHomLift.id X.obj_eq))
  move σ := F.mapIso (X.move σ)
  isHomLift_move σ := hF.isHomLift (X.isHomLift_move σ)
  move_mul σ τ := (congrArg F.map (X.move_mul σ τ)).trans (F.map_comp _ _)

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}

/-- The colours of sheaves on the spaces of chains. -/
theorem keepsLifts_automorphicColours
    (hα : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
    (hα' : IsCoCartesianFibration (automorphicFamily.proj k H X)) :
    KeepsLifts (indexFunctor (globalAutomorphicFamily.proj χ hχ))
      (indexFunctor (automorphicFamily.proj k H X)) HeckeActionOperad.algebraPart
        (mapHo (globalAutomorphicFamily.keepColours χ hχ)) := by
  have := hα.1
  have := hα'.1
  have := quasicategory_of_innerFibration (globalAutomorphicFamily.proj χ hχ)
  have := quasicategory_of_innerFibration (automorphicFamily.proj k H X)
  exact keepsLifts_mapHo hα (globalAutomorphicFamily.keepColours_proj χ hχ) fun {e} he =>
    (isCoCartesianEdge_iff_isLocallyCoCartesianEdge hα' _).2
      (isLocallyCoCartesianEdge_keepColours χ hχ e he)

end SatakeTheory.MainEquivalence

end
