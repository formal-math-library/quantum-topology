import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.SatakeReadings

/-!
# Maps of modules without representations

Modules without colours over the sources of a Satake map have the same maps as their values in the
automorphic family.

## Main results

* `SatakeTheory.MainEquivalence.existsUnique_map_satakeValues`
-/

universe u

open CategoryTheory Limits AlgebraicGeometry SSet DerivedGeometry ClassicalLanglands InfinityCat
  LanglandsStatement
open InfinityCat.SegalFibration (mapHo)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} (hχ : IsDetRatio χ)
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))

include hS hG hL hA

/-- **Modules without representations** have the same maps as their values. -/
theorem existsUnique_map_satakeValues {s : ℕ}
    {v w : ((truncation 2).obj (plainPart (satakeFamily.proj hχ S))).HomotopyCategory}
    (hv : (indexFunctor (plainProj (satakeFamily.proj hχ S))).obj v = PlainOperator.moduleObject s)
    (hw : (indexFunctor (plainProj (satakeFamily.proj hχ S))).obj w = PlainOperator.moduleObject s)
    {e : (satakeValues hχ S).obj v ⟶ (satakeValues hχ S).obj w}
    (he : (indexFunctor (globalAutomorphicFamily.proj χ hχ)).IsHomLift
      (𝟙 (PlainOperator.toHecke.obj (PlainOperator.moduleObject s))) e) :
    ∃! b : v ⟶ w, (indexFunctor (plainProj (satakeFamily.proj hχ S))).IsHomLift
      (𝟙 (PlainOperator.moduleObject s)) b ∧ (satakeValues hχ S).map b = e := by
  have := hA.1
  have hq : IsCoCartesianFibration (plainProj (globalAutomorphicFamily.proj χ hχ)) :=
    .of_isPullback (.of_hasPullback _ _) hA
  have := hq.1
  have := quasicategory_of_innerFibration (globalAutomorphicFamily.proj χ hχ)
  have := quasicategory_of_innerFibration (plainProj (globalAutomorphicFamily.proj χ hχ))
  have hp := isPullbackFunctor_mapHo (IsPullback.of_hasPullback
    (globalAutomorphicFamily.proj χ hχ) (nerveMap PlainOperator.toHecke.{u + 1}))
  have hi := identifiesModules_plainSource hχ hS hG hL hA
  have hk := (keepsActions_plainSource hχ hS hG hL hA).modules
  have hF : mapHo (plainSource hχ S) ⋙ mapHo (pullback.fst _ _) = satakeValues hχ S :=
    (SegalFibration.mapHo_comp _ _).symm.trans (congrArg mapHo (pullback.lift_fst _ _ _))
  have ho {x} (hx : (indexFunctor (plainProj (satakeFamily.proj hχ S))).obj x =
      PlainOperator.moduleObject s) : (indexFunctor (plainProj
        (globalAutomorphicFamily.proj χ hχ))).obj ((mapHo (plainSource hχ S)).obj x) =
          PlainOperator.moduleObject s :=
    have : (indexFunctor (plainProj (globalAutomorphicFamily.proj χ hχ))).IsHomLift
      (𝟙 (PlainOperator.moduleObject s)) ((mapHo (plainSource hχ S)).map (𝟙 x)) :=
        hk.isHomLift (IsHomLift.id hx)
    IsHomLift.domain_eq _ (𝟙 (PlainOperator.moduleObject s)) ((mapHo (plainSource hχ S)).map (𝟙 x))
  have key (F) (hF : mapHo (plainSource hχ S) ⋙ mapHo (pullback.fst _ _) = F)
      {e : F.obj v ⟶ F.obj w} (he : (indexFunctor (globalAutomorphicFamily.proj χ hχ)).IsHomLift
        (𝟙 (PlainOperator.toHecke.obj (PlainOperator.moduleObject s))) e) :
      ∃! b : v ⟶ w, (indexFunctor (plainProj (satakeFamily.proj hχ S))).IsHomLift
        (𝟙 (PlainOperator.moduleObject s)) b ∧ F.map b = e := by
    subst hF
    rw [← CategoryTheory.Functor.map_id] at he
    obtain ⟨d, ⟨hd, rfl⟩, hd'⟩ := hp.existsUnique_hom (𝟙 (PlainOperator.moduleObject s)) (ho hv)
      (ho hw) e he
    obtain ⟨b, ⟨hb, rfl⟩, hb'⟩ := hi hv hw hd
    exact ⟨b, ⟨hb, rfl⟩, fun b' h => hb' b' ⟨h.1, hd' _ ⟨hk.isHomLift h.1, h.2⟩⟩⟩
  exact key _ hF he

end SatakeTheory.MainEquivalence

end
