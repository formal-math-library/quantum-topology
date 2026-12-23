import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.PerfectStacks.Proofs.QuotientRegular

/-!
# The square of a base change of an affine left fibration on monoidal homotopy categories

For a pullback square of prestacks along an affine left fibration the two composites of pullbacks
on monoidal homotopy categories agree by a monoidal isomorphism whose components are
identifications of objects, and all its exchange maps are invertible.

See more: Ben-Zvi, Francis and Nadler, Proposition 3.10.

## Main results

* `LanglandsSpectral.RankOne.exists_baseChangeSquare`
* `CategoryTheory.app_unit_comp_map_η`: a monoidal isomorphism of composites at the units.
-/

universe u

open DerivedGeometry SatakeTheory.RankOne.DerivedGeometry DerivedGeometry.Prestack
  SatakeTheory.RankOne.DerivedGeometry.Prestack
open CategoryTheory Simplicial MonoidalCategory Opposite SSet InfinityCat
open InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RankOne

open Functor.LaxMonoidal Functor.OplaxMonoidal

/-- A monoidal map between composites carries the comparisons of units to each other. -/
theorem app_unit_comp_map_η {A B A' B' : Type*} [Category A] [Category B] [Category A']
    [Category B'] [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory A']
    [MonoidalCategory B'] {P : A ⥤ B} {Q : A ⥤ A'} {P' : A' ⥤ B'} {Q' : B ⥤ B'} [P.Monoidal]
    [Q.Monoidal] [P'.Monoidal] [Q'.Monoidal] (e : Q ⋙ P' ⟶ P ⋙ Q') [NatTrans.IsMonoidal e] :
    e.app (𝟙_ A) ≫ Q'.map (η P) ≫ η Q' = P'.map (η Q) ≫ η P' := by
  have h : (ε P' ≫ P'.map (ε Q)) ≫ e.app (𝟙_ A) = ε Q' ≫ Q'.map (ε P) := by
    simpa using NatTrans.IsMonoidal.unit (τ := e)
  rw [← cancel_epi (ε P' ≫ P'.map (ε Q)), ← Category.assoc, h]
  simp [← Functor.map_comp_assoc]

end SatakeTheory.RankOne.LanglandsSpectral.RankOne

namespace SatakeTheory.RankOne.LanglandsSpectral.RankOne

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hm : IsCoCartesianFamily (moduleFamilyProj k))

/-- **The square of a base change of an affine left fibration.** -/
theorem exists_baseChangeSquare {P B Y Z : Prestack k} (p : P ⟶ B)
    (hp : leftFibrations (Hom.points p)) (ha : IsAffineMorphism (Hom.points p)) (f : Z ⟶ B)
    {a : Y ⟶ P} {p' : Y ⟶ Z} (w : a ≫ p = p' ≫ f)
    (hsq : IsPullback (Hom.points a) (Hom.points p') (Hom.points p) (Hom.points f)) :
    ∃ e : pullbackColourMap hm f ⋙ pullbackColourMap hm p' ≅
        pullbackColourMap hm p ⋙ pullbackColourMap hm a,
      NatTrans.IsMonoidal e.hom ∧ (∀ A, ∃ h, e.hom.app A = eqToHom h) ∧
      ∀ {ΓP : Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hm P)) ⥤
          Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hm B))}
        (adjP : pullbackColourMap hm p ⊣ ΓP)
        {Γ : Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hm Y)) ⥤
          Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hm Z))}
        (adj : pullbackColourMap hm p' ⊣ Γ) (M), IsIso (adjP.exchangeMap adj e.hom M) := by
  have hT := isEquivalence_toAnimated (k := k)
  have hpd := leftFibrations_dgPointsMap p hp
  have had := isAffineMorphism_dgPointsMap p hp hT ha
  have hq₁ : IsCoCartesianFibration (moduleOneProj k) :=
    hm.1.of_isPullback isPullback_moduleOneProj
  have hsqd := isPullback_dgPointsMap_of_points hsq w
  have hp'l : leftFibrations (Hom.points p') :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp) hsq hp
  have := animatedAlgebras.quasicategory k
  have := pointSlice.quasicategory_base B
  have hp'a : IsAffineMorphism (Hom.points p') :=
    ha.of_isPullback_over hp B.property
      (by rw [Hom.points_proj f]; exact Z.property) hsq
  obtain ⟨G, adjG, -, hP, -⟩ := exists_affinePushforward p hpd had
    (underlyingQCat (qcohMonoidal hm B)).property (underlyingQCat (qcohMonoidal hm P)).property
  obtain ⟨G', adjG', -⟩ := exists_affinePushforward p' (leftFibrations_dgPointsMap p' hp'l)
    (isAffineMorphism_dgPointsMap p' hp'l hT hp'a)
    (underlyingQCat (qcohMonoidal hm Z)).property (underlyingQCat (qcohMonoidal hm Y)).property
  have hQ : underlyingPullback p ≫ underlyingPullback a =
      underlyingPullback f ≫ underlyingPullback p' := by
    rw [← underlyingPullback_comp, ← underlyingPullback_comp, w]
  have hsq' : pullback f ≫ pullback p' = pullback p ≫ pullback a := by
    rw [← pullback_comp, ← pullback_comp, w]
  obtain ⟨e, hmon, he⟩ := exists_strictColourSquare (Y := qcohMonoidal hm B)
    (X₁ := qcohMonoidal hm P) (X₂ := qcohMonoidal hm Z) (X := qcohMonoidal hm Y)
    (isSymMonFunctor_pullback hm p) (isSymMonFunctor_pullback hm f)
    (isSymMonFunctor_pullback hm a) (isSymMonFunctor_pullback hm p') hsq'
  have hexch := Adjunction.isExchangeEquivalence_of_isStronglyFinal adjG adjG'
    (ObjectProperty.homMk (underlyingPullback f)) (ObjectProperty.homMk (underlyingPullback a)) hQ
    fun d => isStronglyFinal_mapSquare_of_leftFibration hm.1 hq₁ p hp hP adjG f hsqd hQ d
  exact ⟨e, hmon, he, fun {_} adjP {_} adj M =>
    isIso_exchangeMap_of_isExchangeEquivalence (Y := qcohMonoidal hm B)
      (X₁ := qcohMonoidal hm P) (X₂ := qcohMonoidal hm Z) (X := qcohMonoidal hm Y)
      (isSymMonFunctor_pullback hm p) (isSymMonFunctor_pullback hm f)
      (isSymMonFunctor_pullback hm a) (isSymMonFunctor_pullback hm p') hsq' hexch adjP adj e he M⟩

end SatakeTheory.RankOne.LanglandsSpectral.RankOne

end
