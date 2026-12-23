import Canon.Lemmas.MainEquivalence.Hecke.Proofs.SplitValues

/-!
# Sheaves with a map that splits where points coincide

A map between two sheaves near tuples of points is given.  If it is a split epimorphism at the
tuples of distinct points of every collision of labels, then the Hecke colours of the two sheaves
have the same value at a chain, as soon as these values are invertible.

## Main results

* `MainEquivalence.pullbackClass_satake_eq_of_isSplitEpi`: **the two values agree.**
-/

noncomputable section

universe u

open CategoryTheory Simplicial SSet DerivedGeometry InfinityCat LanglandsStatement LanglandsTheory
  LanglandsSpectral AlgebraicGeometry SatakeTheory SatakeTheory.MainEquivalence SatakeTheory.LocalHecke
  SatakeTheory.Tori
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack hiding deRhamMap
open HopfAlgebra (IsReductive)
open LanglandsTheory.RanTuples (Labels)
open LanglandsStatement.FactorisationOperation (identity)
open SSet.Truncated (HomotopyCategory)

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {W : Prestack k} {n : ℕ} {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {S : representationFamily X W ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X W) (automorphicFamily.proj k H X) S)
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))) (hH : IsReductive k H)
  [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))]
  [InnerFibration (automorphicFamily.proj k H X)]

include hS hH

/-- **The values of two sheaves** under a Satake map agree at a chain if there is a map between the
sheaves that splits where points coincide, the first value is invertible, and the second one is so
generically, wherever labels coincide. -/
theorem pullbackClass_satake_eq_of_isSplitEpi
    {N N' : (QCoh (spreadPrestack X W (Labels.{u} n)) : SSet.{u + 1}) _⦋0⦌} {μ : hoObj N ⟶ hoObj N'}
    (hμ : ∀ {r : ℕ} {q : Fin (n + 1) → Fin (r + 1)}, Function.Surjective q →
      IsSplitEpi ((sheafPullback (distinctSpreadInclusion X W _ ≫
        spreadDiagonal X W fun i : Labels.{u} n => (⟨q i.down⟩ : Labels.{u} r))).map μ))
    {x y : TwistedHo k H X}
    (hx' : x = HomotopyCategory.mk (S.app _ ((fromSpreadSheaves X W n).app _ N).1))
    (hy' : y = HomotopyCategory.mk (S.app _ ((fromSpreadSheaves X W n).app _ N').1))
    (hx : (twistedIndex k H X).obj x = FactorisationOperad.single (heckeColour.{u} n))
    (hy : (twistedIndex k H X).obj y = FactorisationOperad.single (heckeColour.{u} n))
    {a : (localFibre hL (identity (heckeColour.{u} n))).obj}
    [Algebra.FiniteType k ((localFibre hL (identity (heckeColour.{u} n))).p.obj a)]
    (h₁ : IsUnit (pullbackClass (deRhamMap (pointsTo a)) (pullbackClass
      (chainsIso hL (identity (heckeColour.{u} n))).hom
        (crystalClass hL hx (alone (heckeColour.{u} n))))))
    (h₂ : ∀ {r : ℕ} {q : Fin (n + 1) → Fin (r + 1)} (_ : Function.Surjective q)
      {b : (localFibre hL (identity (heckeColour.{u} n))).obj} (_ : a ⟶ b)
      [Algebra.Smooth k ((localFibre hL (identity (heckeColour.{u} n))).p.obj b)]
      [IsDomain ((localFibre hL (identity (heckeColour.{u} n))).p.obj b)]
      {p : ULift.{u} (Fin (r + 1)) →
        (testScheme ((localFibre hL (identity (heckeColour.{u} n))).p.obj b) ⟶ X)} (_ : AreApart p)
      (_ : ∀ i : Fin (n + 1), LocalHecke.labelPoint hL i b = p ⟨q i⟩),
        ∃ (c : (localFibre hL (identity (heckeColour.{u} n))).obj) (m : b ⟶ c),
          Function.Injective ((localFibre hL (identity (heckeColour.{u} n))).p.map m).hom ∧
            IsUnit (pullbackClass (deRhamMap (pointsTo c)) (pullbackClass
              (chainsIso hL (identity (heckeColour.{u} n))).hom
                (crystalClass hL hy (alone (heckeColour.{u} n)))))) :
    pullbackClass (deRhamMap (pointsTo a)) (pullbackClass
      (chainsIso hL (identity (heckeColour.{u} n))).hom
        (crystalClass hL hx (alone (heckeColour.{u} n)))) =
    pullbackClass (deRhamMap (pointsTo a)) (pullbackClass
      (chainsIso hL (identity (heckeColour.{u} n))).hom
        (crystalClass hL hy (alone (heckeColour.{u} n)))) := by
  subst hx' hy'
  have hr := LanglandsSpectral.isCoCartesianFibration_representationFamily X W
  have := hr.1
  have hA : IsCoCartesianFibration (automorphicFamily.proj k H X) :=
    isCoCartesianFibration_fullSubfamily (isCoCartesianFibration_localHeckeSheaves hH)
      (isPushforwardClosed_isHalfTwisted hH)
  exact pullbackClass_pointsTo_eq_of_hasSplitImage hL hH hx hy
    (Hecke.isHomLift_map ((mapHomotopyCategory_comp_indexFunctor _ _).trans
      (congrArg indexFunctor hS.choose)) ((spectralRealisation hr).isHomLift _))
    (fun hq => (hasSplitImage_hoSpread hr hq (hμ hq)).mapHo hA hS) h₁ h₂

end MainEquivalence
