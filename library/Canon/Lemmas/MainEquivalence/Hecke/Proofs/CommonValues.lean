import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.SeparateClasses
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.CutTransport

/-!
# Half-twisted sheaves with a common value over disjoint labels

Two tuples of half-twisted sheaves may have a common value over disjoint labels: for instance the
restriction of a sheaf over a colour with several labels to given distinct values of these labels
may be the external product of sheaves over other colours.  Then the products of their crystals
agree on all families of chains over both operations.

## Main results

* `SatakeTheory.MainEquivalence.pullbackClass_crystalClass_of_isStronglyCocartesian`: the crystal of
  a value over disjoint labels.
* `SatakeTheory.MainEquivalence.prod_pullbackClass_eq_of_isStronglyCocartesian`: a common value.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack InfinityCat
  ClassicalLanglands LanglandsStatement SSet LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke
  Simplicial
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open SatakeTheory.LocalHecke

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : HopfAlgebra.IsReductive k H)
  [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))]
  [InnerFibration (automorphicFamily.proj k H X)]
  {Y Y' Z : FactorisationOperad.{u + 1}} {f : Y ⟶ Z} {f' : Y' ⟶ Z} {c : Fin Z.index.card}
  (h : ∀ a, InfinityCat.positionMap FactorisationOperad.toFinPtd f a = some c)
  (h' : ∀ a, InfinityCat.positionMap FactorisationOperad.toFinPtd f' a = some c)

include hH in
/-- **The crystal of a value over disjoint labels** is the product of the crystals at the inputs. -/
theorem pullbackClass_crystalClass_of_isStronglyCocartesian
    (ho : JoinsApart (toOutputIdentity c f))
    {x y : TwistedHo k H X} {θ : x ⟶ y} (hθ : (twistedIndex k H X).IsStronglyCocartesian f θ)
    (hx : (twistedIndex k H X).obj x = Y) (hy : (twistedIndex k H X).obj y = Z) :
    pullbackClass (deRhamMap (localTransport hL (toOutputIdentity c f)))
        (pullbackClass (chainsIso hL (colourIdentity Z c)).hom (crystalClass hL hy c)) =
      ∏ a, pullbackClass (deRhamMap (localTransport hL (toInputIdentity (h a))))
        (pullbackClass (chainsIso hL (colourIdentity Y a)).hom (crystalClass hL hx a)) := by
  obtain ⟨K, J, η, -, hK, hJ⟩ := exists_iso_of_isStronglyCocartesian hL hH h ho hθ hx hy
  rw [← hK, ← hJ, pullbackClass_sheafClass]
  exact (sheafClass_eq_iff.2 ⟨η⟩).symm

include hH in
/-- **Sheaves with a common value over disjoint labels** have crystals with the same product on all
families of chains over both operations. -/
theorem prod_pullbackClass_eq_of_isStronglyCocartesian (ho : JoinsApart (toOutputIdentity c f))
    (ho' : JoinsApart (toOutputIdentity c f')) {x x' y : TwistedHo k H X} {θ : x ⟶ y} {θ' : x' ⟶ y}
    (hθ : (twistedIndex k H X).IsStronglyCocartesian f θ)
    (hθ' : (twistedIndex k H X).IsStronglyCocartesian f' θ')
    (hx : (twistedIndex k H X).obj x = Y) (hx' : (twistedIndex k H X).obj x' = Y')
    {Q : ClassicalPrestack k}
    {F : Q.toBasedCategory ⥤ᵇ (localFibre hL ⟨Y, Z, f, c⟩).toBasedCategory}
    {F' : Q.toBasedCategory ⥤ᵇ (localFibre hL ⟨Y', Z, f', c⟩).toBasedCategory}
    (α : F.comp (localTransport hL (toOutputIdentity c f)) ⟶
      F'.comp (localTransport hL (toOutputIdentity c f'))) :
    ∏ a, pullbackClass (deRhamMap (F.comp (localTransport hL (toInputIdentity (h a)))))
        (pullbackClass (chainsIso hL (colourIdentity Y a)).hom (crystalClass hL hx a)) =
      ∏ a, pullbackClass (deRhamMap (F'.comp (localTransport hL (toInputIdentity (h' a)))))
        (pullbackClass (chainsIso hL (colourIdentity Y' a)).hom (crystalClass hL hx' a)) := by
  have hy := IsHomLift.codomain_eq (twistedIndex k H X) f θ
  have hp := fun {V W T : ClassicalPrestack k} (F : V.toBasedCategory ⥤ᵇ W.toBasedCategory)
    (G : W.toBasedCategory ⥤ᵇ T.toBasedCategory) (c : SheafClasses T.deRham) =>
      (congrArg (pullbackClass · c) (deRhamMap_comp F G)).trans
        (pullbackClass_pullbackClass ..).symm
  refine (Finset.prod_congr rfl fun a _ => hp F _ _).trans ((map_prod ..).symm.trans ?_)
  refine Eq.trans ?_ ((map_prod ..).trans (Finset.prod_congr rfl fun a _ => (hp F' _ _).symm))
  rw [← pullbackClass_crystalClass_of_isStronglyCocartesian hL hH h ho hθ hx hy,
    ← pullbackClass_crystalClass_of_isStronglyCocartesian hL hH h' ho' hθ' hx' hy, ← hp, ← hp,
    Tori.pullbackClass_eq_of_natTrans α]

end SatakeTheory.MainEquivalence

end
