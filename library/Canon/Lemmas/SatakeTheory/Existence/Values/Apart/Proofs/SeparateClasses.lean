import Canon.Lemmas.SatakeTheory.Existence.Disjoint.Proofs.SeparateProducts
import Canon.Lemmas.SatakeTheory.Existence.Duals.MappedJoins
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.EquivalenceOnto
import Canon.Lemmas.SatakeTheory.Existence.Values.Joins.Proofs.GrassmannianCrystals

/-!
# Classes of half-twisted sheaves joined over disjoint labels

Let an operation join all colours of a tuple whose steps lie in different clusters.  Along a
strongly cocartesian arrow of half-twisted sheaves over it the crystal at the end, pulled back to
the chains over the operation, has the product of the classes at the inputs, and maps out of it are
seen there.

## Main results

* `SatakeTheory.LocalHecke.sheafClass_colourCrystal_eq`: the class of the crystal at a colour.
* `SatakeTheory.LocalHecke.exists_iso_of_isStronglyCocartesian`: joins over disjoint labels.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack InfinityCat
  ClassicalLanglands LanglandsStatement SSet LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke
  Simplicial
open SSet.Truncated (HomotopyCategory)
open DerivedGeometry.ClassicalPrestack (deRhamMap)

namespace SatakeTheory.LocalHecke

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : HopfAlgebra.IsReductive k H)
  [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))]
  [InnerFibration (automorphicFamily.proj k H X)]

/-- **The class of the crystal at a colour** of a half-twisted sheaf. -/
theorem sheafClass_colourCrystal_eq {Y : FactorisationOperad.{u + 1}}
    {M : (automorphicFamily k H X : SSet.{u + 1}) _⦋0⦌}
    {x : (fibre (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X)) (nerveEquiv.symm Y) : SSet.{u + 1}) _⦋0⦌}
    (h : M.1 = x.1) (hM : (twistedIndex k H X).obj (HomotopyCategory.mk M) = Y)
    (r : Fin Y.index.card) :
    sheafClass ((colourCrystal hL hH Y r).app _ x) =
      pullbackClass (chainsIso hL (colourIdentity Y r)).hom (crystalClass hL hM r) := by
  obtain ⟨s, hs, rfl⟩ := exists_sectionSimplex_eq x
  have : InnerFibration (fullPartProj (ω := automorphicPoints.toOperation k H X)
      (a := automorphicPoints.toAlgebras k H X) (halfTwistedObjects k H X)) :=
    ‹InnerFibration (automorphicFamily.proj k H X)›
  have := quasicategory_fibre (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X)) (nerveEquiv.symm Y)
  have e₁ := objectClass_section (P := halfTwistedObjects k H X)
    (leftFibrations_localPoints hL) isClosedUnderEquivalences_isHalfTwisted hs h hM r
  have e₂ := sheafClass_colourSheaf_section (leftFibrations_localPoints hL) r hs
  have e₃ := sheafClass_app_eq (areNaturallyEquivalent_colourSheaf_colourCrystal hL hH Y r)
    (sectionSimplex hs)
  refine (e₃.symm.trans (pullbackClass_sheafClass _ _).symm).trans ?_
  exact congrArg _ (e₂.symm.trans e₁.symm)

variable {Y Z : FactorisationOperad.{u + 1}} {f : Y ⟶ Z} {c : Fin Z.index.card}
  (h : ∀ a, InfinityCat.positionMap FactorisationOperad.toFinPtd f a = some c)

include hH in
/-- **Joins of half-twisted sheaves over disjoint labels**: the crystal at the end, pulled back to
the chains over the operation, has the product of the classes at the inputs, universally. -/
theorem exists_iso_of_isStronglyCocartesian (ho : JoinsApart (toOutputIdentity c f))
    {x y : TwistedHo k H X} {θ : x ⟶ y} (hθ : (twistedIndex k H X).IsStronglyCocartesian f θ)
    (hx : (twistedIndex k H X).obj x = Y) (hy : (twistedIndex k H X).obj y = Z) :
    ∃ (K : (QCoh (localFibre hL ⟨Y, Z, f, c⟩).deRham : SSet.{u + 1}) _⦋0⦌)
      (J : (QCoh (localFibre hL (colourIdentity Z c)).deRham : SSet.{u + 1}) _⦋0⦌)
      (η : hoObj K ≅ (hoPullback (localTransport hL (toOutputIdentity c f))).obj (hoObj J)),
      (hoPullback (localTransport hL (toOutputIdentity c f))).IsUniversalArrowTo η.hom ∧
      sheafClass K = ∏ a, pullbackClass (deRhamMap (localTransport hL (toInputIdentity (h a))))
        (pullbackClass (chainsIso hL (colourIdentity Y a)).hom (crystalClass hL hx a)) ∧
      sheafClass J = pullbackClass (chainsIso hL (colourIdentity Z c)).hom
        (crystalClass hL hy c) := by
  have : InnerFibration (fullPartProj (ω := automorphicPoints.toOperation k H X)
      (a := automorphicPoints.toAlgebras k H X) (halfTwistedObjects k H X)) :=
    ‹InnerFibration (automorphicFamily.proj k H X)›
  have hq := isCoCartesianFibration_localHeckeSheaves (X := X) hH
  obtain ⟨M, rfl⟩ := HomotopyCategory.mk_surjective x
  let v : (fibre (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X)) (nerveEquiv.symm Y) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨M.1, (vertex_mem_fibre_iff _ _ _).2
      (nerveEquiv.injective (hx.trans (Equiv.apply_symm_apply _ _).symm))⟩
  have hM : IsHalfTwisted v.1 := (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 M.2
  obtain ⟨n, i, hi, hmono, hK⟩ := exists_isTensorOf_transport hL hH f c hq ho
  obtain ⟨K, hK, η, hη⟩ := hK v hM
  let w := ((sheafTransport hq f).obj (hoObj v)).as.as
  have hw : IsHalfTwisted w.1 := (isStrataClass_halfTwisted hH hq).transport f (hoObj v) hM
  let N : (automorphicFamily k H X : SSet.{u + 1}) _⦋0⦌ :=
    ⟨w.1, (InfinityCat.vertex_mem_fullSubcomplex_iff _).2 hw⟩
  refine ⟨K, (colourCrystal hL hH Z c).app _ w, η, hη, ?_, ?_⟩
  · let e : Fin n ≃ Fin Y.index.card :=
      Equiv.ofBijective i ⟨hmono.injective, fun a => (hi a).1 (h a)⟩
    refine (toSkeleton_eq_prod_of_isTensorOf (C := ⟨_, qcohProj _, isSymmetricMonoidal_qcoh _⟩)
      hK).trans (Fintype.prod_equiv e _ _ fun j => ?_)
    exact (pullbackClass_sheafClass _ _).symm.trans
      (congrArg _ (sheafClass_colourCrystal_eq hL hH rfl hx (i j)))
  · let I := SegalFibration.mapHo (automorphicFamily k H X).ι
    have e : I ⋙ indexFunctor (sheafFamily.proj _ _) = twistedIndex k H X :=
      mapHomotopyCategory_comp_indexFunctor _ _
    have := quasicategory_localHeckeSheaves (X := X) hH
    obtain ⟨hI, hI'⟩ := OneLabel.full_faithful_fullSubcomplex_ι (halfTwistedObjects k H X)
    have : I.Full := hI
    have : I.Faithful := hI'
    let a : HomotopyCategory.mk M ⟶ HomotopyCategory.mk N :=
      I.preimage ((chosenTransport hq f).arrowAt (hoObj v))
    have ha : (I ⋙ indexFunctor (sheafFamily.proj _ _)).IsStronglyCocartesian f a :=
      isStronglyCocartesian_of_map ((congrArg (Functor.IsStronglyCocartesian _ f)
        (I.map_preimage _)).mpr ((chosenTransport hq f).isStronglyCocartesian_arrowAt (hoObj v)))
    rw [e] at ha
    obtain ⟨i, hi, -⟩ := Functor.exists_iso_of_isStronglyCocartesian
      (π := twistedIndex k H X) (f := f) θ a
    have hN := IsHomLift.codomain_eq (twistedIndex k H X) f a
    exact (sheafClass_colourCrystal_eq hL hH (M := N) rfl hN c).trans (congrArg _
      (objectClass_eq_of_iso (P := halfTwistedObjects k H X) (leftFibrations_localPoints hL)
        isClosedUnderEquivalences_isHalfTwisted hy hN i hi c).symm)

end SatakeTheory.LocalHecke

end
