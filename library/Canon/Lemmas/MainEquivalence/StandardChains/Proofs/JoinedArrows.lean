import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.UnitTransport
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.SeparateClasses

/-!
# Universal arrows to joins of half-twisted sheaves

Let an operation join all colours of a tuple, also where labels meet.  Along a strongly cocartesian
arrow of half-twisted sheaves over it the crystal at the end is the universal one with a map from
the product of the crystals at the inputs, on the chains over the operation.

## Main results

* `MainEquivalence.exists_isUniversalArrowTo_of_isStronglyCocartesian`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack InfinityCat
  ClassicalLanglands LanglandsStatement SSet LanglandsSpectral LanglandsTheory.Hecke
  Simplicial SatakeTheory SatakeTheory.LocalHecke
open LanglandsTheory hiding hoPullback
open SSet.Truncated (HomotopyCategory)
open DerivedGeometry.ClassicalPrestack (deRhamMap)

namespace MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : HopfAlgebra.IsReductive k H)
  [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))]
  [InnerFibration (automorphicFamily.proj k H X)]
  {Y Z : FactorisationOperad.{u + 1}} {f : Y ⟶ Z} {c : Fin Z.index.card}
  (h : ∀ a, InfinityCat.positionMap FactorisationOperad.toFinPtd f a = some c)

include hH in
/-- **Joins of half-twisted sheaves**: the crystal at the end is the universal one with a map from
the product of those at the inputs, on the chains over the operation. -/
theorem exists_isUniversalArrowTo_of_isStronglyCocartesian {x y : TwistedHo k H X} {θ : x ⟶ y}
    (hθ : (twistedIndex k H X).IsStronglyCocartesian f θ)
    (hx : (twistedIndex k H X).obj x = Y) (hy : (twistedIndex k H X).obj y = Z) :
    ∃ (K : (QCoh (localFibre hL ⟨Y, Z, f, c⟩).deRham : SSet.{u + 1}) _⦋0⦌)
      (J : (QCoh (localFibre hL (colourIdentity Z c)).deRham : SSet.{u + 1}) _⦋0⦌)
      (η : hoObj K ⟶ (hoPullback (localTransport hL (toOutputIdentity c f))).obj (hoObj J)),
      (hoPullback (localTransport hL (toOutputIdentity c f))).IsUniversalArrowTo η ∧
      negatedAtInputs hL ⟨Y, Z, f, c⟩ (hoObj K) ∧
      negatedAtInputs hL (colourIdentity Z c) (hoObj J) ∧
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
  obtain ⟨n, i, hi, _, _, b, _, hmono, hb, L, adj, ⟨φ⟩⟩ := exists_crystalTransport hL hH hq f c
  let w := ((sheafTransport hq f).obj (hoObj v)).as.as
  have hw : IsHalfTwisted w.1 := (isStrataClass_halfTwisted hH hq).transport f (hoObj v) hM
  let N : (automorphicFamily k H X : SSet.{u + 1}) _⦋0⦌ :=
    ⟨w.1, (InfinityCat.vertex_mem_fullSubcomplex_iff _).2 hw⟩
  refine ⟨b.app _ v, (colourCrystal hL hH Z c).app _ w, _,
    (Functor.IsUniversalArrowTo.postcomp_iff (φ.app (hoObj v)).symm.hom _).2
        (adj.isUniversalArrowTo_unit (hoObj (b.app _ v))),
    negatedAtInputs_of_isTensorOf hL hH hi hmono.injective hM (isTensorOf_app hb v),
    negatedAtInputs_colourCrystal hL hH (x := w) hw c, ?_, ?_⟩
  · let e : Fin n ≃ Fin Y.index.card :=
      Equiv.ofBijective i ⟨hmono.injective, fun a => (hi a).1 (h a)⟩
    refine (sheafClass_eq_prod hb v).trans (Fintype.prod_equiv e _ _ fun j => ?_)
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

end MainEquivalence
