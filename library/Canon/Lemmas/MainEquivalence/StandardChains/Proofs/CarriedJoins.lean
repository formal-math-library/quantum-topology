import Canon.Lemmas.MainEquivalence.Hecke.Proofs.SliceImages
import Canon.Lemmas.MainEquivalence.StandardChains.Proofs.ChainImages
import Canon.Lemmas.MainEquivalence.StandardChains.Proofs.JoinedArrows
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.AvoidedPoints

/-!
# Joins near a chain that carries the product

Let a chain over an operation carry the product of crystals at the inputs over its outer part: the
maps from its outer part to that of a chain over an algebraically closed field come from maps of
chains unless one of the crystals vanishes.  Then the join of the crystals at the outer part is
their product at the steps, also where labels meet.

## Main results

* `MainEquivalence.isIso_map_elementsProj_chainMaps`: universal arrows near such a chain.
* `MainEquivalence.pullbackClass_elementsProj_crystalClass`: joins of half-twisted sheaves.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack InfinityCat
  ClassicalLanglands LanglandsStatement SSet LanglandsSpectral LanglandsTheory.Hecke
  Simplicial SatakeTheory SatakeTheory.LocalHecke
open LanglandsTheory hiding hoPullback
open DerivedGeometry.ClassicalPrestack (deRhamMap elementsPrestack elementsProj)
open LanglandsStatement.FactorisationOperation (heckeInputs inputsBelow)

namespace MainEquivalence

attribute [local instance] preadditiveCrystals

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : HopfAlgebra.IsReductive k H) {ρ : FactorisationOperation.{u + 1}}

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- Maps of chains have different images. -/
theorem chainImage_injective {w : (localFibre hL ρ).obj} (y : (localFibre hL ρ).obj) :
    Function.Injective ((chainImage hL (toOutputPart ρ) w).app y) := by
  intro χ χ' h
  have e := chainTransport_map_injective ρ (hC := chainBase_exists_lift)
    (hC' := chainBase_existsUnique_factor)
    (((operationTransport_map_chainHom hL (toOutputPart ρ) χ).trans (by rw [h])).trans
      (operationTransport_map_chainHom hL (toOutputPart ρ) χ').symm)
  exact Subtype.ext (congrArg (fun m : forgetObj _ ⟶ forgetObj _ => m.1) e)

include hH in
/-- **Universal arrows near a chain that carries the crystal** over its outer part. -/
theorem isIso_map_elementsProj_chainMaps {w : (localFibre hL ρ).obj}
    (hw : Algebra.FiniteType k w.1.chain.algebra) (hw' : _root_.IsReduced w.1.chain.algebra)
    {M : HoCrystals (localFibre hL ρ)} (hM : negatedAtInputs hL ρ M)
    {N : HoCrystals (localFibre hL (outputPart ρ))} (hN : negatedAtInputs hL (outputPart ρ) N)
    {η : M ⟶ (hoPullback (localTransport hL (toOutputPart ρ))).obj N}
    (hη : (hoPullback (localTransport hL (toOutputPart ρ))).IsUniversalArrowTo η)
    (hs : ∀ {K : Type u} [Field K] [Algebra k K] [IsAlgClosed K] {y : (localFibre hL ρ).obj},
      (y.1.chain.algebra ≅ CommAlgCat.of k K) → ¬ VanishesAt (sheafClass M.as.as) y →
        ∀ t : (chainMaps hL ((localTransport hL (toOutputPart ρ)).obj w)).obj
          ((localTransport hL (toOutputPart ρ)).obj y),
          t ∈ Set.range ((chainImage hL (toOutputPart ρ) w).app y)) :
    IsIso ((hoPullback (elementsProj (localFibre hL ρ) (chainMaps hL w))).map η) := by
  let o := toOutputPart ρ
  choose _ f _ hf hf' using fun a : heckeInputs ρ => (inputsBelow_toOutputPart ρ).ge a.2
  let f' (a : heckeInputs ρ) : heckeInputs (outputPart ρ) :=
    ⟨f a, o.pre.hecke_of_meets (hf a) a.2.1, hf' a⟩
  have hcut := cutOut_range_chainImage hL
    (hasClosedLifts_chainTransport (hC := chainBase_exists_lift)
      (hC' := chainBase_existsUnique_factor) hH ρ) hw'
  have hF : IsUniversallyLeftAdjointable (deRhamMap (localTransport hL o)) :=
    isUniversallyLeftAdjointable_toOutputPart hH (fun {_ _} f {_ _} h => exists_runPushMap hH f h)
      (fun P _ _ _ h => RunMul.exists_bijective_runCompositeMap hH P h)
      (fun {_ _} f {_ _ _ _ _ _} h₁ h₂ h₃ h h' {_ _ _ _ _ _} =>
        isRunComposite_of_isRunPushed hH f h₁ h₂ h₃ h h')
      (exists_isHomLift_of_leftFibrations hL) (existsUnique_factor_of_leftFibrations hL) ρ
  refine SatakeTheory.MainEquivalence.isIso_map_elementsProj_of_range (M := M) hF (f := f')
    (fun a y => localTransport_map_inputCentre hL a.2.1 o (f' a).2.1 (hf a) y) hM hN hη
    (chainImage hL o w) (chainImage_injective hL) (g := chainMapId hL w)
    (isSignSlice_of_chainMaps hH (𝟙 _) (fun _ => Function.injective_id) rfl) ?_ hcut ?_
  · exact (congrArg (IsSignSlice _ (chainMaps hL ((localTransport hL o).obj w)))
      (chainImage_id hL o w)).mpr
        (isSignSlice_of_chainMaps hH (𝟙 _) (fun _ => Function.injective_id) rfl)
  · have e := transportObj_snd (RootedChainPoint.toBase k H X)
      (exists_isHomLift_of_leftFibrations hL) o w
    refine mem_zeroCrystals_avoiding_of_isAlgClosed ?_ hcut (isSeenAtFields_chainMaps hH hL
      (v := (localTransport hL o).obj w)
      ((congrArg (fun A : CommAlgCat.{u} k => Algebra.FiniteType k A) e).mp hw)
      ((congrArg (fun A : CommAlgCat.{u} k => _root_.IsReduced A) e).mp hw'))
      fun {K} _ _ _ a e ha => ?_
    · rintro ⟨y, t⟩ ⟨z, t'⟩ ⟨m, hm⟩ ⟨χ, hχ⟩
      exact ⟨(chainMaps hL w).map m χ, congr($((chainImage hL o w).naturality m) χ).trans
        ((congrArg _ hχ).trans hm)⟩
    · exact (congrArg (VanishesAt · a) (pullbackClass_sheafClass _ _)).mp
        ((vanishesAt_pullbackClass_iff _).2 (by_contra fun h => ha (hs e h a.2)))

variable [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))]
  [InnerFibration (automorphicFamily.proj k H X)]
  {Y Z : FactorisationOperad.{u + 1}} {f : Y ⟶ Z} {c : Fin Z.index.card}
  (h : ∀ a, InfinityCat.positionMap FactorisationOperad.toFinPtd f a = some c)

include hH in
/-- **Joins of half-twisted sheaves near a chain that carries the product** of the crystals at the
inputs are these products. -/
theorem pullbackClass_elementsProj_crystalClass {x y : TwistedHo k H X} {θ : x ⟶ y}
    (hθ : (twistedIndex k H X).IsStronglyCocartesian f θ)
    (hx : (twistedIndex k H X).obj x = Y) (hy : (twistedIndex k H X).obj y = Z)
    {w : (localFibre hL ⟨Y, Z, f, c⟩).obj} (hw : Algebra.FiniteType k w.1.chain.algebra)
    (hw' : _root_.IsReduced w.1.chain.algebra)
    (hs : ∀ {K : Type u} [Field K] [Algebra k K] [IsAlgClosed K]
      {z : (localFibre hL ⟨Y, Z, f, c⟩).obj}, (z.1.chain.algebra ≅ CommAlgCat.of k K) →
        (∀ a, ¬ VanishesAt (pullbackClass (chainsIso hL (colourIdentity Y a)).hom
          (crystalClass hL hx a)) ((localTransport hL (toInputIdentity (h a))).obj z)) →
        ∀ t : (chainMaps hL ((localTransport hL (toOutputIdentity c f)).obj w)).obj
          ((localTransport hL (toOutputIdentity c f)).obj z),
          t ∈ Set.range ((chainImage hL (toOutputIdentity c f) w).app z)) :
    pullbackClass (deRhamMap ((elementsProj _ (chainMaps hL w)).comp
        (localTransport hL (toOutputIdentity c f))))
        (pullbackClass (chainsIso hL (colourIdentity Z c)).hom (crystalClass hL hy c)) =
      ∏ a, pullbackClass (deRhamMap ((elementsProj _ (chainMaps hL w)).comp
          (localTransport hL (toInputIdentity (h a)))))
        (pullbackClass (chainsIso hL (colourIdentity Y a)).hom (crystalClass hL hx a)) := by
  obtain ⟨K, J, η, hη, hK, hJ, hK', hJ'⟩ :=
    exists_isUniversalArrowTo_of_isStronglyCocartesian hL hH h hθ hx hy
  have hi := isIso_map_elementsProj_chainMaps hL hH hw hw' hK hJ hη fun e hz => hs e fun a ha =>
    hz ((congrArg (VanishesAt · _) hK').mpr
      (VanishesAt.prod ((vanishesAt_pullbackClass_iff _).2 ha)))
  have hp := fun {V W T : ClassicalPrestack k} (F : V.toBasedCategory ⥤ᵇ W.toBasedCategory)
    (G : W.toBasedCategory ⥤ᵇ T.toBasedCategory) (c : SheafClasses T.deRham) =>
      (congrArg (pullbackClass · c) (deRhamMap_comp F G)).trans
        (pullbackClass_pullbackClass ..).symm
  refine (hp _ _ _).trans (Eq.trans ?_ ((map_prod ..).trans
    (Finset.prod_congr rfl fun a _ => (hp _ _ _).symm)))
  rw [← hK', ← hJ', pullbackClass_sheafClass, pullbackClass_sheafClass, pullbackClass_sheafClass]
  exact (sheafClass_eq_iff.2 ⟨@asIso _ _ _ _ _ hi⟩).symm

end MainEquivalence
