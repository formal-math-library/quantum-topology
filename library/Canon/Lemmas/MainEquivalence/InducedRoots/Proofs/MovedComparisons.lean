import Canon.Lemmas.MainEquivalence.Families.Proofs.MovedIsomorphisms
import Canon.Lemmas.MainEquivalence.Families.Proofs.OwnImages
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.BundleComparisons
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.BundleImages

/-!
# Comparisons on bundles with points at some of the tuples

Comparisons of readings on bundles with points are read between a first and a last tuple.  They
depend on one tuple alone.

## Main results

* `SatakeTheory.MainEquivalence.Comparison.atBundles_heq`: comparisons at some of the tuples.
* `SatakeTheory.MainEquivalence.Comparison.atBundles_eq`: they depend on one tuple alone.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsTheory
  LanglandsTheory.Hecke LanglandsStatement SSet SatakeTheory.ModuleFibre LanglandsSpectral
  DerivedGeometry
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open InfinityCat.SegalFibration (mapHo)
open MainEquivalence (inducedRoots)
open SatakeTheory.Tori (bunHopfMap)
open SatakeTheory.CoarseFunctor

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k H H' : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [CommRing H'] [HopfAlgebra k H'] [Algebra.FiniteType k H']
  {π : H →ₐc[k] H'} {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {L' R : StackLine (bunStack X (hopfGroup k H'))}
  {i : StackLine.Iso (L'.tensor (R.tensor R)) (L.pullback (bunHopfMap X π))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ} {χ' : RatioFamily.{u, u + 1} L'}
  {hχ' : IsDetRatio χ'} {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {hM : leftFibrations (nerveMap (HeckeChain.toBase χ' hχ'))}
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
  (hA' : IsCoCartesianFibration (globalAutomorphicFamily.proj χ' hχ')) {n : ℕ}
  {z₁ : ((truncation 2).obj (globalAutomorphicFamily χ' hχ' : SSet.{u + 1})).HomotopyCategory}
  {z₂ : ((truncation 2).obj (globalAutomorphicFamily χ hχ : SSet.{u + 1})).HomotopyCategory}
  (c : Comparison (sourceReadings i hG hM hA') (inducedReadings i hG hM hA) moduleOutputs z₁ z₂)

omit [CharZero k] [Algebra.FiniteType k H'] [IsSmoothProjectiveCurve X.hom] in
/-- The tuples of bundles with points at some of the operations. -/
theorem tuples_along {A B : Type (u + 1)} [Category.{0} A] [Category.{0} B]
    (Λ : IdleLabels.{u} B n) (T : A ⥤ B) :
    T.prod (BasedFunctor.id (rootedTuples L' n).toBasedCategory).toFunctor ⋙ Λ.tuples L' =
      (Λ.along T).tuples L' :=
  rfl

variable {E E' : Type (u + 1)} [Category.{0} E] [Category.{0} E'] (G : E' ⥤ E)
  {s : E ⥤ ModuleSlots.{u} (Fin n)} {e₀ e₁ : E} {h₀ : IsInitial e₀} {h₁ : IsTerminal e₁}
  {e₀' e₁' : E'} {h₀' : IsInitial e₀'} {h₁' : IsTerminal e₁'}

omit [CharZero k] in
/-- The chains of bundles with points at the identity of a tuple. -/
theorem identity_pairsOfBundles (e : E') : CategoryTheory.Prod.sectR (slotIdentity s (G.obj e)) _ ⋙
      pairsOfBundles (hχ := hχ) (hχ' := hχ') i s =
    CategoryTheory.Prod.sectR (slotIdentity (G ⋙ s) e) _ ⋙ pairsOfBundles i (G ⋙ s) := by
  have key : ∀ {A B : Type (u + 1)} [Category.{0} A] [Category.{0} B] (Λ : IdleLabels.{u} B n)
      (T : A ⥤ B) (a : A) {b : B} (_ : T.obj a = b),
      CategoryTheory.Prod.sectR b (rootedTuples L' n).obj ⋙ Λ.tuples L' =
        CategoryTheory.Prod.sectR a _ ⋙ (Λ.along T).tuples L' := by
    rintro A B _ _ Λ T a _ rfl
    exact sectR_comp_prod (𝟭 _) T (Λ.tuples L') a
  have h := key (slotLabels s) (KeptOperation.along ((ModuleSlots.position (Fin n)).along s) G)
    (slotIdentity (G ⋙ s) e) (b := slotIdentity s (G.obj e))
      (congrArg (fun f => (⟨G.obj e, G.obj e, f, (0 : Fin 1)⟩ :
        KeptOperation ((ModuleSlots.position (Fin n)).along s))) (G.map_id e))
  exact (Functor.assoc _ _ _).symm.trans ((congrArg (· ⋙ IdleTuple.chains L' ⋙ Collage.inclLeft)
    h).trans (Functor.assoc _ _ _))

omit [CharZero k] [Algebra.FiniteType k H'] in
/-- The chains induced by bundles with points at some of the tuples. -/
theorem inducedChains_along : (KeptOperation.along ((ModuleSlots.position (Fin n)).along s) G).prod
      (BasedFunctor.id (rootedTuples L' n).toBasedCategory).toFunctor ⋙
        inducedChains (hχ := hχ) i s = inducedChains i (G ⋙ s) := by
  have h := tuples_along (L' := L') (slotLabels s)
    (KeptOperation.along ((ModuleSlots.position (Fin n)).along s) G)
  exact (Functor.assoc _ _ _).symm.trans (congrArg (· ⋙ (IdleTuple.chains L' ⋙
    inducedRoots i) ⋙ Collage.inclLeft) h)

omit [Algebra.FiniteType k H'] in
/-- The readings of `G` at induced chains at some of the tuples. -/
theorem along_inducedChains : moveBase (indexFunctor (globalAutomorphicFamily.proj χ hχ)) G rfl ⋙
      chainReadings (isPullback_globalChains χ hχ) hA (m := (globalAutomorphicFamily χ hχ).ι) rfl
        ((ModuleSlots.position (Fin n)).along s) (inducedChains_comp i s) =
    chainReadings (isPullback_globalChains χ hχ) hA (m := (globalAutomorphicFamily χ hχ).ι) rfl
      ((ModuleSlots.position (Fin n)).along (G ⋙ s)) (inducedChains_comp i (G ⋙ s)) := by
  have h := moveBase_chainReadings (isPullback_globalChains χ hχ) hA
    (m := (globalAutomorphicFamily χ hχ).ι) rfl ((ModuleSlots.position (Fin n)).along s)
      (inducedChains_comp i s) G (BasedFunctor.id _) (inducedChains_comp i (G ⋙ s))
        (inducedChains_along G)
  have e' : mapHo (pullValues (deRhamMap (BasedFunctor.id (rootedTuples L' n).toBasedCategory))) =
    𝟭 _ := mapHo_pullValues_id (rootedTuples L' n).deRham
  rw [e'] at h
  exact h

omit [CharZero k] [Algebra.FiniteType k H'] in
/-- The chains of the induced bundles at some of the tuples. -/
theorem chainsOfInduced_along : (KeptOperation.along ((ModuleSlots.position (Fin n)).along s)
      G).prod (BasedFunctor.id (rootedTuples L' n).toBasedCategory).toFunctor ⋙
        chainsOfInduced (hχ := hχ) i s = chainsOfInduced i (G ⋙ s) := by
  have h := tuples_along (L' := L') (slotLabels s)
    (KeptOperation.along ((ModuleSlots.position (Fin n)).along s) G)
  exact (Functor.assoc _ _ _).symm.trans (congrArg (· ⋙ (IdleTuple.induced i ⋙
    IdleTuple.chains L) ⋙ Collage.inclLeft) h)

omit [CharZero k] [Algebra.FiniteType k H'] in
/-- Their isomorphisms at some of the tuples. -/
theorem inducedChainsIso_along (z) : (inducedChainsIso (hχ := hχ) i (G ⋙ s)).hom.app z ≍
    (inducedChainsIso (hχ := hχ) i s).hom.app
      (((KeptOperation.along ((ModuleSlots.position (Fin n)).along s) G).prod
        (BasedFunctor.id (rootedTuples L' n).toBasedCategory).toFunctor).obj z) := by
  let θ := Functor.isoWhiskerRight (IdleTuple.exists_inducedIso i).choose
    (Collage.inclLeft : _ ⥤ HeckeChain χ hχ)
  have key : ∀ {A B : Type (u + 1)} [Category.{0} A] [Category.{0} B] (Λ : IdleLabels.{u} B n)
      (T : A ⥤ B) (z), (Functor.isoWhiskerLeft ((Λ.along T).tuples L') θ).hom.app z ≍
        (Functor.isoWhiskerLeft (Λ.tuples L') θ).hom.app
          ((T.prod (BasedFunctor.id (rootedTuples L' n).toBasedCategory).toFunctor).obj z) :=
    fun _ _ _ => HEq.rfl
  exact key (slotLabels s) (KeptOperation.along ((ModuleSlots.position (Fin n)).along s) G) z

omit [Algebra.FiniteType k H'] in
/-- The isomorphisms of readings at some of the tuples. -/
theorem isMovedIso_inducedReadingsIso : IsMovedIso
    (moveBase (κ := s ⋙ ModuleSlots.forget _) (κ' := (G ⋙ s) ⋙ ModuleSlots.forget _)
      (indexFunctor (globalAutomorphicFamily.proj χ hχ)) G rfl)
    (mapHo (pullValues (deRhamMap (BasedFunctor.id (rootedTuples L' n).toBasedCategory))))
    (inducedReadingsIso i hA s) (inducedReadingsIso i hA (G ⋙ s)) := by
  have h : IsMovedIso
      (moveBase (κ := s ⋙ ModuleSlots.forget _) (κ' := G ⋙ s ⋙ ModuleSlots.forget _)
        (indexFunctor (globalAutomorphicFamily.proj χ hχ)) G rfl) _ _ _ :=
    chainReadingsIso_moveBase (isPullback_globalChains χ hχ) hA
      (m := (globalAutomorphicFamily χ hχ).ι) rfl ((ModuleSlots.position (Fin n)).along s)
        (inducedChains_comp i s) (chainsOfInduced_comp i s) (inducedChainsIso i s)
          (isHomLift_inducedChainsIso i s) G (BasedFunctor.id _) (inducedChains_comp i (G ⋙ s))
            (chainsOfInduced_comp i (G ⋙ s)) (isHomLift_inducedChainsIso i (G ⋙ s))
              (inducedChains_along G) (chainsOfInduced_along G) (inducedChainsIso_along G)
  exact h.trans_eq (chainsOfInduced_read i hA s) (chainsOfInduced_read i hA (G ⋙ s))

variable {t : (rootedTuples L' n).toBasedCategory ⥤ᵇ (imagedPrestack _
      (InducedPair.exists_isHomLift (i := i) hG hM) (InducedPair.existsUnique_factor (i := i) hG hM)
        (endsOperation (Ψ := s ⋙ ModuleSlots.forget (Fin n)) h₀
          (ModuleOperation.modulePosition _))).toBasedCategory}
  (ht : (RootTuple.underEnds ((ModuleSlots.position (Fin n)).along s) h₀ h₁ fun _ _ =>
        ModuleOperation.positionsMap_modulePosition _).prod t.toFunctor ⋙
      ImagedObject.imageFunctor _ _ (isStronglyCocartesian_of_factors _
        (InducedPair.existsUnique_factor (i := i) hG hM)) = pairsOfBundles i s)
  {t' : (rootedTuples L' n).toBasedCategory ⥤ᵇ (imagedPrestack _
      (InducedPair.exists_isHomLift (i := i) hG hM) (InducedPair.existsUnique_factor (i := i) hG hM)
        (endsOperation (Ψ := (G ⋙ s) ⋙ ModuleSlots.forget (Fin n)) h₀'
          (ModuleOperation.modulePosition _))).toBasedCategory}
  (ht' : (RootTuple.underEnds ((ModuleSlots.position (Fin n)).along (G ⋙ s)) h₀' h₁' fun _ _ =>
        ModuleOperation.positionsMap_modulePosition _).prod t'.toFunctor ⋙
      ImagedObject.imageFunctor _ _ (isStronglyCocartesian_of_factors _
        (InducedPair.existsUnique_factor (i := i) hG hM)) = pairsOfBundles i (G ⋙ s))

include ht ht' in
/-- Comparisons at chosen images at some of the tuples. -/
theorem map_app_ofEnds_heq (e : E') (k₁ k₂ k₁' k₂') :
    (mapHo (pullValues (deRhamMap t))).map (c.app (Z := moduleOutputs) rfl
        ((RootTuple.ofEnds ((ModuleSlots.position (Fin n)).along s) h₀ h₁ fun _ _ =>
          ModuleOperation.positionsMap_modulePosition _).obj (G.obj e)) k₁ k₂) ≍
      (mapHo (pullValues (deRhamMap t'))).map (c.app (Z := moduleOutputs) rfl
        ((RootTuple.ofEnds ((ModuleSlots.position (Fin n)).along (G ⋙ s)) h₀' h₁' fun _ _ =>
          ModuleOperation.positionsMap_modulePosition _).obj e) k₁' k₂') := by
  refine Comparison.map_app_heq c (s := (0 : Fin 1)) (s' := (0 : Fin 1))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _ _ _
  · exact ImagedReadings.seesOwnImages_ofFamily _ _ _ _ _
  · exact ImagedReadings.seesOwnImages_ofFamily _ _ _ _ _
  · rfl
  · exact fun _ => Subsingleton.elim (α := Fin 1) _ _
  · exact fun _ => Subsingleton.elim (α := Fin 1) _ _
  · rfl
  · exact (image_pairsOfBundles (hG := hG) (hM := hM) ht (G.obj e)).trans
      ((identity_pairsOfBundles G e).trans (image_pairsOfBundles (hG := hG) (hM := hM) ht' e).symm)

include ht ht' in
/-- **Comparisons at bundles with points** at some of the tuples. -/
theorem Comparison.atBundles_along (e : E') (k₁ k₂) :
    c.atBundles hA hA' ht (G.obj e) k₁ k₂ = c.atBundles hA hA' ht' e k₁ k₂ := by
  have h₁ := (Comparison.through_heq (Z := moduleOutputs) rfl (sourceReadings_pairsOfBundles hA' ht)
    (inducedReadings_pairsOfBundles hA ht) c (G.obj e) k₁ k₂).trans
      ((map_app_ofEnds_heq hA hA' c G ht ht' e k₁ k₂ k₁ k₂).trans
        (Comparison.through_heq (Z := moduleOutputs) rfl (sourceReadings_pairsOfBundles hA' ht')
          (inducedReadings_pairsOfBundles hA ht') c e k₁ k₂).symm)
  have hN : mapHo (pullValues (deRhamMap (BasedFunctor.id (rootedTuples L' n).toBasedCategory))) =
    𝟭 _ := mapHo_pullValues_id (rootedTuples L' n).deRham
  have hI := isMovedIso_inducedReadingsIso (i := i) hA G (s := s)
  have hF := along_inducedChains (i := i) (s := s) hA G
  delta Comparison.atBundles
  exact IsMovedIso.comp_eq hI hN hF h₁

variable {G} {s' : E' ⥤ ModuleSlots.{u} (Fin n)} (hs : G ⋙ s = s')
  {t' : (rootedTuples L' n).toBasedCategory ⥤ᵇ (imagedPrestack _
      (InducedPair.exists_isHomLift (i := i) hG hM) (InducedPair.existsUnique_factor (i := i) hG hM)
        (endsOperation (Ψ := s' ⋙ ModuleSlots.forget (Fin n)) h₀'
          (ModuleOperation.modulePosition _))).toBasedCategory}
  (ht' : (RootTuple.underEnds ((ModuleSlots.position (Fin n)).along s') h₀' h₁' fun _ _ =>
        ModuleOperation.positionsMap_modulePosition _).prod t'.toFunctor ⋙
      ImagedObject.imageFunctor _ _ (isStronglyCocartesian_of_factors _
        (InducedPair.existsUnique_factor (i := i) hG hM)) = pairsOfBundles i s')

include hs in
/-- **Comparisons at bundles with points** at some of the tuples. -/
theorem Comparison.atBundles_heq (e : E') (k₁ k₂ k₁' k₂') :
    c.atBundles hA hA' ht (G.obj e) k₁ k₂ ≍ c.atBundles hA hA' ht' e k₁' k₂' := by
  subst hs
  exact heq_of_eq (c.atBundles_along hA hA' G ht ht' e k₁ k₂)

/-- **Comparisons at bundles with points** depend on one tuple alone. -/
theorem Comparison.atBundles_eq (e : E) (k₁ k₂) :
    c.atBundles hA hA' ht e k₁ k₂ = c.onBundles hA hA' (s.obj e) k₁ k₂ :=
  eq_of_heq (c.atBundles_heq hA hA' ht (G := (Functor.const OneSlot.{u}).obj e)
    (s' := (Functor.const OneSlot.{u}).obj (s.obj e))
    (CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => (s.map_id e).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm)
    (exists_pairsOfBundles i hG hM ((Functor.const OneSlot.{u}).obj (s.obj e)) isInitialOne
      isTerminalOne).choose_spec ⟨PUnit.unit⟩ k₁ k₂ k₁ k₂)

end SatakeTheory.MainEquivalence
