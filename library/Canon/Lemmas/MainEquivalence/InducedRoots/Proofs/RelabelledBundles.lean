import Canon.Lemmas.MainEquivalence.Families.Proofs.MovedMaps
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.MovedComparisons

/-!
# Comparisons on bundles with points and labels

Comparisons of readings on bundles with points are natural in the labels of the points.

## Main definitions and results

* `SatakeTheory.MainEquivalence.otherLabels`: bundles with points at other labels.
* `SatakeTheory.MainEquivalence.isMovedIso_relabel`: the readings at induced bundles.
* `SatakeTheory.MainEquivalence.Comparison.relabel_onBundles`: comparisons are natural in the labels.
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

/-- Equal composites of three and of two functors stay equal after a functor. -/
theorem comp_comp_comp_eq {A B B' C D E : Type*} [Category* A] [Category* B] [Category* B']
    [Category* C] [Category* D] [Category* E] {a : A ⥤ B} {b : B ⥤ C} {c : C ⥤ D} {a' : A ⥤ B'}
    {c' : B' ⥤ D} (h : a ⋙ b ⋙ c = a' ⋙ c') (d : D ⥤ E) : a ⋙ b ⋙ c ⋙ d = a' ⋙ c' ⋙ d :=
  congrArg (· ⋙ d) h

variable {k H H' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [CommRing H'] [HopfAlgebra k H'] {π : H →ₐc[k] H'} {X : Over (Spec (CommRingCat.of k))}
  {m n : ℕ} (q : Fin m → Fin n)

section Tuples

variable [IsProper X.hom]

/-- Bundles with points at other labels. -/
abbrev otherLabels (L : StackLine (bunStack X (hopfGroup k H'))) :
    (rootedTuples L n).toBasedCategory ⥤ᵇ (rootedTuples L m).toBasedCategory :=
  ModuleFibre.relabel L fun i : ULift.{u} (Fin m) => ULift.up.{u} (q i.down)

omit [IsProper X.hom] in
/-- The tuples of bundles with points at other labels. -/
theorem tuples_relabel {L' : StackLine (bunStack X (hopfGroup k H'))} {A B : Type (u + 1)}
    [Category.{0} A] [Category.{0} B] (Λ : IdleLabels.{u} B m) (T : A ⥤ B) :
    T.prod (otherLabels q L').toFunctor ⋙ Λ.tuples L' = ((Λ.along T).relabel q).tuples L' :=
  rfl

end Tuples

variable [IsSmoothProjectiveCurve X.hom] {L : StackLine (bunStack X (hopfGroup k H))}
  {L' R : StackLine (bunStack X (hopfGroup k H'))}
  {i : StackLine.Iso (L'.tensor (R.tensor R)) (L.pullback (bunHopfMap X π))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ} {E : Type (u + 1)} [Category.{0} E]
  (s : E ⥤ ModuleSlots.{u} (Fin m))

/-- The operations between tuples are those between the tuples with other labels. -/
abbrev sameOperations : KeptOperation ((ModuleSlots.position (Fin n)).along
    (s ⋙ ModuleSlots.relabel q)) ⥤ KeptOperation ((ModuleSlots.position (Fin m)).along s) :=
  KeptOperation.along ((ModuleSlots.position (Fin m)).along s) (𝟭 E)

/-- The chains induced by bundles with points at other labels. -/
theorem inducedChains_relabel : (sameOperations q s).prod (otherLabels q L').toFunctor ⋙
      inducedChains (hχ := hχ) i s = inducedChains i (s ⋙ ModuleSlots.relabel q) := by
  have h := tuples_relabel (L' := L') q (slotLabels s) (sameOperations q s)
  exact (Functor.assoc _ _ _).symm.trans (congrArg (· ⋙ (IdleTuple.chains L' ⋙
    inducedRoots i) ⋙ Collage.inclLeft) h)

/-- The chains of the induced bundles at other labels. -/
theorem chainsOfInduced_relabel : (sameOperations q s).prod (otherLabels q L').toFunctor ⋙
      chainsOfInduced (hχ := hχ) i s = chainsOfInduced i (s ⋙ ModuleSlots.relabel q) := by
  have h := tuples_relabel (L' := L') q (slotLabels s) (sameOperations q s)
  exact (Functor.assoc _ _ _).symm.trans (congrArg (· ⋙ (IdleTuple.induced i ⋙
    IdleTuple.chains L) ⋙ Collage.inclLeft) h)

/-- Their isomorphisms at other labels. -/
theorem inducedChainsIso_relabel (z) :
    (inducedChainsIso (hχ := hχ) i (s ⋙ ModuleSlots.relabel q)).hom.app z ≍
      (inducedChainsIso (hχ := hχ) i s).hom.app
        (((sameOperations q s).prod (otherLabels q L').toFunctor).obj z) := by
  let θ := Functor.isoWhiskerRight (IdleTuple.exists_inducedIso i).choose
    (Collage.inclLeft : _ ⥤ HeckeChain χ hχ)
  have key : ∀ {A B : Type (u + 1)} [Category.{0} A] [Category.{0} B] (Λ : IdleLabels.{u} B m)
      (T : A ⥤ B) (z), (Functor.isoWhiskerLeft (((Λ.along T).relabel q).tuples L') θ).hom.app z ≍
        (Functor.isoWhiskerLeft (Λ.tuples L') θ).hom.app
          ((T.prod (otherLabels q L').toFunctor).obj z) :=
    fun _ _ _ => HEq.rfl
  exact key (slotLabels s) (sameOperations q s) z

variable [Algebra.FiniteType k H'] {χ' : RatioFamily.{u, u + 1} L'} {hχ' : IsDetRatio χ'}

/-- The chains of bundles with points at the identity of a tuple with other labels. -/
theorem relabel_identity_pairsOfBundles (e : E) :
    (otherLabels q L').toFunctor ⋙ CategoryTheory.Prod.sectR (slotIdentity s e) _ ⋙
      pairsOfBundles (hχ := hχ) (hχ' := hχ') i s =
    CategoryTheory.Prod.sectR (slotIdentity (s ⋙ ModuleSlots.relabel q) e) _ ⋙
      pairsOfBundles i (s ⋙ ModuleSlots.relabel q) := by
  have key : ∀ {A B : Type (u + 1)} [Category.{0} A] [Category.{0} B] (Λ : IdleLabels.{u} B m)
      (T : A ⥤ B) (a : A) {b : B} (_ : T.obj a = b),
      (otherLabels q L').toFunctor ⋙ CategoryTheory.Prod.sectR b _ ⋙ Λ.tuples L' =
        CategoryTheory.Prod.sectR a _ ⋙ ((Λ.along T).relabel q).tuples L' := by
    rintro A B _ _ Λ T a _ rfl
    exact sectR_comp_prod (otherLabels q L').toFunctor T (Λ.tuples L') a
  have h := key (slotLabels s) (sameOperations q s)
    (slotIdentity (s ⋙ ModuleSlots.relabel q) e) (b := slotIdentity s e) rfl
  exact comp_comp_comp_eq h (IdleTuple.chains L' ⋙ Collage.inclLeft)

variable [CharZero k] (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))

omit [Algebra.FiniteType k H'] in
/-- The isomorphisms of readings at other labels. -/
theorem isMovedIso_relabel : IsMovedIso
    (moveBase (κ := s ⋙ ModuleSlots.forget _)
      (κ' := (s ⋙ ModuleSlots.relabel q) ⋙ ModuleSlots.forget _)
      (indexFunctor (globalAutomorphicFamily.proj χ hχ)) (𝟭 E) rfl)
    (mapHo (pullValues (deRhamMap (otherLabels q L'))))
    (inducedReadingsIso i hA s) (inducedReadingsIso i hA (s ⋙ ModuleSlots.relabel q)) := by
  have h : IsMovedIso
      (moveBase (κ := s ⋙ ModuleSlots.forget _) (κ' := 𝟭 E ⋙ s ⋙ ModuleSlots.forget _)
        (indexFunctor (globalAutomorphicFamily.proj χ hχ)) (𝟭 E) rfl) _ _ _ :=
    chainReadingsIso_moveBase (isPullback_globalChains χ hχ) hA
      (m := (globalAutomorphicFamily χ hχ).ι) rfl ((ModuleSlots.position (Fin m)).along s)
        (inducedChains_comp i s) (chainsOfInduced_comp i s) (inducedChainsIso i s)
          (isHomLift_inducedChainsIso i s) (𝟭 E) (otherLabels q L')
            (inducedChains_comp i (s ⋙ ModuleSlots.relabel q))
            (chainsOfInduced_comp i (s ⋙ ModuleSlots.relabel q))
            (isHomLift_inducedChainsIso i (s ⋙ ModuleSlots.relabel q))
              (inducedChains_relabel q s) (chainsOfInduced_relabel q s)
                (inducedChainsIso_relabel q s)
  exact h.trans_eq (chainsOfInduced_read i hA s)
    (chainsOfInduced_read i hA (s ⋙ ModuleSlots.relabel q))

omit [Algebra.FiniteType k H'] in
/-- The readings of `G` at induced chains at other labels. -/
theorem relabel_inducedChains_read :
    moveBase (κ := s ⋙ ModuleSlots.forget _)
        (κ' := (s ⋙ ModuleSlots.relabel q) ⋙ ModuleSlots.forget _)
        (indexFunctor (globalAutomorphicFamily.proj χ hχ)) (𝟭 E) rfl ⋙
      chainReadings (isPullback_globalChains χ hχ) hA (m := (globalAutomorphicFamily χ hχ).ι) rfl
        ((ModuleSlots.position (Fin m)).along s) (inducedChains_comp i s) ⋙
        mapHo (pullValues (deRhamMap (otherLabels q L'))) =
    chainReadings (isPullback_globalChains χ hχ) hA (m := (globalAutomorphicFamily χ hχ).ι) rfl
      ((ModuleSlots.position (Fin n)).along (s ⋙ ModuleSlots.relabel q))
        (inducedChains_comp i (s ⋙ ModuleSlots.relabel q)) :=
  moveBase_chainReadings (isPullback_globalChains χ hχ) hA
    (m := (globalAutomorphicFamily χ hχ).ι) rfl ((ModuleSlots.position (Fin m)).along s)
      (inducedChains_comp i s) (𝟭 E) (otherLabels q L')
        (inducedChains_comp i (s ⋙ ModuleSlots.relabel q)) (inducedChains_relabel q s)

omit [Algebra.FiniteType k H'] in
/-- The readings of `G` at the induced bundles at other labels. -/
theorem relabel_inducedBundles_read :
    moveBase (κ := s ⋙ ModuleSlots.forget _)
        (κ' := (s ⋙ ModuleSlots.relabel q) ⋙ ModuleSlots.forget _)
        (indexFunctor (globalAutomorphicFamily.proj χ hχ)) (𝟭 E) rfl ⋙
      (moveBase (indexFunctor (globalAutomorphicFamily.proj χ hχ)) s rfl ⋙ bundleReadings hA m ⋙
        mapHo (pullValues (deRhamMap (inducedBundles i m)))) ⋙
        mapHo (pullValues (deRhamMap (otherLabels q L'))) =
    moveBase (indexFunctor (globalAutomorphicFamily.proj χ hχ)) (s ⋙ ModuleSlots.relabel q) rfl ⋙
      bundleReadings hA n ⋙ mapHo (pullValues (deRhamMap (inducedBundles i n))) := by
  have h := moveBase_chainReadings (isPullback_globalChains χ hχ) hA
    (m := (globalAutomorphicFamily χ hχ).ι) rfl ((ModuleSlots.position (Fin m)).along s)
      (chainsOfInduced_comp i s) (𝟭 E) (otherLabels q L')
        (chainsOfInduced_comp i (s ⋙ ModuleSlots.relabel q)) (chainsOfInduced_relabel q s)
  rw [chainsOfInduced_read i hA s] at h
  exact h.trans (chainsOfInduced_read i hA (s ⋙ ModuleSlots.relabel q))

variable {q s} {e₀ e₁ : E} {h₀ : IsInitial e₀} {h₁ : IsTerminal e₁}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {hM : leftFibrations (nerveMap (HeckeChain.toBase χ' hχ'))}
  (hA' : IsCoCartesianFibration (globalAutomorphicFamily.proj χ' hχ'))
  {z₁ : ((truncation 2).obj (globalAutomorphicFamily χ' hχ' : SSet.{u + 1})).HomotopyCategory}
  {z₂ : ((truncation 2).obj (globalAutomorphicFamily χ hχ : SSet.{u + 1})).HomotopyCategory}
  (c : Comparison (sourceReadings i hG hM hA') (inducedReadings i hG hM hA) moduleOutputs z₁ z₂)
  {t : (rootedTuples L' m).toBasedCategory ⥤ᵇ (imagedPrestack _
      (InducedPair.exists_isHomLift (i := i) hG hM) (InducedPair.existsUnique_factor (i := i) hG hM)
        (endsOperation (Ψ := s ⋙ ModuleSlots.forget (Fin m)) h₀
          (ModuleOperation.modulePosition _))).toBasedCategory}
  (ht : (RootTuple.underEnds ((ModuleSlots.position (Fin m)).along s) h₀ h₁ fun _ _ =>
        ModuleOperation.positionsMap_modulePosition _).prod t.toFunctor ⋙
      ImagedObject.imageFunctor _ _ (isStronglyCocartesian_of_factors _
        (InducedPair.existsUnique_factor (i := i) hG hM)) = pairsOfBundles i s)
  {t' : (rootedTuples L' n).toBasedCategory ⥤ᵇ (imagedPrestack _
      (InducedPair.exists_isHomLift (i := i) hG hM) (InducedPair.existsUnique_factor (i := i) hG hM)
        (endsOperation (Ψ := (s ⋙ ModuleSlots.relabel q) ⋙ ModuleSlots.forget (Fin n)) h₀
          (ModuleOperation.modulePosition _))).toBasedCategory}
  (ht' : (RootTuple.underEnds ((ModuleSlots.position (Fin n)).along (s ⋙ ModuleSlots.relabel q))
        h₀ h₁ fun _ _ => ModuleOperation.positionsMap_modulePosition _).prod t'.toFunctor ⋙
      ImagedObject.imageFunctor _ _ (isStronglyCocartesian_of_factors _
        (InducedPair.existsUnique_factor (i := i) hG hM)) =
      pairsOfBundles i (s ⋙ ModuleSlots.relabel q))

include ht ht'

/-- Comparisons at chosen images with other labels. -/
theorem map_app_relabel_heq (e : E) (k₁ k₂ k₁' k₂') :
    (mapHo (pullValues (deRhamMap ((otherLabels q L').comp t)))).map (c.app (Z := moduleOutputs) rfl
        ((RootTuple.ofEnds ((ModuleSlots.position (Fin m)).along s) h₀ h₁ fun _ _ =>
          ModuleOperation.positionsMap_modulePosition _).obj e) k₁ k₂) ≍
      (mapHo (pullValues (deRhamMap t'))).map (c.app (Z := moduleOutputs) rfl
        ((RootTuple.ofEnds ((ModuleSlots.position (Fin n)).along (s ⋙ ModuleSlots.relabel q))
          h₀ h₁ fun _ _ => ModuleOperation.positionsMap_modulePosition _).obj e) k₁' k₂') := by
  refine Comparison.map_app_heq c (s := (0 : Fin 1)) (s' := (0 : Fin 1))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _ _ _
  · exact ImagedReadings.seesOwnImages_ofFamily _ _ _ _ _
  · exact ImagedReadings.seesOwnImages_ofFamily _ _ _ _ _
  · rfl
  · exact fun _ => Subsingleton.elim (α := Fin 1) _ _
  · exact fun _ => Subsingleton.elim (α := Fin 1) _ _
  · rfl
  · have h₁ := image_pairsOfBundles (hG := hG) (hM := hM) ht e
    have h₂ := image_pairsOfBundles (hG := hG) (hM := hM) ht' e
    have h₃ := congrArg ((otherLabels q L').toFunctor ⋙ ·) h₁
    exact h₃.trans ((relabel_identity_pairsOfBundles q s e).trans h₂.symm)

/-- **Comparisons at bundles with points** at other labels. -/
theorem Comparison.relabel_atBundles (e : E) (k₁ k₂) :
    IsMovedMap (mapHo (pullValues (deRhamMap (otherLabels q L')))) (c.atBundles hA hA' ht e k₁ k₂)
      (c.atBundles hA hA' ht' e k₁ k₂) := by
  have hf := Comparison.isMovedMap_through (Z := moduleOutputs) rfl
    (sourceReadings_pairsOfBundles hA' ht) (inducedReadings_pairsOfBundles hA ht) c e k₁ k₂
    (pullValues_comp (deRhamMap_comp' (otherLabels q L') t).symm)
    ((map_app_relabel_heq hA hA' c ht ht' e k₁ k₂ k₁ k₂).trans
      (Comparison.through_heq (Z := moduleOutputs) rfl (sourceReadings_pairsOfBundles hA' ht')
        (inducedReadings_pairsOfBundles hA ht') c e k₁ k₂).symm)
  have hI := isMovedIso_relabel (i := i) q s hA
  have hF := relabel_inducedChains_read (i := i) q s hA
  have h₂ := relabel_inducedBundles_read (i := i) q s hA
  have h₁ := Functor.congr_obj (ModuleSlots.relabel_read (j := (globalAutomorphicFamily χ' hχ').ι)
    (α := globalAutomorphicFamily.proj χ' hχ') rfl hA' q) ⟨s.obj e, z₁, k₁⟩
  delta Comparison.atBundles
  exact IsMovedIso.isMovedMap_comp hI hF h₁ h₂ hf

omit ht ht' in
/-- **Comparisons on bundles with points are natural in the labels.** -/
theorem Comparison.relabel_onBundles (q : Fin m → Fin n) (Y : ModuleSlots.{u} (Fin m)) (k₁ k₂) :
    c.onBundles hA hA' ((ModuleSlots.relabel q).obj Y) k₁ k₂ ≍
      (mapHo (pullValues (deRhamMap (ModuleFibre.relabel L' fun i : ULift.{u} (Fin m) =>
        ULift.up.{u} (q i.down))))).map (c.onBundles hA hA' Y k₁ k₂) := by
  have ht := (exists_pairsOfBundles i hG hM ((Functor.const OneSlot.{u}).obj Y) isInitialOne
    isTerminalOne).choose_spec
  have ht' := (exists_pairsOfBundles i hG hM ((Functor.const OneSlot.{u}).obj Y ⋙
    ModuleSlots.relabel q) isInitialOne isTerminalOne).choose_spec
  have h₁ := c.atBundles_eq hA hA' ht ⟨PUnit.unit⟩ k₁ k₂
  have h₂ := c.atBundles_eq hA hA' ht' ⟨PUnit.unit⟩ k₁ k₂
  have key : IsMovedMap (mapHo (pullValues (deRhamMap (ModuleFibre.relabel L' fun i :
      ULift.{u} (Fin m) => ULift.up.{u} (q i.down))))) (c.onBundles hA hA' Y k₁ k₂)
      (c.onBundles hA hA' ((ModuleSlots.relabel q).obj Y) k₁ k₂) :=
    (c.relabel_atBundles hA hA' ht ht' ⟨PUnit.unit⟩ k₁ k₂).congr h₁ h₂
  exact HEq.symm key

end SatakeTheory.MainEquivalence
