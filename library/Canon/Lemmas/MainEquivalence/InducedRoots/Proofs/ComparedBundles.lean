import Canon.Lemmas.MainEquivalence.Families.Proofs.LoneComparisons
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.BundleComparisons
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.BundlePoints
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.ComparedFamilies

/-!
# Comparisons of modules are maps on bundles with points

Comparisons of the modules of `M` and of `G` with labels are read at bundles for `M` with points at
the labels.  If no colour stands beside the modules, they are all maps of these readings.

## Main results

* `SatakeTheory.MainEquivalence.Comparison.existsUnique_atBundles`: for the automorphic families.
* `SatakeTheory.MainEquivalence.existsUnique_onBundles`: for the modules of representations.
-/

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsTheory
  LanglandsTheory.Hecke LanglandsStatement SSet SatakeTheory.ModuleFibre LanglandsSpectral
  DerivedGeometry
open DerivedGeometry.ClassicalPrestack (deRhamMap isWeakEquivalence_fibre_deRhamMap)
open InfinityCat.SegalFibration (mapHo)
open SatakeTheory.Tori (bunHopfMap)
open SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

section Lifts

variable {𝒳 ℰ 𝒟 : Type*} [Category* 𝒳] [Category* ℰ] [Category* 𝒟] {p : ℰ ⥤ 𝒟} {S : 𝒟}

/-- Isomorphisms that lie over identities do so after equalities. -/
theorem isHomLift_of_eq_trans {F G K : 𝒳 ⥤ ℰ} {β : F ≅ K} {α : F ≅ G} {h : G = K}
    (hβ : β = α ≪≫ eqToIso h) {x : 𝒳} (hα : p.IsHomLift (𝟙 S) (α.hom.app x)) :
    p.IsHomLift (𝟙 S) (β.hom.app x) := by
  subst hβ h
  rwa [eqToIso_refl, Iso.trans_refl]

/-- Maps over an identity that are given by the elements of a set are so after isomorphisms. -/
theorem existsUnique_comp_of_isIso {C : Type*} {x y z : ℰ} {f : C → (x ⟶ y)} {j : y ⟶ z} {g : x ⟶ z}
    (hg : p.IsHomLift (𝟙 S) g) (hj : IsIso j) (hj' : p.IsHomLift (𝟙 S) j)
    (h : ∀ {g : x ⟶ y}, p.IsHomLift (𝟙 S) g → ∃! c, f c = g) : ∃! c, f c ≫ j = g := by
  have : p.IsHomLift (𝟙 S) (inv j) := inferInstance
  have h' : p.IsHomLift (𝟙 S) (g ≫ inv j) := by
    rw [← Category.comp_id (𝟙 S)]
    infer_instance
  exact (existsUnique_congr fun _ => IsIso.eq_comp_inv j).1 (h h')

end Lifts

/-- The module is the output of its identity. -/
theorem ofEnds_eq_output {n : ℕ} (Y : ModuleSlots.{u} (Fin n)) :
    (RootTuple.ofEnds ((ModuleSlots.position (Fin n)).along ((Functor.const OneSlot.{u}).obj Y))
      isInitialOne isTerminalOne fun _ _ =>
        ModuleOperation.positionsMap_modulePosition _).obj ⟨PUnit.unit⟩ =
      RootTuple.output (Operation.identity (π := HeckeActionOperad.toFinPtd) Y.operator
        (ModuleOperation.modulePosition Y.operator)) :=
  RootTuple.alone_eq_output ((PartTuple.ofEmbedding (ModuleSlots.position (Fin n)) ⋙ PartTuple.along
    (F := HeckeActionOperad.toFinPtd) (ModuleSlots.forget (Fin n))).obj Y) (s := (0 : Fin 1))
      fun _ => Subsingleton.elim (α := Fin 1) _ _

variable {k H H' : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [CommRing H'] [HopfAlgebra k H'] [Algebra.FiniteType k H']
  {π : H →ₐc[k] H'} {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {L' R : StackLine (bunStack X (hopfGroup k H'))}
  {i : StackLine.Iso (L'.tensor (R.tensor R)) (L.pullback (bunHopfMap X π))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ} {χ' : RatioFamily.{u, u + 1} L'}
  {hχ' : IsDetRatio χ'} (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ)) {n : ℕ}

omit [Algebra.FiniteType k H'] in
/-- The isomorphism of the readings of `G` lies over identities. -/
theorem isHomLift_inducedReadingsIso {E : Type (u + 1)} [Category.{0} E]
    (s : E ⥤ ModuleSlots.{u} (Fin n)) (x) : (valuePositions _).IsHomLift (𝟙 (FinPtd.of 1))
      ((inducedReadingsIso (hχ := hχ) i hA s).hom.app x) := by
  refine isHomLift_of_eq_trans (by exact rfl) ?_
  exact isHomLift_chainReadingsIso (Θ := s ⋙ (Functor.const _).obj (FinPtd.of 1)) _ _ _ _ _ _ _ _ _

variable {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {hM : leftFibrations (nerveMap (HeckeChain.toBase χ' hχ'))}
  (hA' : IsCoCartesianFibration (globalAutomorphicFamily.proj χ' hχ'))

/-- **Comparisons of modules alone** are all maps of their readings at bundles with points. -/
theorem Comparison.existsUnique_atBundles {Y : ModuleSlots.{u} (Fin n)}
    (hY : Function.Bijective Y.mark) (hp : ∀ r, r = ModuleOperation.modulePosition Y.operator)
    {t : (rootedTuples L' n).toBasedCategory ⥤ᵇ (imagedPrestack _
      (InducedPair.exists_isHomLift (i := i) hG hM) (InducedPair.existsUnique_factor (i := i) hG hM)
        (endsOperation (Ψ := (Functor.const OneSlot.{u}).obj Y ⋙ ModuleSlots.forget (Fin n))
          isInitialOne (ModuleOperation.modulePosition _))).toBasedCategory}
    (ht : (RootTuple.underEnds ((ModuleSlots.position (Fin n)).along
        ((Functor.const OneSlot.{u}).obj Y)) isInitialOne isTerminalOne fun _ _ =>
        ModuleOperation.positionsMap_modulePosition _).prod t.toFunctor ⋙
      ImagedObject.imageFunctor _ _ (isStronglyCocartesian_of_factors _
        (InducedPair.existsUnique_factor (i := i) hG hM)) =
          pairsOfBundles i ((Functor.const OneSlot.{u}).obj Y)) {z₁ z₂ k₁ k₂}
    {g : BundleComparison i hA hA' (z₁ := z₁) (z₂ := z₂)
      (((Functor.const OneSlot.{u}).obj Y).obj ⟨PUnit.unit⟩) k₁ k₂}
    (hg : (valuePositions _).IsHomLift (𝟙 (FinPtd.of 1)) g) :
    ∃! c : Comparison (sourceReadings i hG hM hA') (inducedReadings i hG hM hA) moduleOutputs z₁ z₂,
      c.atBundles hA hA' ht ⟨PUnit.unit⟩ k₁ k₂ = g := by
  have hN : (mapHo (pullValues (deRhamMap t))).IsEquivalence :=
    isEquivalence_hoFunctor_map (isEquivalence_pullValues (isWeakEquivalence_fibre_deRhamMap _
      fun R _ => (isPointEquivalence_pairsOfBundles (hG := hG) (hM := hM) hY ht).isEquivalence_fibre
        R))
  have h₁ : (sourceReadings i hG hM hA').KeepsSelections :=
    ImagedReadings.keepsSelections_ofFamily _ _ _ _ _
  have h₂ : (inducedReadings i hG hM hA).KeepsSelections :=
    ImagedReadings.keepsSelections_ofFamily _ _ _ _ _
  delta Comparison.atBundles
  refine existsUnique_comp_of_isIso hg (by exact NatIso.hom_app_isIso _ _)
    (by exact isHomLift_inducedReadingsIso _ _ _) fun h => ?_
  refine existsUnique_through ?_ h₁ h₂ hp _ (p := valuePositions _) ?_ _ _ ?_ _ _ ?_
  · exact hN
  · exact (Operators.ofSymMon (isSymmetricMonoidalFunctor_pullValues (deRhamMap t))).over_eq
  · exact ofEnds_eq_output Y
  · exact h

variable {BG BM : Prestack k}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {S' : representationFamily X BM ⟶ (automorphicFamily k H' X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)
  (hS' : PreservesValuesAndColimits (representationFamily.proj X BM)
    (automorphicFamily.proj k H' X) S')
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hL' : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H') (X := X))))

/-- **Comparisons of modules are maps on bundles with points.** -/
theorem existsUnique_onBundles {x₁ x₂} {Y : ModuleSlots.{u} (Fin n)}
    (hY : Function.Bijective Y.mark) (hp : ∀ r, r = ModuleOperation.modulePosition Y.operator)
    (k₁ k₂) {g : BundleComparison i hA hA' (z₁ := (satakeValues hχ' S').obj x₁)
      (z₂ := (satakeValues hχ S).obj x₂) Y k₁ k₂}
    (hg : (valuePositions _).IsHomLift (𝟙 (FinPtd.of 1)) g) :
    ∃! c : Comparison (sourceSatakeReadings i hS' hG hM hL' hA')
      (inducedSatakeReadings i hS hG hM hL hA) moduleOutputs x₁ x₂,
      c.ofComap.onBundles hA hA' Y k₁ k₂ = g := by
  refine (Comparison.bijective_ofComap.existsUnique_iff
    (p := fun c => c.onBundles hA hA' Y k₁ k₂ = g)).1 ?_
  delta Comparison.onBundles
  exact Comparison.existsUnique_atBundles hA hA' hY hp _ hg

end SatakeTheory.MainEquivalence
