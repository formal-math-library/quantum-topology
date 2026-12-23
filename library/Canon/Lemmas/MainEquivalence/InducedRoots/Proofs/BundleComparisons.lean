import Canon.Lemmas.MainEquivalence.Families.Proofs.IsomorphicChains
import Canon.Lemmas.MainEquivalence.Families.Proofs.ThroughComparisons
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ColourComparisons
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.BundleReadings

/-!
# Comparisons of readings on bundles with points

Comparisons of two objects of the families of `M` and of `G` at the chains of `M` are maps of their
readings at bundles with points.

## Main definitions

* `SatakeTheory.MainEquivalence.inducedReadingsIso`: the readings of `G` at induced bundles.
* `SatakeTheory.MainEquivalence.BundleComparison`: maps of readings at bundles with points.
* `SatakeTheory.MainEquivalence.Comparison.onBundles`: the maps that comparisons give.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsTheory
  LanglandsTheory.Hecke LanglandsStatement SSet SatakeTheory.ModuleFibre LanglandsSpectral
  DerivedGeometry
open CategoryTheory.Functor (BaseChange)
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open InfinityCat.SegalFibration (mapHo)
open SatakeTheory.Tori (bunHopfMap)
open SatakeTheory.CoarseFunctor

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k H H' : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [CommRing H'] [HopfAlgebra k H'] [Algebra.FiniteType k H']
  {π : H →ₐc[k] H'} {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {L' R : StackLine (bunStack X (hopfGroup k H'))}
  (i : StackLine.Iso (L'.tensor (R.tensor R)) (L.pullback (bunHopfMap X π)))
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ} {χ' : RatioFamily.{u, u + 1} L'}
  {hχ' : IsDetRatio χ'} (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
  (hA' : IsCoCartesianFibration (globalAutomorphicFamily.proj χ' hχ')) {n : ℕ}

/-- The readings at the induced chains are those at the induced bundles. -/
def inducedReadingsIso {E : Type (u + 1)} [Category.{0} E] (s : E ⥤ ModuleSlots.{u} (Fin n)) :
    chainReadings (isPullback_globalChains χ hχ) hA (m := (globalAutomorphicFamily χ hχ).ι) rfl
      ((ModuleSlots.position (Fin n)).along s) (inducedChains_comp i s) ≅
    moveBase (indexFunctor (globalAutomorphicFamily.proj χ hχ)) s rfl ⋙ bundleReadings hA n ⋙
      mapHo (pullValues (deRhamMap (inducedBundles i n))) :=
  chainReadingsIso _ _ _ _ _ _ (inducedChainsIso i s) (isHomLift_inducedChainsIso i s) ≪≫
    eqToIso (chainsOfInduced_read i hA s)

/-- **Maps from the readings of `M` to those of `G`** at bundles with points. -/
abbrev BundleComparison (Y : ModuleSlots.{u} (Fin n))
    {z₁ : ((truncation 2).obj (globalAutomorphicFamily χ' hχ' : SSet.{u + 1})).HomotopyCategory}
    {z₂ : ((truncation 2).obj (globalAutomorphicFamily χ hχ : SSet.{u + 1})).HomotopyCategory}
    (h₁ : (indexFunctor (globalAutomorphicFamily.proj χ' hχ')).obj z₁ = Y.operator)
    (h₂ : (indexFunctor (globalAutomorphicFamily.proj χ hχ)).obj z₂ = Y.operator) :=
  (bundleReadings hA' n).obj ⟨Y, z₁, h₁⟩ ⟶
    (bundleReadings hA n ⋙ mapHo (pullValues (deRhamMap (inducedBundles i n)))).obj ⟨Y, z₂, h₂⟩

variable {i} {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {hM : leftFibrations (nerveMap (HeckeChain.toBase χ' hχ'))}
  {z₁ : ((truncation 2).obj (globalAutomorphicFamily χ' hχ' : SSet.{u + 1})).HomotopyCategory}
  {z₂ : ((truncation 2).obj (globalAutomorphicFamily χ hχ : SSet.{u + 1})).HomotopyCategory}
  (c : Comparison (sourceReadings i hG hM hA') (inducedReadings i hG hM hA) moduleOutputs z₁ z₂)

section Ends

variable {E : Type (u + 1)} [Category.{0} E] {s : E ⥤ ModuleSlots.{u} (Fin n)} {e₀ e₁ : E}
  {h₀ : IsInitial e₀} {h₁ : IsTerminal e₁}
  {t : (rootedTuples L' n).toBasedCategory ⥤ᵇ (imagedPrestack _
      (InducedPair.exists_isHomLift (i := i) hG hM) (InducedPair.existsUnique_factor (i := i) hG hM)
        (endsOperation (Ψ := s ⋙ ModuleSlots.forget (Fin n)) h₀
          (ModuleOperation.modulePosition _))).toBasedCategory}
  (ht : (RootTuple.underEnds ((ModuleSlots.position (Fin n)).along s) h₀ h₁ fun _ _ =>
        ModuleOperation.positionsMap_modulePosition _).prod t.toFunctor ⋙
      ImagedObject.imageFunctor _ _ (isStronglyCocartesian_of_factors _
        (InducedPair.existsUnique_factor (i := i) hG hM)) = pairsOfBundles i s)

/-- The map at a tuple between the ends. -/
def Comparison.atBundles (e : E) (k₁ k₂) :
    BundleComparison i hA hA' (z₁ := z₁) (z₂ := z₂) (s.obj e) k₁ k₂ :=
  c.through (Z := moduleOutputs) (N := mapHo (pullValues (deRhamMap t))) rfl
    (sourceReadings_pairsOfBundles hA' ht) (inducedReadings_pairsOfBundles hA ht) e k₁ k₂ ≫
      (inducedReadingsIso i hA s).hom.app ⟨e, z₂, k₂⟩

end Ends

/-- The category with one object. -/
abbrev OneSlot : Type (u + 1) := Codiscrete PUnit.{u + 2}

/-- Its object comes first. -/
def isInitialOne : IsInitial (⟨PUnit.unit⟩ : OneSlot.{u}) :=
  IsInitial.ofUniqueHom (fun _ => ()) fun _ _ => rfl

/-- Its object comes last. -/
def isTerminalOne : IsTerminal (⟨PUnit.unit⟩ : OneSlot.{u}) :=
  IsTerminal.ofUniqueHom (fun _ => ()) fun _ _ => rfl

/-- **Comparisons on bundles with points.** -/
def Comparison.onBundles (Y : ModuleSlots.{u} (Fin n)) (k₁ k₂) :
    BundleComparison i hA hA' (z₁ := z₁) (z₂ := z₂) Y k₁ k₂ :=
  c.atBundles hA hA' (exists_pairsOfBundles i hG hM
    ((Functor.const OneSlot.{u}).obj Y) isInitialOne isTerminalOne).choose_spec ⟨PUnit.unit⟩ k₁ k₂

end SatakeTheory.MainEquivalence
