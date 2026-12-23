import Canon.Lemmas.MainEquivalence.Families.Proofs.FamilyParts
import Canon.Lemmas.MainEquivalence.Families.Proofs.ImagedPushes
import Canon.Lemmas.MainEquivalence.Families.Proofs.OwnReadings
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.InducedReadings
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.LosingImages
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.ReadPairs

/-!
# Actions read at chains that lose a given degree

Let `M → G` be a map of groups.  An action of a colour of either group on a module is read at the
chains for `M`, over an open part of the bundles of `M`.  The chains that lose a given degree are
enough if at all other chains the colour or the module vanishes.

## Main results

* `MainEquivalence.readsUniversallyOn_inducedReadings`: colours of `G`.
* `MainEquivalence.readsUniversallyOn_sourceReadings`: colours of `M`.
-/

universe u

noncomputable section

open CategoryTheory InfinityCat DerivedGeometry AlgebraicGeometry ClassicalLanglands HopfAlgebra
  LanglandsStatement LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke SatakeTheory SSet Simplicial
  SatakeTheory.HeckeKernel SatakeTheory.ModuleFibre SatakeTheory.Tori SatakeTheory.MainEquivalence
open DerivedGeometry.Prestack (sheafClass)
open SSet.Truncated (HomotopyCategory)

namespace MainEquivalence

variable {k H₁ H₂ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H₁]
  [HopfAlgebra k H₁] [Algebra.FiniteType k H₁] [ConnectedSpace (PrimeSpectrum H₁)] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] [ConnectedSpace (PrimeSpectrum H₂)]
  {φ : H₂ →ₐc[k] H₁} {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L R : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  (i : StackLine.Iso (L.tensor (R.tensor R)) (L₂.pullback (bunHopfMap X φ)))
  (hφ : IsIntegralHom (isogenyHom φ).left) (hH₁ : IsReductive k H₁) (hH₂ : IsReductive k H₂)
  {χ : RatioFamily.{u, u + 1} L₂} {hχ : IsDetRatio χ} {χ' : RatioFamily.{u, u + 1} L}
  {hχ' : IsDetRatio χ'} (hG : SSet.leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hM : SSet.leftFibrations (nerveMap (HeckeChain.toBase χ' hχ')))
  {n s : ℕ} (e : Fin (n + 1) → Fin s) {W : FDComod.{u, u} k H₁} (hW : Module.finrank k W = 1)
  (w : ℤ) {O : ObjectProperty (bunStack X (hopfGroup k H₁)).obj}
  (hO : (bunStack X (hopfGroup k H₁)).IsOpenPart O)

section Second

variable (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
  {v₀ : partPoints (Limits.pullback.fst (automorphicPoints.toAlgebras k H₂ X) (toAnimated k) ≫
      automorphicPoints.toOperation k H₂ X) (colourChain.{u} n) ⟶ moduleFamily k}
  (hv₀ : IsCorrespondenceSection
    (Limits.pullback.fst (automorphicPoints.toAlgebras k H₂ X) (toAnimated k) ≫
      automorphicPoints.toOperation k H₂ X)
    (Limits.pullback.snd (automorphicPoints.toAlgebras k H₂ X) (toAnimated k)) (moduleFamilyProj k)
    (colourChain.{u} n) v₀)

include hφ hH₁ hH₂ hW in
/-- **Actions of colours of `G` have universal readings at the chains that lose a given degree**, if
the colour or the module vanishes at the chains for `G` that do not come from these. -/
theorem readsUniversallyOn_inducedReadings {x : (globalAutomorphicFamily χ hχ : SSet.{u + 1}) _⦋0⦌}
    {s₀ : partPoints (globalOperations χ hχ) (ComposableArrows.mk₀ (besideLabels.{u} n s)) ⟶
      moduleFamily k}
    {hs₀ : IsCorrespondenceSection (globalOperations χ hχ) (globalAlgebras χ hχ)
      (moduleFamilyProj k) (ComposableArrows.mk₀ (besideLabels.{u} n s)) s₀}
    (h : (globalAutomorphicFamily χ hχ).ι.app _ x =
      (⟨ComposableArrows.mk₀ (besideLabels.{u} n s), s₀, hs₀⟩ : CorrespondenceSimplex _ _ _ _))
    (hV : toPoints (globalOperations χ hχ) (ComposableArrows.mk₀ (besideLabels.{u} n s))
      (tuplePart (SatakeTheory.MainEquivalence.colourPosition.{u} n s)) ≫ s₀ = labelsValue χ hχ hv₀ s)
    {M₀ : (Prestack.QCoh (rootedTuples L₂ s).deRham : SSet.{u + 1}) _⦋0⦌}
    (hM₀ : toPoints (globalOperations χ hχ) (ComposableArrows.mk₀ (besideLabels.{u} n s))
      (tuplePart (modulePlace.{u} n s)) ≫ s₀ =
        operationMap hG (startFunctor L₂ (identityOperation (besideLabels.{u} n s))) ≫
          Prestack.sectionMap _ M₀)
    {z : ((truncation 2).obj (globalAutomorphicFamily χ hχ : SSet.{u + 1})).HomotopyCategory}
    {f : HomotopyCategory.mk x ⟶ z}
    (hf : (indexFunctor (globalAutomorphicFamily.proj χ hχ)).IsStronglyCocartesian
      (colourAction.{u + 1} n e) f)
    (hoff : ∀ c ∈ pointsOff ((losesDegreeι L e W w).comp (twistedLifts i _)),
      IsField ((curveLifts i (toLastPart _)).p.obj c) → O (lastLift c) →
        VanishesAt (sheafClass (labelsChainSheaf hG e hv₀)) c.fst ∨
          VanishesAt (sheafClass M₀) ((labelsFirst L₂ e).obj c.fst)) :
    (inducedReadings i hG hM hA).ReadsUniversallyOn
      (ρ := ModuleOperation.toOperation.obj (mapOperation (colourAction.{u + 1} n e)))
      (j := losingPairsι i hG hM hO e W w) (t := bundlesOver i hG hM _ hO)
        (r := losingPairsLast i hG hM hO e W w) rfl f := by
  refine readsUniversallyOn_ofFamily
    (ρ := ModuleOperation.toOperation.obj (mapOperation (colourAction.{u + 1} n e)))
    (j := losingPairsι i hG hM hO e W w) (t := bundlesOver i hG hM _ hO)
    (r := losingPairsLast i hG hM hO e W w) rfl
    (isPullback_globalChains χ hχ) (PairedChain.toSecond_comp _) hA (globalAutomorphicFamily χ hχ).ι
    rfl (hlift' := exists_isHomLift_of_leftFibrations hG)
    (hfac' := existsUnique_factor_of_leftFibrations hG)
    (losingPairsLast_comp_second i hG hM hO e W w) (readsUniversally_ownReadings hG hA hH₂ hf)
    (isUniversallyLeftAdjointable_imagedAlong_toOutput hH₂ hG _)
    (isEmbeddedPart_losingSecond i hG hM e hW w hO hH₁ hφ hH₂)
    (isSeenAtFields_imagedSecond i hG hM e hO hH₁ hH₂)
    fun hx M m' hm' h₀ y hy hf => ?_
  obtain ⟨c, hc, hcf, hcO, ⟨g⟩⟩ := exists_mem_pointsOff_second i hG hM e w hO hy hf
  exact vanishesAt_of_read_pair hG hA hv₀ h hV hM₀ hx hm' h₀ g (hoff c hc hcf hcO)

end Second

section First

variable (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ' hχ'))
  {v₀ : partPoints (Limits.pullback.fst (automorphicPoints.toAlgebras k H₁ X) (toAnimated k) ≫
      automorphicPoints.toOperation k H₁ X) (colourChain.{u} n) ⟶ moduleFamily k}
  (hv₀ : IsCorrespondenceSection
    (Limits.pullback.fst (automorphicPoints.toAlgebras k H₁ X) (toAnimated k) ≫
      automorphicPoints.toOperation k H₁ X)
    (Limits.pullback.snd (automorphicPoints.toAlgebras k H₁ X) (toAnimated k)) (moduleFamilyProj k)
    (colourChain.{u} n) v₀)

omit [ConnectedSpace (PrimeSpectrum H₂)] in
include hH₁ hW in
/-- **Actions of colours of `M` have universal readings at the chains that lose a given degree**, if
the colour or the module vanishes at the others. -/
theorem readsUniversallyOn_sourceReadings {x : (globalAutomorphicFamily χ' hχ' : SSet.{u + 1}) _⦋0⦌}
    {s₀ : partPoints (globalOperations χ' hχ') (ComposableArrows.mk₀ (besideLabels.{u} n s)) ⟶
      moduleFamily k}
    {hs₀ : IsCorrespondenceSection (globalOperations χ' hχ') (globalAlgebras χ' hχ')
      (moduleFamilyProj k) (ComposableArrows.mk₀ (besideLabels.{u} n s)) s₀}
    (h : (globalAutomorphicFamily χ' hχ').ι.app _ x =
      (⟨ComposableArrows.mk₀ (besideLabels.{u} n s), s₀, hs₀⟩ : CorrespondenceSimplex _ _ _ _))
    (hV : toPoints (globalOperations χ' hχ') (ComposableArrows.mk₀ (besideLabels.{u} n s))
      (tuplePart (SatakeTheory.MainEquivalence.colourPosition.{u} n s)) ≫ s₀ =
        labelsValue χ' hχ' hv₀ s)
    {M₀ : (Prestack.QCoh (rootedTuples L s).deRham : SSet.{u + 1}) _⦋0⦌}
    (hM₀ : toPoints (globalOperations χ' hχ') (ComposableArrows.mk₀ (besideLabels.{u} n s))
      (tuplePart (modulePlace.{u} n s)) ≫ s₀ =
        operationMap hM (startFunctor L (identityOperation (besideLabels.{u} n s))) ≫
          Prestack.sectionMap _ M₀)
    {z : ((truncation 2).obj (globalAutomorphicFamily χ' hχ' : SSet.{u + 1})).HomotopyCategory}
    {f : HomotopyCategory.mk x ⟶ z}
    (hf : (indexFunctor (globalAutomorphicFamily.proj χ' hχ')).IsStronglyCocartesian
      (colourAction.{u + 1} n e) f)
    (hoff : ∀ c : (labelsActionFibre L e).obj, ¬ losesDegree L e W w c →
      IsField ((labelsActionFibre L e).p.obj c) →
        VanishesAt (sheafClass (labelsChainSheaf hM e hv₀)) c ∨
          VanishesAt (sheafClass M₀) ((labelsFirst L e).obj c)) :
    (sourceReadings i hG hM hA).ReadsUniversallyOn
      (ρ := ModuleOperation.toOperation.obj (mapOperation (colourAction.{u + 1} n e)))
      (j := losingPairsι i hG hM hO e W w) (t := bundlesOver i hG hM _ hO)
        (r := losingPairsLast i hG hM hO e W w) rfl f := by
  refine readsUniversallyOn_ofFamily
    (ρ := ModuleOperation.toOperation.obj (mapOperation (colourAction.{u + 1} n e)))
    (j := losingPairsι i hG hM hO e W w) (t := bundlesOver i hG hM _ hO)
    (r := losingPairsLast i hG hM hO e W w) rfl
    (isPullback_globalChains χ' hχ') rfl hA (globalAutomorphicFamily χ' hχ').ι
    rfl (hlift' := exists_isHomLift_of_leftFibrations hM)
    (hfac' := existsUnique_factor_of_leftFibrations hM)
    (losingPairsLast_comp_first i hG hM hO e W w) (readsUniversally_ownReadings hM hA hH₁ hf)
    (isUniversallyLeftAdjointable_imagedAlong_toOutput hH₁ hM _)
    (isEmbeddedPart_losingFirst i hG hM e hW w hO) (isSeenAtFields_imagedFirst i hG hM e hO hH₁)
    fun hx M m' hm' h₀ y hy hf => ?_
  obtain ⟨c, hc, hcf, ⟨g⟩⟩ := exists_mem_pointsOff_first i hG hM e w hO hy hf
  exact vanishesAt_of_read_pair hM hA hv₀ h hV hM₀ hx hm' h₀ g (hoff c hc hcf)

end First

end MainEquivalence

end
