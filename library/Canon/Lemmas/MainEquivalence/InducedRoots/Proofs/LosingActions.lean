import Canon.Lemmas.MainEquivalence.Families.Proofs.ComappedParts
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.BesideSections
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.ComparedFamilies
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.UniversalLosses

/-!
# Actions of representations read at chains that lose a given degree

Let `M → G` be a map of groups.  A representation of either dual group acts on a half-twisted
crystal with labels.  The action is read at the chains for `M`, over an open part of the bundles of
`M`.  The chains that lose a given degree are enough if the Hecke colour of the representation or
the crystal vanishes at the others.

## Main results

* `SatakeTheory.MainEquivalence.readsUniversallyOn_sourceSatakeReadings`: representations for `M`.
* `SatakeTheory.MainEquivalence.readsUniversallyOn_inducedSatakeReadings`: those for `G`.
-/

universe u

noncomputable section

open CategoryTheory InfinityCat DerivedGeometry AlgebraicGeometry ClassicalLanglands HopfAlgebra
  LanglandsStatement LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke SSet Simplicial
  SatakeTheory.HeckeKernel SatakeTheory.ModuleFibre SatakeTheory.Tori
open DerivedGeometry.Prestack (sheafClass)
open InfinityCat.SegalFibration (mapHo)
open LanglandsTheory.RanTuples (wholeObj)
open SSet.Truncated (HomotopyCategory)
open _root_.MainEquivalence (VanishesAt bundlesOver curveLifts lastLift losesDegree losesDegreeι
  losingPairsLast losingPairsι pointsOff toLastPart twistedLifts)

namespace SatakeTheory.MainEquivalence

section Values

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ)) {n s : ℕ}
  {e : Fin (n + 1) → Fin s}

/-- A colour that acts on a module with the same labels. -/
theorem toHecke_map_actAt :
    PlainOperator.toHecke.map (actAt.{u} e id) = colourAction.{u + 1} n e :=
  (congrArg (· ≫ colourAction n e) (relabelModule_id (wholeObj n) s)).trans (Category.id_comp _)

include hS hG hL hA in
/-- The values of actions of representations are actions of their Hecke colours. -/
theorem isStronglyCocartesian_satakeValues {U V} {f : U ⟶ V}
    (hf : (indexFunctor (plainProj (satakeFamily.proj hχ S))).IsStronglyCocartesian
      (actAt.{u} e id) f) {x} {ε : x ⟶ (satakeValues hχ S).obj U} [IsIso ε]
    (hε : (indexFunctor (globalAutomorphicFamily.proj χ hχ)).IsHomLift (𝟙 (besideLabels.{u} n s))
      ε) : (indexFunctor (globalAutomorphicFamily.proj χ hχ)).IsStronglyCocartesian
        (colourAction.{u + 1} n e) (ε ≫ (satakeValues hχ S).map f) := by
  have h₁ : (indexFunctor (globalAutomorphicFamily.proj χ hχ)).IsStronglyCocartesian
    (colourAction.{u + 1} n e) ((satakeValues hχ S).map f) := toHecke_map_actAt.{u} ▸
      (keepsLifts_satakeValues hχ hS hG hL hA).isStronglyCocartesian hf
  have h₂ : (indexFunctor (globalAutomorphicFamily.proj χ hχ)).IsStronglyCocartesian
    (𝟙 (besideLabels.{u} n s) ≫ colourAction.{u + 1} n e) (ε ≫ (satakeValues hχ S).map f) :=
      inferInstance
  rwa [Category.id_comp] at h₂

end Values

variable {k H₁ H₂ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H₁]
  [HopfAlgebra k H₁] [Algebra.FiniteType k H₁] [ConnectedSpace (PrimeSpectrum H₁)] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] [ConnectedSpace (PrimeSpectrum H₂)]
  {φ : H₂ →ₐc[k] H₁} {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L R : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  (i : StackLine.Iso (L.tensor (R.tensor R)) (L₂.pullback (bunHopfMap X φ)))
  (hφ : IsIntegralHom (isogenyHom φ).left) (hH₁ : IsReductive k H₁) (hH₂ : IsReductive k H₂)
  {χ : RatioFamily.{u, u + 1} L₂} {hχ : IsDetRatio χ} {χ' : RatioFamily.{u, u + 1} L}
  {hχ' : IsDetRatio χ'} {BM BG : Prestack k}
  {S₁ : representationFamily X BM ⟶ (automorphicFamily k H₁ X : SSet.{u + 1})}
  {S₂ : representationFamily X BG ⟶ (automorphicFamily k H₂ X : SSet.{u + 1})}
  (hS₁ : PreservesValuesAndColimits (representationFamily.proj X BM)
    (automorphicFamily.proj k H₁ X) S₁)
  (hS₂ : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H₂ X) S₂)
  (hG : SSet.leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hM : SSet.leftFibrations (nerveMap (HeckeChain.toBase χ' hχ')))
  (hL₁ : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H₁) (X := X))))
  (hL₂ : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H₂) (X := X))))
  (hA₁ : IsCoCartesianFibration (globalAutomorphicFamily.proj χ' hχ'))
  (hA₂ : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
  {n s : ℕ} (e : Fin (n + 1) → Fin s) {W : FDComod.{u, u} k H₁} (hW : Module.finrank k W = 1)
  (w : ℤ) {O : ObjectProperty (bunStack X (hopfGroup k H₁)).obj}
  (hO : (bunStack X (hopfGroup k H₁)).IsOpenPart O)
  -- the colours
  {v₁ : partPoints (Limits.pullback.fst (automorphicPoints.toAlgebras k H₁ X) (toAnimated k) ≫
      automorphicPoints.toOperation k H₁ X) (colourChain.{u} n) ⟶ moduleFamily k}
  {hv₁ : IsCorrespondenceSection
    (Limits.pullback.fst (automorphicPoints.toAlgebras k H₁ X) (toAnimated k) ≫
      automorphicPoints.toOperation k H₁ X)
    (Limits.pullback.snd (automorphicPoints.toAlgebras k H₁ X) (toAnimated k)) (moduleFamilyProj k)
    (colourChain.{u} n) v₁}
  {v₂ : partPoints (Limits.pullback.fst (automorphicPoints.toAlgebras k H₂ X) (toAnimated k) ≫
      automorphicPoints.toOperation k H₂ X) (colourChain.{u} n) ⟶ moduleFamily k}
  {hv₂ : IsCorrespondenceSection
    (Limits.pullback.fst (automorphicPoints.toAlgebras k H₂ X) (toAnimated k) ≫
      automorphicPoints.toOperation k H₂ X)
    (Limits.pullback.snd (automorphicPoints.toAlgebras k H₂ X) (toAnimated k)) (moduleFamilyProj k)
    (colourChain.{u} n) v₂}
  {T₁ : (representationFamily X BM : SSet.{u + 1}) _⦋0⦌} (hT₁ : (S₁.app _ T₁).1 = ⟨_, v₁, hv₁⟩)
  {T₂ : (representationFamily X BG : SSet.{u + 1}) _⦋0⦌} (hT₂ : (S₂.app _ T₂).1 = ⟨_, v₂, hv₂⟩)
  {M₁ : (halfTwistedProd L (pointsStack X (ULift.{u} (Fin s))) : SSet.{u + 1}) _⦋0⦌}
  {M₂ : (halfTwistedProd L₂ (pointsStack X (ULift.{u} (Fin s))) : SSet.{u + 1}) _⦋0⦌}

section First

variable {K hK N U V} (w₁ : ColourBeside (indexFunctor (representationFamily.proj X BM))
      (indexFunctor (plainProj (satakeFamily.proj hχ' S₁)))
      (mapHo (Limits.pullback.fst _ _ ≫
        Limits.pullback.snd (globalAutomorphicFamily.keepColours χ' hχ') S₁))
      ⟨⟨wholeObj n, s⟩, K, hK⟩ N U) {κ : HomotopyCategory.mk T₁ ≅ K}
    (hκ : (indexFunctor (representationFamily.proj X BM)).IsHomLift (𝟙 (wholeObj n)) κ.hom)
    {m : (labelledModules hS₁ hM s).obj (hoObj M₁) ≅ N}
    (hm : (indexFunctor (plainProj (satakeFamily.proj hχ' S₁))).IsHomLift
      (𝟙 (PlainOperator.moduleObject s)) m.hom) {f : U ⟶ V}
    (hf : (indexFunctor (plainProj (satakeFamily.proj hχ' S₁))).IsStronglyCocartesian
      (actAt.{u} e id) f)

omit [ConnectedSpace (PrimeSpectrum H₂)] in
include hW hH₁ hT₁ w₁ hκ hm hf in
/-- **Actions of representations of the dual group of `M`** have universal readings at the chains
that lose a given degree, if the colour or the crystal vanishes at the others. -/
theorem readsUniversallyOn_sourceSatakeReadings
    (hoff : ∀ c : (labelsActionFibre L e).obj, ¬ losesDegree L e W w c →
      IsField ((labelsActionFibre L e).p.obj c) →
        VanishesAt (sheafClass (labelsChainSheaf hM e hv₁)) c ∨
          VanishesAt (sheafClass (tupleCrystal (k := k) M₁))
            ((labelsFirst L e).obj c)) :
    (sourceSatakeReadings i hS₁ hG hM hL₁ hA₁).ReadsUniversallyOn
      (ρ := ModuleOperation.toOperation.obj (mapOperation (colourAction.{u + 1} n e)))
      (j := losingPairsι i hG hM hO e W w)
      (t := bundlesOver i hG hM _ hO)
      (r := losingPairsLast i hG hM hO e W w) rfl f := by
  obtain ⟨x, s₀, hs₀, ε, hε, h, hV, hM₀⟩ :=
    exists_sections_of_colourBeside hS₁ hM hL₁ hA₁ hT₁ w₁ hκ hm
  refine ImagedReadings.ReadsUniversallyOn.comap (R := sourceReadings i hG hM hA₁)
    (F := satakeValues hχ' S₁) hε ?_
  exact _root_.MainEquivalence.readsUniversallyOn_sourceReadings i hH₁ hG hM e hW w hO hA₁ hv₁ h
    hV hM₀ (isStronglyCocartesian_satakeValues hS₁ hM hL₁ hA₁ hf hε) hoff

end First

section Second

variable {K hK N U V} (w₂ : ColourBeside (indexFunctor (representationFamily.proj X BG))
      (indexFunctor (plainProj (satakeFamily.proj hχ S₂)))
      (mapHo (Limits.pullback.fst _ _ ≫
        Limits.pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S₂))
      ⟨⟨wholeObj n, s⟩, K, hK⟩ N U) {κ : HomotopyCategory.mk T₂ ≅ K}
    (hκ : (indexFunctor (representationFamily.proj X BG)).IsHomLift (𝟙 (wholeObj n)) κ.hom)
    {m : (labelledModules hS₂ hG s).obj (hoObj M₂) ≅ N}
    (hm : (indexFunctor (plainProj (satakeFamily.proj hχ S₂))).IsHomLift
      (𝟙 (PlainOperator.moduleObject s)) m.hom) {f : U ⟶ V}
    (hf : (indexFunctor (plainProj (satakeFamily.proj hχ S₂))).IsStronglyCocartesian
      (actAt.{u} e id) f)

include hφ hW hH₁ hH₂ hT₂ w₂ hκ hm hf in
/-- **Actions of representations of the dual group of `G`** have universal readings at the chains
that lose a given degree, if the colour or the crystal vanishes at the chains for `G` that do not
come from these. -/
theorem readsUniversallyOn_inducedSatakeReadings
    (hoff : ∀ c ∈ pointsOff
      ((losesDegreeι L e W w).comp (twistedLifts i _)),
      IsField ((curveLifts i (toLastPart _)).p.obj c) →
        O (lastLift c) →
        VanishesAt (sheafClass (labelsChainSheaf hG e hv₂)) c.fst ∨
          VanishesAt (sheafClass (tupleCrystal (k := k) M₂))
            ((labelsFirst L₂ e).obj c.fst)) :
    (inducedSatakeReadings i hS₂ hG hM hL₂ hA₂).ReadsUniversallyOn
      (ρ := ModuleOperation.toOperation.obj (mapOperation (colourAction.{u + 1} n e)))
      (j := losingPairsι i hG hM hO e W w)
      (t := bundlesOver i hG hM _ hO)
      (r := losingPairsLast i hG hM hO e W w) rfl f := by
  obtain ⟨x, s₀, hs₀, ε, hε, h, hV, hM₀⟩ :=
    exists_sections_of_colourBeside hS₂ hG hL₂ hA₂ hT₂ w₂ hκ hm
  refine ImagedReadings.ReadsUniversallyOn.comap (R := inducedReadings i hG hM hA₂)
    (F := satakeValues hχ S₂) hε ?_
  exact _root_.MainEquivalence.readsUniversallyOn_inducedReadings i hφ hH₁ hH₂ hG hM e hW w hO hA₂
    hv₂ h hV hM₀ (isStronglyCocartesian_satakeValues hS₂ hG hL₂ hA₂ hf hε) hoff

end Second

end SatakeTheory.MainEquivalence

end
