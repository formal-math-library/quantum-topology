import Canon.Lemmas.MainEquivalence.Families.Proofs.PairedIsomorphisms
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.LosingActions
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.SatakePairs

/-!
# Comparisons of values at chains that lose a given degree

Let `M → G` be a map of groups.  Representations of the two dual groups act on half-twisted crystals
for `M` and for `G`, and comparisons of the representations and of the crystals give one of the
values.  It is an isomorphism on the bundles of an open part if the comparison of the crystals is an
isomorphism, that of the representations is one at the chains that lose a given degree, and at other
chains the representations or the crystals vanish.

## Main results

* `SatakeTheory.MainEquivalence.isIso_restrict_of_colourBeside`: comparisons of colours and modules.
* `SatakeTheory.MainEquivalence.isIso_restrict_satakeValue`: comparisons of values.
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

section Readings

variable {k H H' : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [CommRing H'] [HopfAlgebra k H'] [Algebra.FiniteType k H']
  {π : H →ₐc[k] H'} {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {L' R : StackLine (bunStack X (hopfGroup k H'))}
  {i : StackLine.Iso (L'.tensor (R.tensor R)) (L.pullback (bunHopfMap X π))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ} {χ' : RatioFamily.{u, u + 1} L'}
  {hχ' : IsDetRatio χ'} {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {hM : leftFibrations (nerveMap (HeckeChain.toBase χ' hχ'))} {𝒳₁ 𝒴₁ 𝒳₂ 𝒴₂ : Type*}
  [Category* 𝒳₁] [Category* 𝒴₁] [Category* 𝒳₂] [Category* 𝒴₂]
  {P₁ : 𝒳₁ ⥤ FactorisationOperad.{u + 1}} {P₁' : 𝒴₁ ⥤ PlainOperator.{u + 1}} {c₁ : 𝒴₁ ⥤ 𝒳₁}
  {P₂ : 𝒳₂ ⥤ FactorisationOperad.{u + 1}} {P₂' : 𝒴₂ ⥤ PlainOperator.{u + 1}} {c₂ : 𝒴₂ ⥤ 𝒳₂}
  {R₁ : InducedReadings (i := i) hG hM (P₁' ⋙ PlainOperator.toHecke)}
  {R₂ : InducedReadings (i := i) hG hM (P₂' ⋙ PlainOperator.toHecke)}
  {z₁ : ColoursAlone P₁ P₁' c₁} {z₂ : ColoursAlone P₂ P₂' c₂} {n s : ℕ} (e : Fin (n + 1) → Fin s)
  {K₁ hK₁ N₁ U₁} {w₁ : ColourBeside P₁ P₁' c₁ ⟨⟨wholeObj n, s⟩, K₁, hK₁⟩ N₁ U₁}
  {K₂ hK₂ N₂ U₂} {w₂ : ColourBeside P₂ P₂' c₂ ⟨⟨wholeObj n, s⟩, K₂, hK₂⟩ N₂ U₂}
  {κ : Comparison R₁ R₂ moduleOutputs (z₁.alone.obj ⟨⟨wholeObj n, s⟩, K₁, hK₁⟩)
    (z₂.alone.obj ⟨⟨wholeObj n, s⟩, K₂, hK₂⟩)}
  {d : Comparison R₁ R₂ moduleOutputs N₁ N₂} {b : Comparison R₁ R₂ moduleOutputs U₁ U₂}

/-- **Comparisons of colours beside modules** are isomorphisms on a part of the chains where those
of the colours are, if those of the modules are isomorphisms. -/
theorem isIso_restrict_of_colourBeside (r₁ : w₁.IsRead R₁ z₁) (r₂ : w₂.IsRead R₂ z₂)
    (hR₁ : R₁.KeepsSelections) (hR₂ : R₂.KeepsSelections)
    (hκ : b.Commutes κ (w₁.toColour z₁) (w₂.toColour z₂))
    (hd : b.Commutes d w₁.toModule w₂.toModule)
    (hd' : ∀ h h', IsIso (d.app (ρ := Operation.identity _
      (ModuleOperation.modulePosition (HeckeActionOperad.moduleObject.{u + 1} s))) rfl
        (RootTuple.output _) h h')) {T : ClassicalPrestack k}
    {j : T.toBasedCategory ⥤ᵇ (_root_.MainEquivalence.imagedPairs i hG hM
      (mapOperation (colourAction.{u + 1} n e))).toBasedCategory}
    (hκ' : ∀ h h', IsIso ((restrictImaged j).map
      (κ.app (ρ := (mapOperation (colourAction.{u + 1} n e)).toOperationObj) rfl
        (RootTuple.single (toColourPart.{u} e)) h h'))) (h h') :
    IsIso ((restrictImaged j).map
      (b.app (ρ := (mapOperation (colourAction.{u + 1} n e)).toOperationObj) rfl
        (RootTuple.inputs _) h h')) := by
  let ρ : HeckeOperation.{u} := (mapOperation (colourAction.{u + 1} n e)).toOperationObj
  have i₁ := w₁.isStronglyCocartesian_toModule
  have i₂ := w₂.isStronglyCocartesian_toModule
  have hN₁ := congrArg PlainOperator.toHecke.obj (IsHomLift.codomain_eq
    P₁' (PlainOperator.toModule ⟨wholeObj n, s⟩) w₁.toModule)
  have hN₂ := congrArg PlainOperator.toHecke.obj (IsHomLift.codomain_eq
    P₂' (PlainOperator.toModule ⟨wholeObj n, s⟩) w₂.toModule)
  have hz₁ := congrArg PlainOperator.toHecke.obj (z₁.obj_eq ⟨⟨wholeObj n, s⟩, K₁, hK₁⟩)
  have hz₂ := congrArg PlainOperator.toHecke.obj (z₂.obj_eq ⟨⟨wholeObj n, s⟩, K₂, hK₂⟩)
  refine ReadsPair.isIso_restrict (Z := moduleOutputs) hR₁ hR₂ (ρ := ρ) rfl
    (Y := RootTuple.inputs ρ) r₁ r₂ hκ hd (positionMap_toModule ⟨wholeObj n, s⟩) rfl rfl rfl
      (isEquivalence_pullImaged_toFirst i hG hM _ (fun _ => rfl) Function.bijective_id _)
        (hd' hN₁ hN₂) (h₁' := hz₁) (h₂' := hz₂) (fun l hl => ?_) _ _
  have key : ∀ {a} (u : ρ ⟶ Operation.identity ρ.src a), a = colourPosition.{u} n s →
      u.pre = 𝟙 _ → u.post = ρ.hom → IsIso ((restrictImaged j).map
        (κ.app (ρ := ρ) rfl (RootTuple.single u) hz₁ hz₂)) := by
    rintro _ u rfl h₁ h₂
    obtain rfl : u = toColourPart.{u} e := Operation.Hom.ext h₁ h₂
    exact hκ' _ _
  exact key _ ((eq_colourPosition_or.{u} _).resolve_right hl) rfl rfl

end Readings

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

variable {z₁ : RepresentationsAlone hχ' S₁} {z₂ : RepresentationsAlone hχ S₂}
  {K₁ hK₁ N₁ U₁} (w₁ : ColourBeside _ _ _ ⟨⟨wholeObj n, s⟩, K₁, hK₁⟩ N₁ U₁)
  {K₂ hK₂ N₂ U₂} (w₂ : ColourBeside _ _ _ ⟨⟨wholeObj n, s⟩, K₂, hK₂⟩ N₂ U₂)
  {κ : Comparison (sourceSatakeReadings i hS₁ hG hM hL₁ hA₁)
    (inducedSatakeReadings i hS₂ hG hM hL₂ hA₂) moduleOutputs
      (z₁.alone.obj ⟨⟨wholeObj n, s⟩, K₁, hK₁⟩) (z₂.alone.obj ⟨⟨wholeObj n, s⟩, K₂, hK₂⟩)}
  {d : Comparison (sourceSatakeReadings i hS₁ hG hM hL₁ hA₁)
    (inducedSatakeReadings i hS₂ hG hM hL₂ hA₂) moduleOutputs N₁ N₂}
  {b : Comparison (sourceSatakeReadings i hS₁ hG hM hL₁ hA₁)
    (inducedSatakeReadings i hS₂ hG hM hL₂ hA₂) moduleOutputs U₁ U₂}
  (hκ : b.Commutes κ (w₁.toColour z₁) (w₂.toColour z₂))
  (hd : b.Commutes d w₁.toModule w₂.toModule)
  -- the comparison of the modules is an isomorphism
  (hd' : ∀ h h', IsIso (d.app (ρ := Operation.identity _
    (ModuleOperation.modulePosition (HeckeActionOperad.moduleObject.{u + 1} s))) rfl
      (RootTuple.output _) h h'))

variable {κ₁ : HomotopyCategory.mk T₁ ≅ K₁}
  (hκ₁ : (indexFunctor (representationFamily.proj X BM)).IsHomLift (𝟙 (wholeObj n)) κ₁.hom)
  {m₁ : (labelledModules hS₁ hM s).obj (hoObj M₁) ≅ N₁}
  (hm₁ : (indexFunctor (plainProj (satakeFamily.proj hχ' S₁))).IsHomLift
    (𝟙 (PlainOperator.moduleObject s)) m₁.hom) {V₁} {f₁ : U₁ ⟶ V₁}
  (hf₁ : (indexFunctor (plainProj (satakeFamily.proj hχ' S₁))).IsStronglyCocartesian
    (actAt.{u} e id) f₁)
  {κ₂ : HomotopyCategory.mk T₂ ≅ K₂}
  (hκ₂ : (indexFunctor (representationFamily.proj X BG)).IsHomLift (𝟙 (wholeObj n)) κ₂.hom)
  {m₂ : (labelledModules hS₂ hG s).obj (hoObj M₂) ≅ N₂}
  (hm₂ : (indexFunctor (plainProj (satakeFamily.proj hχ S₂))).IsHomLift
    (𝟙 (PlainOperator.moduleObject s)) m₂.hom) {V₂} {f₂ : U₂ ⟶ V₂}
  (hf₂ : (indexFunctor (plainProj (satakeFamily.proj hχ S₂))).IsStronglyCocartesian
    (actAt.{u} e id) f₂)

include hφ hW hH₁ hH₂ hT₁ hT₂ hκ hd hd' hκ₁ hm₁ hf₁ hκ₂ hm₂ hf₂ in
/-- **Comparisons of values are isomorphisms over an open part** if those of the representations are
isomorphisms at the chains that lose a given degree, and those of the crystals are isomorphisms. -/
theorem isIso_restrict_satakeValue
    {δ : Comparison (sourceSatakeReadings i hS₁ hG hM hL₁ hA₁)
      (inducedSatakeReadings i hS₂ hG hM hL₂ hA₂) moduleOutputs V₁ V₂}
    (hδ : b.Commutes δ f₁ f₂)
    -- the comparison of the colours is an isomorphism at the chains that lose the degree
    (hκ' : ∀ h h', IsIso ((restrictImaged (losingPairsι i hG hM hO e W w)).map
      (κ.app (ρ := (mapOperation (colourAction.{u + 1} n e)).toOperationObj) rfl
        (RootTuple.single (toColourPart.{u} e)) h h')))
    (hoff₁ : ∀ c : (labelsActionFibre L e).obj, ¬ losesDegree L e W w c →
      IsField ((labelsActionFibre L e).p.obj c) →
        VanishesAt (sheafClass (labelsChainSheaf hM e hv₁)) c ∨
          VanishesAt (sheafClass (tupleCrystal (k := k) M₁)) ((labelsFirst L e).obj c))
    (hoff₂ : ∀ c ∈ pointsOff ((losesDegreeι L e W w).comp (twistedLifts i _)),
      IsField ((curveLifts i (toLastPart _)).p.obj c) → O (lastLift c) →
        VanishesAt (sheafClass (labelsChainSheaf hG e hv₂)) c.fst ∨
          VanishesAt (sheafClass (tupleCrystal (k := k) M₂)) ((labelsFirst L₂ e).obj c.fst))
    (h h') :
    IsIso ((restrictImaged (bundlesOver i hG hM (mapOperation (colourAction.{u + 1} n e)) hO)).map
      (δ.app (ρ := Operation.identity _
        (ModuleOperation.modulePosition (HeckeActionOperad.moduleObject.{u + 1} s))) rfl
          (RootTuple.output _) h h')) := by
  let ρ : HeckeOperation.{u} := (mapOperation (colourAction.{u + 1} n e)).toOperationObj
  refine Comparison.isIso_restrict_of_readsUniversallyOn (Z := moduleOutputs) (ρ := ρ)
    (j := losingPairsι i hG hM hO e W w) (t := bundlesOver i hG hM _ hO)
    (r := losingPairsLast i hG hM hO e W w) rfl hδ
    (readsUniversallyOn_sourceSatakeReadings i hH₁ hS₁ hG hM hL₁ hA₁ e hW w hO hT₁ w₁ hκ₁ hm₁ hf₁
      hoff₁) (readsUniversallyOn_inducedSatakeReadings i hφ hH₁ hH₂ hS₂ hG hM hL₂ hA₂ e hW w hO hT₂
        w₂ hκ₂ hm₂ hf₂ hoff₂) rfl rfl ?_ (fun _ _ => isIso_restrict_of_colourBeside e
          (isRead_sourceSatakeReadings i hG hM hL₁ hA₁ hS₁ hH₁ w₁)
          (isRead_inducedSatakeReadings i hG hM hL₂ hA₂ hS₂ hH₂ w₂)
          (keepsSelections_sourceSatakeReadings i hS₁ hG hM hL₁ hA₁)
          (keepsSelections_inducedSatakeReadings i hS₂ hG hM hL₂ hA₂) hκ hd hd' hκ' _ _) h h'
  have := hf₁.toIsHomLift
  exact (congrArg (fun g => Functor.IsHomLift _ g f₁) toHecke_map_actAt.{u}).mp
    (isHomLift_map_comp _ PlainOperator.toHecke (actAt.{u} e id) f₁)

end SatakeTheory.MainEquivalence

end
