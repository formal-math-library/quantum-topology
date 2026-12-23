import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ComparedActions
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.LosingColours
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.RelabelledValues
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.SatakeColours
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.ColourVertices

/-!
# Comparisons of the values of sheaves over an open part

Sheaves on the classifying stacks of dual groups act on half-twisted crystals on bundles, for a
group `G` and a Levi subgroup `M`.  Let the sheaves be compared, by an isomorphism on the chains
that lose a given degree, and the crystals, by an isomorphism.  Then the comparison of the values is
an isomorphism over an open part of the bundles of `M` if the other chains do not count there.

## Main results

* `SatakeTheory.MainEquivalence.isIso_restrict_sheafValue`: one sheaf.
* `SatakeTheory.MainEquivalence.isIso_restrict_comparesAt`: values of a functor of sheaves.
-/

universe u

noncomputable section

open CategoryTheory InfinityCat DerivedGeometry AlgebraicGeometry ClassicalLanglands HopfAlgebra
  LanglandsStatement LanglandsSpectral SSet Simplicial SatakeTheory.CoarseFunctor
  SatakeTheory.ModuleFibre SatakeTheory.Tori _root_.MainEquivalence
open DerivedGeometry.Prestack (sheafClass)
open InfinityCat.SegalFibration (mapHo)
open LanglandsTheory.RanTuples (Labels wholeObj)
open SSet.Truncated (HomotopyCategory)

namespace SatakeTheory.MainEquivalence

attribute [local instance] quasicategory_dgAlgebra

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
  {W : FDComod.{u, u} k H₁}
  (hW : Module.finrank k W = 1) {w : ℤ} {O : ObjectProperty (bunStack X (hopfGroup k H₁)).obj}
  (hO : (bunStack X (hopfGroup k H₁)).IsOpenPart O)
  {z₁ : RepresentationsAlone hχ' S₁} {z₂ : RepresentationsAlone hχ S₂}

section Sheaves

variable {Q : NewLabels.{u + 1} 0} {D₁ : sheafColours (spreadPrestack X BM (Labels.{u} Q.card))}
  {D₂ : sheafColours (spreadPrestack X BG (Labels.{u} Q.card))} {K₁ K₂}
  (e₁ : ((representationColours X BM).colour Q).obj D₁ = K₁)
  (e₂ : ((representationColours X BG).colour Q).obj D₂ = K₂)
  {κ : ColourComparison (z₁.readings (sourceSatakeReadings i hS₁ hG hM hL₁ hA₁))
    (z₂.readings (inducedSatakeReadings i hS₂ hG hM hL₂ hA₂)) K₁ K₂}
  (hκ : κ.IsIsoLosing hG hM W w)
  -- the modules
  {r s : ℕ} (e : Fin (Q.card + 1) → Fin s) {l : Fin r → Fin s}
  {M₁ : HoHalfTwistedProd L (pointsStack X (ULift.{u} (Fin r)))}
  {M₂ : HoHalfTwistedProd L₂ (pointsStack X (ULift.{u} (Fin r)))}
  {d : Comparison (sourceSatakeReadings i hS₁ hG hM hL₁ hA₁)
    (inducedSatakeReadings i hS₂ hG hM hL₂ hA₂) moduleOutputs
      ((labelledModules hS₁ hM r).obj M₁) ((labelledModules hS₂ hG r).obj M₂)}
  (hd' : ∀ h h', IsIso (d.app (ρ := Operation.identity _
    (ModuleOperation.modulePosition (HeckeActionOperad.moduleObject.{u + 1} r))) rfl
      (RootTuple.output _) h h'))
  -- the values
  {U₁ V₁ hK₁} (w₁ : ColourBeside (indexFunctor (representationFamily.proj X BM))
    (indexFunctor (plainProj (satakeFamily.proj hχ' S₁)))
    (mapHo (Limits.pullback.fst _ _ ≫
      Limits.pullback.snd (globalAutomorphicFamily.keepColours χ' hχ') S₁))
    ⟨⟨wholeObj Q.card, r⟩, K₁, hK₁⟩ ((labelledModules hS₁ hM r).obj M₁) U₁)
  {U₂ V₂ hK₂} (w₂ : ColourBeside (indexFunctor (representationFamily.proj X BG))
    (indexFunctor (plainProj (satakeFamily.proj hχ S₂)))
    (mapHo (Limits.pullback.fst _ _ ≫
      Limits.pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S₂))
    ⟨⟨wholeObj Q.card, r⟩, K₂, hK₂⟩ ((labelledModules hS₂ hG r).obj M₂) U₂)
  {b : Comparison (sourceSatakeReadings i hS₁ hG hM hL₁ hA₁)
    (inducedSatakeReadings i hS₂ hG hM hL₂ hA₂) moduleOutputs U₁ U₂}
  (hb : b.Commutes (κ.alone hK₁ hK₂) (w₁.toColour z₁) (w₂.toColour z₂))
  (hd : b.Commutes d w₁.toModule w₂.toModule) {f₁ : U₁ ⟶ V₁}
  (hf₁ : (indexFunctor (plainProj (satakeFamily.proj hχ' S₁))).IsStronglyCocartesian
    (actAt.{u} e l) f₁) {f₂ : U₂ ⟶ V₂}
  (hf₂ : (indexFunctor (plainProj (satakeFamily.proj hχ S₂))).IsStronglyCocartesian
    (actAt.{u} e l) f₂)

include hφ hW hH₁ hH₂ e₁ e₂ hκ hd' hb hd hf₁ hf₂ in
/-- **Comparisons of the values of sheaves** are isomorphisms over an open part. -/
theorem isIso_restrict_sheafValue
    {δ : Comparison (sourceSatakeReadings i hS₁ hG hM hL₁ hA₁)
      (inducedSatakeReadings i hS₂ hG hM hL₂ hA₂) moduleOutputs V₁ V₂}
    (hδ : b.Commutes δ f₁ f₂)
    (hoff₁ : ∀ {f}, IsActionKernelClass S₁ hM e (toSkeleton D₁) f →
      ∀ {c : (labelsActionFibre L e).obj}, IsField ((labelsActionFibre L e).p.obj c) →
        ¬ VanishesAt f c → losesDegree L e W w c)
    (hoff₂ : ∀ {f}, IsActionKernelClass S₂ hG e (toSkeleton D₂) f →
      ∀ {T : (halfTwistedProd L₂ (pointsStack X (ULift.{u} (Fin s))) : SSet.{u + 1}) _⦋0⦌},
        hoObj T = (StableHomotopy.map (isStableCategory_halfTwistedProd L₂ _)
          (isStableCategory_halfTwistedProd L₂ _) (labelPullback L₂ l)).obj M₂ →
          ∀ c ∈ pointsOff ((losesDegreeι L e W w).comp (twistedLifts i _)),
            IsField ((curveLifts i (toLastPart _)).p.obj c) → O (lastLift c) → VanishesAt f c.fst ∨
              VanishesAt (sheafClass (tupleCrystal (k := k) T)) ((labelsFirst L₂ e).obj c.fst))
    (h h') :
    IsIso ((restrictImaged (bundlesOver i hG hM (mapOperation (colourAction.{u + 1} Q.card e))
      hO)).map (δ.app (ρ := Operation.identity _
        (ModuleOperation.modulePosition (HeckeActionOperad.moduleObject.{u + 1} s))) rfl
          (RootTuple.output _) h h')) := by
  subst e₁ e₂
  obtain ⟨M₁, rfl⟩ := HomotopyCategory.mk_surjective M₁
  obtain ⟨M₂, rfl⟩ := HomotopyCategory.mk_surjective M₂
  obtain ⟨T₁, v₁, hv₁, κ₁, hT₁, hκ₁, h₁⟩ := exists_colourVertex hS₁.choose hM Q D₁
  obtain ⟨T₂, v₂, hv₂, κ₂, hT₂, hκ₂, h₂⟩ := exists_colourVertex hS₂.choose hG Q D₂
  have hR₁ := ColourReadings.isRead_sourceSatakeReadings i hS₁ hG hM hL₁ hA₁ hH₁ z₁
  have hR₂ := ColourReadings.isRead_inducedSatakeReadings i hS₂ hG hM hL₂ hA₂ hH₂ z₂
  refine isIso_restrict_relabelledValue i hφ hH₁ hH₂ hS₁ hS₂ hG hM hL₁ hL₂ hA₁ hA₂ e hW w hO hT₁ hT₂
    hK₁ hK₂ w₁ w₂ hb hd hd' hκ₁ (m₁ := Iso.refl _) (isHomLift_labelledModules hS₁ hM (𝟙 _)) hf₁ hκ₂
    (m₂ := Iso.refl _) (isHomLift_labelledModules hS₂ hG (𝟙 _)) hf₂ hδ
    (fun _ _ => hκ.isIso_losingPairs hG hM hR₁ hR₂ e hO hK₁ hK₂) (fun c hc hc' => Or.inl ?_)
    (hoff₂ (h₂ e) rfl) h h'
  exact by_contra fun h => hc (hoff₁ (h₁ e) hc' h)

end Sheaves

section Functors

variable {𝒲 𝒞₁ 𝒞₂ : Type*} [Category* 𝒲] [Category* 𝒞₁] [Category* 𝒞₂]
  {G : 𝒲 ⥤ NewLabels.{u + 1} 1} {F₁ F₂}
  {N₁ : 𝒞₁ ⥤ HoHalfTwistedProd L (pointsStack X (ULift.{u} (Fin 1)))}
  {N₂ : 𝒞₂ ⥤ HoHalfTwistedProd L₂ (pointsStack X (ULift.{u} (Fin 1)))} {Y₁ Y₂}
  {v₁ : ColourValues (indexFunctor (representationFamily.proj X BM))
    (indexFunctor (plainProj (satakeFamily.proj hχ' S₁)))
    (mapHo (Limits.pullback.fst _ _ ≫
      Limits.pullback.snd (globalAutomorphicFamily.keepColours χ' hχ') S₁))
    (Functor.whiskerLeft (CategoryTheory.Prod.fst 𝒲 𝒞₁)
      (Functor.whiskerLeft G (NewLabels.actMarked 1))) (CategoryTheory.Prod.fst _ _ ⋙ F₁)
    (CategoryTheory.Prod.snd _ _ ⋙ N₁ ⋙ labelledModules hS₁ hM 1) Y₁}
  {v₂ : ColourValues (indexFunctor (representationFamily.proj X BG))
    (indexFunctor (plainProj (satakeFamily.proj hχ S₂)))
    (mapHo (Limits.pullback.fst _ _ ≫
      Limits.pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S₂))
    (Functor.whiskerLeft (CategoryTheory.Prod.fst 𝒲 𝒞₂)
      (Functor.whiskerLeft G (NewLabels.actMarked 1))) (CategoryTheory.Prod.fst _ _ ⋙ F₂)
    (CategoryTheory.Prod.snd _ _ ⋙ N₂ ⋙ labelledModules hS₂ hG 1) Y₂}

include hφ hW hH₁ hH₂ in
/-- **Comparisons of the values of colours** are isomorphisms over an open part. -/
theorem isIso_restrict_comparesAt {a : 𝒲}
    {D₁ : sheafColours (spreadPrestack X BM (Labels.{u} (G.obj a).card))}
    {D₂ : sheafColours (spreadPrestack X BG (Labels.{u} (G.obj a).card))}
    (e₁ : ((representationColours X BM).colour ((NewLabels.forgetMarks 1).obj (G.obj a))).obj D₁ =
      F₁.obj a)
    (e₂ : ((representationColours X BG).colour ((NewLabels.forgetMarks 1).obj (G.obj a))).obj D₂ =
      F₂.obj a)
    {κ : ColourComparison (z₁.readings (sourceSatakeReadings i hS₁ hG hM hL₁ hA₁))
      (z₂.readings (inducedSatakeReadings i hS₂ hG hM hL₂ hA₂)) (F₁.obj a) (F₂.obj a)}
    (hκ : κ.IsIsoLosing hG hM W w) {S : 𝒞₁} {T : 𝒞₂}
    {d : Comparison (sourceSatakeReadings i hS₁ hG hM hL₁ hA₁)
      (inducedSatakeReadings i hS₂ hG hM hL₂ hA₂) moduleOutputs
        ((N₁ ⋙ labelledModules hS₁ hM 1).obj S) ((N₂ ⋙ labelledModules hS₂ hG 1).obj T)}
    (hd : ∀ h h', IsIso (d.app (ρ := Operation.identity _
      (ModuleOperation.modulePosition (HeckeActionOperad.moduleObject.{u + 1} 1))) rfl
        (RootTuple.output _) h h')) {h₁ h₂}
    {δ : Comparison (sourceSatakeReadings i hS₁ hG hM hL₁ hA₁)
      (inducedSatakeReadings i hS₂ hG hM hL₂ hA₂) moduleOutputs (Y₁.obj (a, S)) (Y₂.obj (a, T))}
    (hδ : v₁.ComparesAt v₂ a S T (κ.alone h₁ h₂) d δ)
    (hoff₁ : ∀ {f}, IsActionKernelClass S₁ hM id (toSkeleton D₁) f →
      ∀ {c : (labelsActionFibre L id).obj}, IsField ((labelsActionFibre L id).p.obj c) →
        ¬ VanishesAt f c → losesDegree L id W w c)
    (hoff₂ : ∀ {f}, IsActionKernelClass S₂ hG id (toSkeleton D₂) f →
      ∀ {M : (halfTwistedProd L₂ (pointsStack X (ULift.{u} (Fin ((G.obj a).card + 1)))) :
        SSet.{u + 1}) _⦋0⦌},
        hoObj M = (StableHomotopy.map (isStableCategory_halfTwistedProd L₂ _)
          (isStableCategory_halfTwistedProd L₂ _) (labelPullback L₂ (G.obj a).label)).obj
            (N₂.obj T) →
          ∀ c ∈ pointsOff ((losesDegreeι L id W w).comp (twistedLifts i _)),
            IsField ((curveLifts i (toLastPart _)).p.obj c) → O (lastLift c) → VanishesAt f c.fst ∨
              VanishesAt (sheafClass (tupleCrystal (k := k) M)) ((labelsFirst L₂ id).obj c.fst))
    {n : ℕ} (hn : (G.obj a).card = n) (h h') :
    IsIso ((restrictImaged (bundlesOver i hG hM (mapOperation (colourAction.{u + 1} n id)) hO)).map
      (δ.app (ρ := Operation.identity _
        (ModuleOperation.modulePosition (HeckeActionOperad.moduleObject.{u + 1} (n + 1)))) rfl
          (RootTuple.output _) h h')) := by
  subst hn
  obtain ⟨b, hb, hb', hb''⟩ := hδ
  exact isIso_restrict_sheafValue i hφ hH₁ hH₂ hS₁ hS₂ hG hM hL₁ hL₂ hA₁ hA₂ hW hO e₁ e₂ @hκ id hd
    ((v₁.restrict ((𝟭 _).prod (CategoryTheory.Prod.fst 𝒞₁ 𝒞₂))).beside (a, S, T))
    ((v₂.restrict ((𝟭 _).prod (CategoryTheory.Prod.snd 𝒞₁ 𝒞₂))).beside (a, S, T)) hb hb'
    (v₁.isStronglyCocartesian_act (a, S)) (v₂.isStronglyCocartesian_act (a, T)) hb'' hoff₁
    hoff₂ h h'

end Functors

end SatakeTheory.MainEquivalence

end
