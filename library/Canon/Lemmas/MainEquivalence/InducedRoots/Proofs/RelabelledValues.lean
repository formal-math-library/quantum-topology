import Canon.Lemmas.MainEquivalence.Exchange.Proofs.RelabelledColours
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ActionsAfterMaps
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.ComparedActions

/-!
# Comparisons of values on modules whose labels change

Representations of the dual groups of `M` and of `G` act on half-twisted crystals on bundles with
points, at labels to which those of the crystals go.  The comparison of the values is an isomorphism
over an open part of the bundles of `M`, under the same conditions as for actions at the labels of
the crystals.

## Main results

* `SatakeTheory.MainEquivalence.ComparesValues.exists_relabel`: comparisons after a change of labels.
* `SatakeTheory.MainEquivalence.isIso_output_of_relabel`: comparisons of modules.
* `SatakeTheory.MainEquivalence.isIso_restrict_relabelledValue`: comparisons of values.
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

section Crystals

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))

include hL hA in
/-- Changes of the labels of modules that are crystals. -/
theorem exists_isStronglyCocartesian_of_iso {s t : ℕ} {l : Fin s → Fin t}
    {f : PlainOperator.moduleObject.{u + 1} s ⟶ PlainOperator.moduleObject t}
    (hf : f = relabelModule ⟨FinPtd.of 0, Fin.elim0⟩ l)
    {M : (halfTwistedProd L (pointsStack X (ULift.{u} (Fin s))) : SSet.{u + 1}) _⦋0⦌} {N}
    {m : (labelledModules hS hG s).obj (hoObj M) ≅ N}
    (hm : (indexFunctor (plainProj (satakeFamily.proj hχ S))).IsHomLift
      (𝟙 (PlainOperator.moduleObject s)) m.hom) :
    ∃ a : N ⟶ (labelledModules hS hG t).obj (hoObj ((labelPullback L l).app _ M)),
      (indexFunctor (plainProj (satakeFamily.proj hχ S))).IsStronglyCocartesian f a := by
  obtain ⟨a, ha⟩ := exists_isStronglyCocartesian_labelPullback hS hG hL hA (f := f) (l := l)
    (hf ▸ rfl) (hoObj M)
  have h := IsHomLift.lift_id_inv (indexFunctor (plainProj (satakeFamily.proj hχ S)))
    (PlainOperator.moduleObject.{u + 1} s) m
  exact ⟨m.inv ≫ a, ha.comp_left_id (@Functor.IsStronglyCocartesian.of_iso _ _ _ _ _ _ _ _ _
    (𝟙 (PlainOperator.moduleObject.{u + 1} s)) m.symm h)⟩

end Crystals

section Abstract

variable {k : Type u} [CommRing k] {Q : Type (u + 1)} [Category.{u} Q]
  {q : Q ⥤ Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
    (f : q.obj a ⟶ d), ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {𝒳₁ 𝒴₁ 𝒳₂ 𝒴₂ : Type*} [Category* 𝒳₁] [Category* 𝒴₁] [Category* 𝒳₂] [Category* 𝒴₂]
  {P₁ : 𝒳₁ ⥤ FactorisationOperad.{u + 1}} {P₁' : 𝒴₁ ⥤ PlainOperator.{u + 1}} {c₁ : 𝒴₁ ⥤ 𝒳₁}
  {P₂ : 𝒳₂ ⥤ FactorisationOperad.{u + 1}} {P₂' : 𝒴₂ ⥤ PlainOperator.{u + 1}} {c₂ : 𝒴₂ ⥤ 𝒳₂}
  {R₁ : ImagedReadings hlift hfac (P₁' ⋙ PlainOperator.toHecke)}
  {R₂ : ImagedReadings hlift hfac (P₂' ⋙ PlainOperator.toHecke)}
  {z₁ : ColoursAlone P₁ P₁' c₁} {z₂ : ColoursAlone P₂ P₂' c₂}
  {𝒯 : ObjectProperty PlainOperator.{u + 1}} {n r s : ℕ} {e : Fin (n + 1) → Fin s}
  {l : Fin r → Fin s} {K₁ : 𝒳₁} {K₂ : 𝒳₂} {hK₁ : P₁.obj K₁ = wholeObj.{u} n}
  {hK₂ : P₂.obj K₂ = wholeObj.{u} n} {N₁ N₁' U₁ V₁ : 𝒴₁} {N₂ N₂' U₂ V₂ : 𝒴₂}

/-- **Comparisons of values on modules whose labels change** are those on the modules with the
labels of the values. -/
theorem ComparesValues.exists_relabel (H : ComparesValues R₁ R₂ moduleOutputs z₁ z₂ 𝒯)
    (hc₁ : IsColouring P₁ P₁' c₁) (hc₂ : IsColouring P₂ P₂' c₂)
    (hs : 𝒯 (PlainOperator.moduleObject s))
    (w₁ : ColourBeside P₁ P₁' c₁ ⟨⟨wholeObj n, r⟩, K₁, hK₁⟩ N₁ U₁)
    (w₂ : ColourBeside P₂ P₂' c₂ ⟨⟨wholeObj n, r⟩, K₂, hK₂⟩ N₂ U₂)
    {f : PlainOperator.moduleObject.{u + 1} r ⟶ PlainOperator.moduleObject s}
    (hf : f = relabelModule ⟨FinPtd.of 0, Fin.elim0⟩ l) {m₁ : N₁ ⟶ N₁'}
    (hm₁ : P₁'.IsStronglyCocartesian f m₁) {m₂ : N₂ ⟶ N₂'} (hm₂ : P₂'.IsStronglyCocartesian f m₂)
    {φ₁ : U₁ ⟶ V₁} (hφ₁ : P₁'.IsStronglyCocartesian (actAt.{u} e l) φ₁) {φ₂ : U₂ ⟶ V₂}
    (hφ₂ : P₂'.IsStronglyCocartesian (actAt.{u} e l) φ₂)
    {κ : ColourComparison (z₁.readings R₁) (z₂.readings R₂) K₁ K₂}
    {d : Comparison R₁ R₂ moduleOutputs N₁ N₂} {d' : Comparison R₁ R₂ moduleOutputs N₁' N₂'}
    (hd : d.Commutes d' m₁ m₂) {b : Comparison R₁ R₂ moduleOutputs U₁ U₂}
    (hb : b.Commutes (κ.alone hK₁ hK₂) (w₁.toColour z₁) (w₂.toColour z₂))
    (hb' : b.Commutes d w₁.toModule w₂.toModule) {δ : Comparison R₁ R₂ moduleOutputs V₁ V₂}
    (hδ : b.Commutes δ φ₁ φ₂) :
    ∃ (W₁ : 𝒴₁) (w₁' : ColourBeside P₁ P₁' c₁ ⟨⟨wholeObj n, s⟩, K₁, hK₁⟩ N₁' W₁) (f₁ : W₁ ⟶ V₁)
      (W₂ : 𝒴₂) (w₂' : ColourBeside P₂ P₂' c₂ ⟨⟨wholeObj n, s⟩, K₂, hK₂⟩ N₂' W₂) (f₂ : W₂ ⟶ V₂)
      (b' : Comparison R₁ R₂ moduleOutputs W₁ W₂), P₁'.IsStronglyCocartesian (actAt.{u} e id) f₁ ∧
        P₂'.IsStronglyCocartesian (actAt.{u} e id) f₂ ∧
          b'.Commutes (κ.alone hK₁ hK₂) (w₁'.toColour z₁) (w₂'.toColour z₂) ∧
            b'.Commutes d' w₁'.toModule w₂'.toModule ∧ b'.Commutes δ f₁ f₂ := by
  let g : (⟨wholeObj.{u} n, r⟩ : PlainOperator) ⟶ ⟨wholeObj n, s⟩ := relabelModule _ l
  have hg : g ≫ PlainOperator.toModule ⟨wholeObj.{u} n, s⟩ =
      PlainOperator.toModule ⟨wholeObj.{u} n, r⟩ ≫ f :=
    hf ▸ relabelModule_comp_forgetColours (wholeObj.{u} n) l
  have hg' : g ≫ actAt e id = actAt e l := congrArg (relabelModule (wholeObj.{u} n) l ≫ ·)
    ((congrArg (· ≫ colourAction n e) (relabelModule_id (wholeObj.{u} n) s)).trans
      (Category.id_comp _))
  have h₁ : P₁.IsStronglyCocartesian (PlainOperator.colours.map g) (𝟙 K₁) :=
    @Functor.IsStronglyCocartesian.of_iso _ _ _ _ _ _ _ _ _ (𝟙 (wholeObj.{u} n)) (Iso.refl K₁)
      (IsHomLift.id hK₁)
  have h₂ : P₂.IsStronglyCocartesian (PlainOperator.colours.map g) (𝟙 K₂) :=
    @Functor.IsStronglyCocartesian.of_iso _ _ _ _ _ _ _ _ _ (𝟙 (wholeObj.{u} n)) (Iso.refl K₂)
      (IsHomLift.id hK₂)
  exact H.exists_comp_eq hc₁ hc₂ hs w₁ w₂ hg h₁ h₂ hm₁ hm₂ (hg' ▸ hφ₁) (hg' ▸ hφ₂)
    (ColourComparison.Commutes.alone (ν := κ) κ.commutes g hK₁ hK₂ hK₁ hK₂ h₁.toIsHomLift
      h₂.toIsHomLift) hd hb hb' hδ

end Abstract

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

include hH₁ hH₂ in
/-- **Comparisons of modules remain isomorphisms** if the labels of the modules change. -/
theorem isIso_output_of_relabel {r s : ℕ}
    {f : PlainOperator.moduleObject.{u + 1} r ⟶ PlainOperator.moduleObject s} {N₁ N₁'}
    {m₁ : N₁ ⟶ N₁'}
    (hm₁ : (indexFunctor (plainProj (satakeFamily.proj hχ' S₁))).IsStronglyCocartesian f m₁)
    {N₂ N₂'} {m₂ : N₂ ⟶ N₂'}
    (hm₂ : (indexFunctor (plainProj (satakeFamily.proj hχ S₂))).IsStronglyCocartesian f m₂)
    {d : Comparison (sourceSatakeReadings i hS₁ hG hM hL₁ hA₁)
      (inducedSatakeReadings i hS₂ hG hM hL₂ hA₂) moduleOutputs N₁ N₂}
    {d' : Comparison (sourceSatakeReadings i hS₁ hG hM hL₁ hA₁)
      (inducedSatakeReadings i hS₂ hG hM hL₂ hA₂) moduleOutputs N₁' N₂'}
    (hd : d.Commutes d' m₁ m₂)
    (h : ∀ h h', IsIso (d.app (ρ := Operation.identity _
      (ModuleOperation.modulePosition (HeckeActionOperad.moduleObject.{u + 1} r))) rfl
        (RootTuple.output _) h h')) (h₁ h₂) :
    IsIso (d'.app (ρ := Operation.identity _
      (ModuleOperation.modulePosition (HeckeActionOperad.moduleObject.{u + 1} s))) rfl
        (RootTuple.output _) h₁ h₂) := by
  let σ : HeckeOperation.{u} := (mapOperation (PlainOperator.toHecke.map f)).toOperationObj
  have hf : IsIdle (mapOperation (PlainOperator.toHecke.map f)) :=
    Set.eq_empty_of_forall_notMem fun a _ => Fin.elim0 a
  have l₁ := hm₁.toIsHomLift
  have l₂ := hm₂.toIsHomLift
  have hx₁ : PlainOperator.toHecke.obj _ = HeckeActionOperad.moduleObject.{u + 1} r :=
    congrArg PlainOperator.toHecke.obj (IsHomLift.domain_eq
      (indexFunctor (plainProj (satakeFamily.proj hχ' S₁))) f m₁)
  have hx₂ : PlainOperator.toHecke.obj _ = HeckeActionOperad.moduleObject.{u + 1} r :=
    congrArg PlainOperator.toHecke.obj (IsHomLift.domain_eq
      (indexFunctor (plainProj (satakeFamily.proj hχ S₂))) f m₂)
  refine Comparison.isIso_output_of_isStronglyCocartesian (Z := moduleOutputs) (σ := σ) rfl rfl ?_
    hd (hx₁ := hx₁) (hx₂ := hx₂) (l₁ := isHomLift_map_comp _ PlainOperator.toHecke f m₁)
      (l₂ := isHomLift_map_comp _ PlainOperator.toHecke f m₂) (isStronglyCocartesian_ofFamily hM _
        hA₁ hH₁ hf ((keepsLifts_satakeValues hχ' hS₁ hM hL₁ hA₁).isStronglyCocartesian hm₁) _ _ _)
          (isStronglyCocartesian_ofFamily hG _ hA₂ hH₂ hf ((keepsLifts_satakeValues hχ hS₂ hG hL₂
            hA₂).isStronglyCocartesian hm₂) _ _ _) ?_
  · exact isEquivalence_pullImaged_of_isNodeBijective hG hM (ρ := mapOperation _)
      (σ := mapOperation _) _
        (isNodeBijective_of_kept _ rfl (fun a => Fin.elim0 a) fun a => Fin.elim0 a)
  · have hs : {a | InfinityCat.positionMap HeckeActionOperad.toFinPtd σ.hom a = some σ.root} =
        {ModuleOperation.modulePosition σ.src} := Set.ext fun a => by
      obtain rfl := eq_modulePosition_moduleObject.{u} r a
      exact iff_of_true
        (ModuleOperation.positionsMap_modulePosition (PlainOperator.toHecke.map f)) rfl
    have hc : (RootTuple.inputs σ).tuple.part.card = 1 :=
      (congrArg (fun S => (PartTuple.ofSet (F := HeckeActionOperad.toFinPtd) σ.src S).part.card)
        hs).trans (PartTuple.card_ofSet_singleton _)
    have key {a} (u : σ ⟶ Operation.identity σ.src a) :
        IsIso (d.app (ρ := σ) rfl (RootTuple.single u) hx₁ hx₂) := by
      obtain rfl := eq_modulePosition_moduleObject.{u} r a
      exact (d.isIso_single_iff rfl rfl u hx₁ hx₂).2
        (@Functor.map_isIso _ _ _ _ _ _ _ _ (h hx₁ hx₂))
    exact d.isIso_app_of_single (keepsSelections_sourceSatakeReadings i hS₁ hG hM hL₁ hA₁)
      (keepsSelections_inducedSatakeReadings i hS₂ hG hM hL₂ hA₂) rfl hc (l := ⟨0, hc ▸ one_pos⟩)
        hx₁ hx₂ (key _)

variable {n r s : ℕ} (e : Fin (n + 1) → Fin s) {l : Fin r → Fin s} {W : FDComod.{u, u} k H₁}
  (hW : Module.finrank k W = 1) (w : ℤ) {O : ObjectProperty (bunStack X (hopfGroup k H₁)).obj}
  (hO : (bunStack X (hopfGroup k H₁)).IsOpenPart O)
  -- the colours
  {v₁ : partPoints (Limits.pullback.fst (automorphicPoints.toAlgebras k H₁ X) (toAnimated k) ≫
      automorphicPoints.toOperation k H₁ X) (LanglandsTheory.colourChain.{u} n) ⟶ moduleFamily k}
  {hv₁ : IsCorrespondenceSection
    (Limits.pullback.fst (automorphicPoints.toAlgebras k H₁ X) (toAnimated k) ≫
      automorphicPoints.toOperation k H₁ X)
    (Limits.pullback.snd (automorphicPoints.toAlgebras k H₁ X) (toAnimated k)) (moduleFamilyProj k)
    (LanglandsTheory.colourChain.{u} n) v₁}
  {v₂ : partPoints (Limits.pullback.fst (automorphicPoints.toAlgebras k H₂ X) (toAnimated k) ≫
      automorphicPoints.toOperation k H₂ X) (LanglandsTheory.colourChain.{u} n) ⟶ moduleFamily k}
  {hv₂ : IsCorrespondenceSection
    (Limits.pullback.fst (automorphicPoints.toAlgebras k H₂ X) (toAnimated k) ≫
      automorphicPoints.toOperation k H₂ X)
    (Limits.pullback.snd (automorphicPoints.toAlgebras k H₂ X) (toAnimated k)) (moduleFamilyProj k)
    (LanglandsTheory.colourChain.{u} n) v₂}
  {T₁ : (representationFamily X BM : SSet.{u + 1}) _⦋0⦌} (hT₁ : (S₁.app _ T₁).1 = ⟨_, v₁, hv₁⟩)
  {T₂ : (representationFamily X BG : SSet.{u + 1}) _⦋0⦌} (hT₂ : (S₂.app _ T₂).1 = ⟨_, v₂, hv₂⟩)
  {M₁ : (halfTwistedProd L (pointsStack X (ULift.{u} (Fin r))) : SSet.{u + 1}) _⦋0⦌}
  {M₂ : (halfTwistedProd L₂ (pointsStack X (ULift.{u} (Fin r))) : SSet.{u + 1}) _⦋0⦌}
  {z₁ : RepresentationsAlone hχ' S₁} {z₂ : RepresentationsAlone hχ S₂}
  {K₁ K₂} (hK₁ : (indexFunctor (representationFamily.proj X BM)).obj K₁ = wholeObj.{u} n)
  (hK₂ : (indexFunctor (representationFamily.proj X BG)).obj K₂ = wholeObj.{u} n)
  {N₁ U₁} (w₁ : ColourBeside _ _ _ ⟨⟨wholeObj n, r⟩, K₁, hK₁⟩ N₁ U₁)
  {N₂ U₂} (w₂ : ColourBeside _ _ _ ⟨⟨wholeObj n, r⟩, K₂, hK₂⟩ N₂ U₂)
  {κ : ColourComparison (z₁.readings (sourceSatakeReadings i hS₁ hG hM hL₁ hA₁))
    (z₂.readings (inducedSatakeReadings i hS₂ hG hM hL₂ hA₂)) K₁ K₂}
  {d : Comparison (sourceSatakeReadings i hS₁ hG hM hL₁ hA₁)
    (inducedSatakeReadings i hS₂ hG hM hL₂ hA₂) moduleOutputs N₁ N₂}
  {b : Comparison (sourceSatakeReadings i hS₁ hG hM hL₁ hA₁)
    (inducedSatakeReadings i hS₂ hG hM hL₂ hA₂) moduleOutputs U₁ U₂}
  (hκ : b.Commutes (κ.alone hK₁ hK₂) (w₁.toColour z₁) (w₂.toColour z₂))
  (hd : b.Commutes d w₁.toModule w₂.toModule)
  -- the comparison of the modules is an isomorphism
  (hd' : ∀ h h', IsIso (d.app (ρ := Operation.identity _
    (ModuleOperation.modulePosition (HeckeActionOperad.moduleObject.{u + 1} r))) rfl
      (RootTuple.output _) h h'))
  {κ₁ : HomotopyCategory.mk T₁ ≅ K₁}
  (hκ₁ : (indexFunctor (representationFamily.proj X BM)).IsHomLift (𝟙 (wholeObj n)) κ₁.hom)
  {m₁ : (labelledModules hS₁ hM r).obj (hoObj M₁) ≅ N₁}
  (hm₁ : (indexFunctor (plainProj (satakeFamily.proj hχ' S₁))).IsHomLift
    (𝟙 (PlainOperator.moduleObject r)) m₁.hom) {V₁} {f₁ : U₁ ⟶ V₁}
  (hf₁ : (indexFunctor (plainProj (satakeFamily.proj hχ' S₁))).IsStronglyCocartesian
    (actAt.{u} e l) f₁)
  {κ₂ : HomotopyCategory.mk T₂ ≅ K₂}
  (hκ₂ : (indexFunctor (representationFamily.proj X BG)).IsHomLift (𝟙 (wholeObj n)) κ₂.hom)
  {m₂ : (labelledModules hS₂ hG r).obj (hoObj M₂) ≅ N₂}
  (hm₂ : (indexFunctor (plainProj (satakeFamily.proj hχ S₂))).IsHomLift
    (𝟙 (PlainOperator.moduleObject r)) m₂.hom) {V₂} {f₂ : U₂ ⟶ V₂}
  (hf₂ : (indexFunctor (plainProj (satakeFamily.proj hχ S₂))).IsStronglyCocartesian
    (actAt.{u} e l) f₂)

include hφ hW hH₁ hH₂ hT₁ hT₂ hκ hd hd' hκ₁ hm₁ hf₁ hκ₂ hm₂ hf₂ in
/-- **Comparisons of values on modules whose labels change** are isomorphisms over an open part. -/
theorem isIso_restrict_relabelledValue
    {δ : Comparison (sourceSatakeReadings i hS₁ hG hM hL₁ hA₁)
      (inducedSatakeReadings i hS₂ hG hM hL₂ hA₂) moduleOutputs V₁ V₂}
    (hδ : b.Commutes δ f₁ f₂)
    -- the comparison of the colours is an isomorphism at the chains that lose the degree
    (hκ' : ∀ h h', IsIso ((restrictImaged (losingPairsι i hG hM hO e W w)).map
      ((κ.alone (X := ⟨wholeObj n, s⟩) hK₁ hK₂).app
        (ρ := (mapOperation (colourAction.{u + 1} n e)).toOperationObj) rfl
          (RootTuple.single (toColourPart.{u} e)) h h')))
    (hoff₁ : ∀ c : (labelsActionFibre L e).obj, ¬ losesDegree L e W w c →
      IsField ((labelsActionFibre L e).p.obj c) →
        VanishesAt (sheafClass (labelsChainSheaf hM e hv₁)) c ∨
          VanishesAt (sheafClass (tupleCrystal (k := k) ((labelPullback L l).app _ M₁)))
            ((labelsFirst L e).obj c))
    (hoff₂ : ∀ c ∈ pointsOff ((losesDegreeι L e W w).comp (twistedLifts i _)),
      IsField ((curveLifts i (toLastPart _)).p.obj c) → O (lastLift c) →
        VanishesAt (sheafClass (labelsChainSheaf hG e hv₂)) c.fst ∨
          VanishesAt (sheafClass (tupleCrystal (k := k) ((labelPullback L₂ l).app _ M₂)))
            ((labelsFirst L₂ e).obj c.fst))
    (h h') :
    IsIso ((restrictImaged (bundlesOver i hG hM (mapOperation (colourAction.{u + 1} n e)) hO)).map
      (δ.app (ρ := Operation.identity _
        (ModuleOperation.modulePosition (HeckeActionOperad.moduleObject.{u + 1} s))) rfl
          (RootTuple.output _) h h')) := by
  obtain ⟨a₁, ha₁⟩ := exists_isStronglyCocartesian_of_iso hS₁ hM hL₁ hA₁ (l := l) rfl hm₁
  obtain ⟨a₂, ha₂⟩ := exists_isStronglyCocartesian_of_iso hS₂ hG hL₂ hA₂ (l := l) rfl hm₂
  obtain ⟨d₀, h₀, -⟩ := existsUnique_satakeValue i hS₂ hS₁ hG hM hL₂ hL₁ hA₂ hA₁ hH₁ ha₁
    ha₂.toIsHomLift d
  have H := comparesValues_satake i hG hM hL₂ hL₁ hA₂ hA₁ hS₂ hS₁ hH₂ hH₁ z₁ z₂
  have H' := H.exists_relabel (isColouring_satakeFamily hχ' hS₁ hM hL₁ hA₁)
    (isColouring_satakeFamily hχ hS₂ hG hL₂ hA₂) (s := s) ⟨s, rfl⟩ w₁ w₂ (l := l) rfl ha₁ ha₂ hf₁
      hf₂ (κ := κ) (d := d) (d' := d₀) h₀ (b := b) hκ hd (δ := δ) hδ
  obtain ⟨W₁, w₁', f₁', W₂, w₂', f₂', b', hf₁', hf₂', hκ₀, hd₀, hδ'⟩ := H'
  exact isIso_restrict_satakeValue i hφ hH₁ hH₂ hS₁ hS₂ hG hM hL₁ hL₂ hA₁ hA₂ e hW w hO hT₁ hT₂
    w₁' w₂' hκ₀ hd₀ (isIso_output_of_relabel i hH₁ hH₂ hS₁ hS₂ hG hM hL₁ hL₂ hA₁ hA₂ ha₁ ha₂ h₀ hd')
    hκ₁ (m₁ := Iso.refl _) (isHomLift_labelledModules hS₁ hM (𝟙 _)) hf₁' hκ₂ (m₂ := Iso.refl _)
      (isHomLift_labelledModules hS₂ hG (𝟙 _)) hf₂' hδ' hκ' hoff₁ hoff₂ h h'

end SatakeTheory.MainEquivalence

end
