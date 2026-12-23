import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.ActionColimits
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.CocontinuousColours
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.ColourColimits
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.CrystalArrows
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.InvertibleActions
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.KeptEdges
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.KeptGenerators
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.RelabelledColimits
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.SpectralColimits
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.TwistedBijective
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.WordGenerators
import Canon.Lemmas.SatakeTheory.Tori.Mates.SpreadFamilies

/-!
# Universal colours keep the action of one colour

For the embeddings of the spectral family of a torus and of the family over the sources of a Satake
map in the sections of colours, the universal colours keep coCartesian edges along the action of one
colour at all labels of a module.  It is enough to see this for generators: the colours which are
crystals on tuples of points, tensored with characters.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.3.

## Main results

* `SatakeTheory.Tori.keeps_actOn`: the criterion for a torus.
* `SatakeTheory.Tori.keeps_actOn_spectralFamily`, `SatakeTheory.Tori.keeps_actOn_satakeFamily`: the two
  families.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry DerivedGeometry.Prestack InfinityCat LanglandsStatement
  SSet LanglandsSpectral LanglandsTheory ClassicalLanglands SegalAction
open LanglandsTheory.RanTuples (Labels wholeObj)
open LanglandsTheory.ModuleLabels (fromTupleSheaves isEquivalence_fromTupleSheaves)
open LanglandsStatement.HeckeActionOperad (algebraPart moduleObject)
open InfinityCat.SegalFibration (mapHo fibreHoAt)

noncomputable section

namespace SatakeTheory.Tori

open LabelledOperator

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {B : Prestack k} {H : Type u} [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {η : classifyingPoints k H ⟶ B.obj}
  (hη : IsClassifyingStack k H η) (hH : HopfAlgebra.IsReductive k H) {r : ℕ}
  (e : H ≃ₐc[k] AddMonoidAlgebra k (Fin r → ℤ)) {Λ : Type u} [AddCommGroup Λ]
  {χ : Multiplicative Λ →* (SheafClasses B)ˣ}
  (hχ : HasWeights B fun l : Λ => (χ (.ofAdd l) : SheafClasses B))

include hη hH e hχ

/-- **Universal colours of a torus keep the action of one colour**, if this action preserves small
colimits and is by exterior products for crystals, and if invertible sheaves act by equivalences. -/
theorem keeps_actOn [Quasicategory (DGAlgebra k)] {A : SSet.{u + 1}}
    {Q : A ⟶ nerve HeckeActionOperad.{u + 1}} (hQ : IsCoCartesianFibration Q)
    {col : A ⟶ representationFamily X B}
    {hcol : col ≫ representationFamily.proj X B = Q ≫ nerveMap algebraPart}
    (hcc : ∀ e, IsCoCartesianEdge Q e →
      IsCoCartesianEdge (representationFamily.proj X B) (col.app _ e))
    (hid : ∀ {Z : HeckeActionOperad.{u + 1}} {t : ℕ} (f : Z ⟶ moduleObject t),
      Z.scalars.card = 0 → (∀ a, f.act a = none) → Function.Bijective f.label →
        IdentifiesFibre hcol f)
    {D : ∀ n, (QCoh (localSystemsWithTuples X B (ULift.{u} (Fin n))) : SSet.{u + 1}) ⟶
      fibre Q (nerveEquiv.symm (moduleObject n))} (hD : ∀ n, IsEquivalence (D n))
    {Y : ColourEmbedding (plainProj Q) (representationFamily.proj X B) (pullback.fst _ _ ≫ col)}
    (hV : HasCharacterValues χ D Y) {m : ℕ} (hact : ActsByExteriorProducts hcol (D (m + 1)))
    (hb : ∀ {g b}, IsPair hcol (ModuleFibre.forgetColours (wholeObj m) (m + 1))
      (fst _ _ ≫ fromSpreadSheaves X B m) (snd _ _ ≫ D (m + 1)) g →
        Carries Q (ModuleFibre.colourAction m id) g b → PreservesColimitsInEachVariable.{u} b)
    (hu : ∀ (hten : IsTensored (indexFunctor (pullback.snd (representationFamily.proj X B)
        (nerveMap (relabel ⋙ PlainOperator.colours))))
          (mapHo (moduleColours (plainPart_colours hcol)))
            (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m) (ForgetsColours m))
      (ht : ForgetsColours m (toModuleAlone
        (labelled (withModule.{u + 1} ⟨FinPtd.of 0, Fin.elim0⟩ m) m)))
      {P : (QCoh (spreadPrestack X B (Labels.{u} m)) : SSet.{u + 1}) ⟶
        fibre (pullback.snd (representationFamily.proj X B)
          (nerveMap (relabel ⋙ PlainOperator.colours)))
            (nerveEquiv.symm (labelled (withModule ⟨FinPtd.of 0, Fin.elim0⟩ m) m))}
      (_ : P ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X B m ≫ (fibre _ _).ι)
      {O : (QCoh (spreadPrestack X B (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌}
      (_ : IsUnit (sheafClass O)), (act hten (((mapHo P ⋙ fibreToFiber _ _) ⋙
        fibreWord (actOn ⟨FinPtd.of 0, Fin.elim0⟩ m) ht).obj (hoObj O))).IsEquivalence) :
    Y.Keeps (actOn ⟨FinPtd.of 0, Fin.elim0⟩ m) := by
  have hR := isCoCartesianFibration_representationFamily X B
  have hq : IsCoCartesianFibration (plainProj Q) := .of_isPullback (.of_hasPullback _ _) hQ
  have hW := isPerfectArtinStack_localSystems X hη e
  have hcol' := plainPart_colours hcol
  have hid' {Z : PlainOperator.{u + 1}} {n : ℕ} (f : Z ⟶ PlainOperator.moduleObject n)
      (hact : ∀ a, HeckeActionOperad.Hom.act f a = none)
      (hlabel : Function.Bijective (HeckeActionOperad.Hom.label f)) :=
    exists_value_of_identifiesFibre f (hid (PlainOperator.toHecke.map f) rfl hact hlabel) hcol'
  have hten := Y.isTensored_keptMap hR (exists_isEquivalence_lift_representations X B) m
  have hten' := isTensored_moduleColours hq hR hcol'
    (isCoCartesianEdge_plainPart_colours hQ hcc) hid' m
  have ht : ForgetsColours m (toModuleAlone
    (labelled (withModule.{u + 1} ⟨FinPtd.of 0, Fin.elim0⟩ m) m)) := ⟨_, rfl⟩
  obtain ⟨P, hPe, hP⟩ := exists_spreadSheaves_of_isPullback
    (IsPullback.of_hasPullback (representationFamily.proj X B)
      (nerveMap (relabel ⋙ PlainOperator.colours)))
    (x := labelled (withModule ⟨FinPtd.of 0, Fin.elim0⟩ m) m)
    (colours_moduleObject (Fin.elim0 : Fin 0 → _))
  obtain ⟨J, -, hJ⟩ := exists_spreadSheaves_of_isPullback
    (Y.keptMap_comp.symm ▸ IsPullback.of_hasPullback (representationFamily.proj X B)
      (nerveMap LabelledOperator.colours)) (x := labelled ⟨FinPtd.of 0, Fin.elim0⟩ m)
    (colours_moduleObject _)
  obtain ⟨M, hM, hM'⟩ := exists_relabelled (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m) (hD (m + 1))
  obtain ⟨a, hae, ha, haM⟩ := exists_relabelledPairs hq hR hcol' hid' hPe hM
  obtain ⟨b, hb₁⟩ := exists_carries (.of_isPullback (.of_hasPullback _ _) hq)
    (actOn ⟨FinPtd.of 0, Fin.elim0⟩ m) a
  obtain ⟨c, hc₁⟩ := exists_carries (.of_isPullback (.of_hasPullback _ _) hR)
    (actOn ⟨FinPtd.of 0, Fin.elim0⟩ m) (a ≫ fibreMap Y.adjoint Y.isOver.2.1 _)
  have := hq.1
  have := hPe.1
  have := hM.1
  have := hM.2.1
  have hb' := preservesColimitsInEachVariable_relabelled hQ hP hb hM' ha haM hb₁
  have hR' := hV.preservesSmallColimits_adjoint hη hH hW hχ hD (m := m) id
  have hc' := Y.preservesColimitsInEachVariable_of_carries hq hcol'
    (isCoCartesianEdge_plainPart_colours hQ hcc) hid' hP
      (PresentableObj.preservesSmallColimits_comp hM.preservesSmallColimits hR') ha haM hc₁
  refine Y.keeps_of_generators hq hR hcol' hten hten' ht hae ha haM hb₁ hb' hc₁ hc' hR'
    (generatesUnderColimits_characters X hη hH χ hχ (Labels m)) fun V ⟨l, N, hVN⟩ _ _ _ he => ?_
  have := Y.quasicategory_relabelled
  have := isLeftAdjoint_fibreFunctor (F := Y.orbitHom hq hR hcol')
    Y.adjunction.homotopyCategoryAdjunction (Y.isHomLift_adjoint hcol') (Y.isHomLift_counit hcol')
      (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m)
  exact bijective_actHom_of_crystals Y hten ht hP hJ hη χ hχ (Y.orbitHom hq hR hcol') hten'
    (Adjunction.ofIsLeftAdjoint _) (hu hten' ht hP) (N := N)
    (fun {_ n _} h G => keepsCouniversal_crystals hq hR hcol' hJ hD hV hQ hten hten' ht hP hη hχ hH
      hW hact (hid _ rfl (fun _ => rfl) Function.bijective_id) e hM' ha haM hb₁ hb' hc₁ hc' N n h G)
    hVN he

/-- **The universal colours of the spectral family of a torus** keep the action of one colour. -/
theorem keeps_actOn_spectralFamily
    {Y : ColourEmbedding (plainProj (spectralFamily.proj X B)) (representationFamily.proj X B)
      (pullback.fst _ _ ≫ spectralFamily.keepColours X B)}
    (hV : HasCharacterValues χ (fromTupleSheaves X B) Y) (m : ℕ) :
    Y.Keeps (actOn ⟨FinPtd.of 0, Fin.elim0⟩ m) :=
  have := quasicategory_dgAlgebra k
  keeps_actOn hη hH e hχ (SpectralFibration.isCoCartesianFibration_spectralFamily X B)
    (isCoCartesianEdge_spectralFamily_keepColours X B) (identifiesFibre_spectralFamily X B)
      (isEquivalence_fromTupleSheaves X B) hV (actsByExteriorProducts_spectralFamily X B m)
        (fun hg hb => preservesColimitsInEachVariable_spectralFamily hg hb)
          fun hten ht _ hP _ hO => isEquivalence_act_spectralFamily hten hP ht hO

/-- **The universal colours of the family of a Satake map** keep the action of one colour. -/
theorem keeps_actOn_satakeFamily [Quasicategory (DGAlgebra k)] {G : Type u} [CommRing G]
    [HopfAlgebra k G] [Algebra.FiniteType k G] [ConnectedSpace (PrimeSpectrum G)]
    (hG : HopfAlgebra.IsReductive k G)
    {L : StackLine (bunStack X (hopfGroup k G))} {ρ : RatioFamily.{u, u + 1} L} {hρ : IsDetRatio ρ}
    {S : representationFamily X B ⟶ (automorphicFamily k G X : SSet.{u + 1})}
    {hS : PreservesValuesAndColimits (representationFamily.proj X B)
      (automorphicFamily.proj k G X) S}
    {hL : leftFibrations (nerveMap (HeckeChain.toBase ρ hρ))}
    {D' : ∀ s, (QCoh (localSystemsWithTuples X B (ULift.{u} (Fin s))) : SSet.{u + 1}) ⟶
      (halfTwistedProd L (pointsStack X (ULift.{u} (Fin s))) : SSet.{u + 1})}
    (h₁ : ActsAtPoints (hχ := hρ) hS hL χ D') (hD' : ∀ s, IsEquivalence (D' s))
    {D : ∀ n, (QCoh (localSystemsWithTuples X B (ULift.{u} (Fin n))) : SSet.{u + 1}) ⟶
      fibre (satakeFamily.proj hρ S) (nerveEquiv.symm (moduleObject n))}
    (hD : ∀ n, IsEquivalence (D n))
    (hact : ∀ n, ActsByExteriorProducts (satakeFamily_colours_proj hρ hS) (D (n + 1)))
    {Y : ColourEmbedding (plainProj (satakeFamily.proj hρ S)) (representationFamily.proj X B)
      (pullback.fst _ _ ≫ pullback.snd _ S)} (hV : HasCharacterValues χ D Y) (m : ℕ) :
    Y.Keeps (actOn ⟨FinPtd.of 0, Fin.elim0⟩ m) := by
  have hL' := (leftFibrations_chains (X := X) hG).1
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG ρ hρ
  have := quasicategory_qcoh (localSystemsWithTuples X B (ULift.{u} (Fin (m + 1))))
  have := (hD (m + 1)).2.1
  exact keeps_actOn hη hH e hχ (isCoCartesianFibration_satakeFamily hρ hS hL hL' hA)
    (isCoCartesianEdge_satakeFamily_colours hρ hS hL hL' hA)
    (fun f hf hact hlabel => identifiesFibre_satakeFamily hρ hS hL hL' hA
      (identifiesFibre_forgetting hρ hL hL' hA f hf hact hlabel)) hD hV (hact m)
    (fun hg hb => ModuleFibre.preservesColimitsInEachVariable_satakeFamily hG hS hL
      (hD (m + 1)).preservesSmallColimits hg hb)
    fun hten ht _ hP _ hO => isEquivalence_act_satakeFamily (hS := hS) hG h₁ hD' hten hP ht hO

end SatakeTheory.Tori
