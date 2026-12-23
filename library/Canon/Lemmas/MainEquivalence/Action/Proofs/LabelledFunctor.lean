import Canon.Lemmas.LanglandsTheory.Hecke.Unit.SatakeDetection
import Canon.Lemmas.MainEquivalence.Action.Proofs.RatioChange
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coefficient.Proofs.BundleCrystals
import Canon.Lemmas.SatakeTheory.HeckeAssembly.TensorPairs
import Canon.Lemmas.SatakeTheory.ModuleFibre.Pairs.SourceColours
import Canon.Lemmas.SatakeTheory.Tori.Fibres.EquivalenceCancel
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.HeckeAction
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.ModuleSheaves
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.NewLabelledCrystals
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.PlainFibreMaps

/-!
# Functors with labels that keep the action of colours

A map from the family over the sources of a Satake map to the spectral family, on the parts without
scalars, gives functors on modules with labels. They take half-twisted crystals on bundles with a
tuple of points to sheaves on local systems with a tuple of points. If the map keeps colours and
what is carried, they take the action of a colour to the tensor product with its restriction.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.IsLabelledFunctor`: functors with labels.
* `SatakeTheory.CoarseFunctor.areNaturallyEquivalent_tensor_of_isAction`: the action of colours.
* `SatakeTheory.CoarseFunctor.exists_labelledFunctor_of_plainMap`: they exist.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet ClassicalLanglands
  LanglandsTheory LanglandsSpectral DerivedGeometry.Prestack SatakeTheory.ModuleFibre
  InfinityCat.SymmetricMonoidalInfinityCategory
open LanglandsTheory.ModuleLabels (fromTupleSheaves isEquivalence_fromTupleSheaves)
open LanglandsTheory.RanTuples (Labels wholeObj)
open LanglandsStatement.HeckeActionOperad (moduleObject)

noncomputable section

namespace SatakeTheory.CoarseFunctor

section Action

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))

include hG hL hA

/-- **The value of an action of colours over the sources of a Satake map** is carried from the pair
of the colours and the module. -/
theorem exists_isPair_carries {m s : ℕ} {e : Fin (m + 1) → Fin s} {K : SSet.{u + 1}}
    {c : K ⟶ (fibre (representationFamily.proj X BG) (nerveEquiv.symm (wholeObj m)) : SSet.{u + 1})}
    {M N : K ⟶ (fibre (satakeFamily.proj hχ S) (nerveEquiv.symm (moduleObject s)) : SSet.{u + 1})}
    (h : IsAction χ hχ e (c ≫ fibreMap S hS.choose _) (M ≫ forgetSource hχ S _)
      (N ≫ forgetSource hχ S _)) :
    ∃ g, IsPair (satakeFamily_colours_proj hχ hS) (forgetColours (wholeObj m) s) c M g ∧
      Carries (satakeFamily.proj hχ S) (colourAction m e) g N := by
  have hQ := isCoCartesianFibration_satakeFamily hχ hS hG hL hA
  obtain ⟨g, hg⟩ := exists_isPair (satakeFamily_colours_proj hχ hS) hQ
    (isCoCartesianFibration_representationFamily X BG).1 (identifiesFibre_satakeFamily hχ hS hG hL
      hA (identifiesFibre_forgetColours hG hL hA (wholeObj m) s)) c M
  have hg' : IsColoured χ hχ (c ≫ fibreMap S hS.choose _) (M ≫ forgetSource hχ S _)
      (g ≫ forgetSource hχ S _) := by
    refine ⟨?_, hg.2.map rfl (isCoCartesianEdge_fst_satakeFamily hS hG hL hA)⟩
    have e := hg.1.comp_right (fibreMap S hS.choose _)
    rw [Category.assoc, ← forgetSource_coloursAt hS] at e
    exact (congrArg (AreNaturallyEquivalent · _) (Category.assoc _ _ _)).mpr e
  exact ⟨g, hg, carries_of_forgetSource hS hG hL hA rfl (h.carries hG hL hA hg')⟩

variable {Φ : plainPart (satakeFamily.proj hχ S) ⟶ plainPart (spectralFamily.proj X BG)}
  (hΦ : Φ ≫ plainProj (spectralFamily.proj X BG) = plainProj (satakeFamily.proj hχ S))
  (hcc : ∀ e, IsCoCartesianEdge (plainProj (satakeFamily.proj hχ S)) e →
    IsCoCartesianEdge (plainProj (spectralFamily.proj X BG)) (Φ.app _ e))
  (hcol : AreNaturallyEquivalentOver (representationFamily.proj X BG)
    (Φ ≫ pullback.fst _ _ ≫ spectralFamily.keepColours X BG) (pullback.fst _ _ ≫ pullback.snd _ S))
  {m : ℕ} {D : (halfTwistedProd L (pointsStack X (Labels.{u} m)) : SSet.{u + 1}) ⟶
    fibre (satakeFamily.proj hχ S) (nerveEquiv.symm (moduleObject (m + 1)))}
  {c₁ : (halfTwistedProd L (pointsStack X (Labels.{u} m)) : SSet.{u + 1}) ⟶
    QCoh (localSystemsWithTuples X BG (Labels.{u} m))}
  (hc₁ : AreNaturallyEquivalent (c₁ ≫ fromTupleSheaves X BG (m + 1))
    (D ≫ plainFibreMap hΦ (PlainOperator.moduleObject (m + 1))))

include hcc hcol hc₁

/-- **Functors with labels keep the action of colours.** -/
theorem areNaturallyEquivalent_tensor_of_isAction [Quasicategory (DGAlgebra k)]
    {hq : IsCoCartesianFamily (moduleFamilyProj k)} {T}
    (hT : (qcohMonoidal hq (localSystemsWithTuples X BG (Labels.{u} m))).IsTensorProduct T)
    {K : SSet.{u + 1}} {V : K ⟶ (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1})}
    {N N' : K ⟶ halfTwistedProd L (pointsStack X (Labels.{u} m))}
    (hact : IsAction χ hχ id (V ≫ fromSpreadSheaves X BG m ≫ fibreMap S hS.choose _)
      (N ≫ D ≫ forgetSource hχ S _) (N' ≫ D ≫ forgetSource hχ S _)) :
    AreNaturallyEquivalent (N' ≫ c₁)
      (lift (V ≫ underlyingPullback (restrictToTuple X BG (Labels.{u} m))) (N ≫ c₁) ≫ T) := by
  have hQ := isCoCartesianFibration_satakeFamily hχ hS hG hL hA
  have hB := SpectralFibration.isCoCartesianFibration_spectralFamily X BG
  have := hB.1
  have := (isCoCartesianFibration_representationFamily X BG).1
  have hE := isEquivalence_fromTupleSheaves X BG (m + 1)
  have := hE.1
  have := hE.2.1
  have : Quasicategory (fibre (spectralFamily.proj X BG)
    (nerveEquiv.symm (PlainOperator.moduleObject.{u + 1} (m + 1)).operator) : SSet) := hE.2.1
  obtain ⟨g, hg, ha⟩ := exists_isPair_carries hS hG hL hA (m := m) (e := id)
    (c := V ≫ fromSpreadSheaves X BG m) (M := N ≫ D) (N := N' ≫ D) (by
      rw [Category.assoc, Category.assoc]
      exact (congrArg (IsAction χ hχ id · _ _) (Category.assoc V _ _)).mpr hact)
  have hs := hg.plainFibreMap (P := ⟨wholeObj m, m + 1⟩)
    (P' := PlainOperator.moduleObject (m + 1)) hΦ (hcB := spectralFamily.keepColours_proj X BG)
    hQ hB hcc hcol
  have hs' := ha.plainFibreMap (P := ⟨wholeObj m, m + 1⟩)
    (P' := PlainOperator.moduleObject (m + 1)) hΦ hQ hB hcc
  have e (M : K ⟶ halfTwistedProd L (pointsStack X (Labels.{u} m))) : AreNaturallyEquivalent
      ((M ≫ D) ≫ plainFibreMap hΦ (PlainOperator.moduleObject (m + 1)))
      ((M ≫ c₁) ≫ fromTupleSheaves X BG (m + 1)) :=
    (congrArg₂ AreNaturallyEquivalent (Category.assoc _ _ _) (Category.assoc _ _ _)).mpr
      (hc₁.comp_left M).symm
  obtain ⟨_, _, _, ht⟩ := exists_isPointwiseTensorOf_pair hT (areNaturallyEquivalent_refl
    (lift (V ≫ underlyingPullback (restrictToTuple X BG (Labels.{u} m))) (N ≫ c₁) ≫ T))
  have e₁ : underlyingPullback (restrictToTuple X BG (Labels.{u} m)) =
      underlyingPullback (restrictToPoints X BG (id : Fin (m + 1) → Fin (m + 1))) :=
    congrArg underlyingPullback ((Category.id_comp _).symm.trans
      (congrArg (· ≫ restrictToTuple X BG (Labels.{u} m)) (tupleChange_id X BG).symm))
  rw [e₁] at ht ⊢
  exact hE.cancel_right ((e N').symm.trans
    (hs'.unique hB (carries_colourAction ⟨hs.1, hs.2.of_target (e N)⟩ ht)))

/-- **Functors with labels**: they extend a functor from half-twisted crystals on bundles to sheaves
on local systems, and take the action of colours to the tensor product with their restrictions. -/
structure IsLabelledFunctor (c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)) {m : ℕ}
    (c₁ : (halfTwistedProd L (pointsStack X (Labels.{u} m)) : SSet.{u + 1}) ⟶
      QCoh (localSystemsWithTuples X BG (Labels.{u} m))) : Prop where
  preservesSmallColimits : SSet.PreservesSmallColimits.{u} c₁
  /-- The values at pullbacks from the bundles. -/
  halfTwistedFst_comp : AreNaturallyEquivalent (halfTwistedFst L _ ≫ c₁)
    (c ≫ underlyingPullback (forgetTuple X BG (Labels.{u} m)))
  /-- The values at actions of colours. -/
  action_comp [Quasicategory (DGAlgebra k)] {hq : IsCoCartesianFamily (moduleFamilyProj k)} {T}
    (hT : (qcohMonoidal hq (localSystemsWithTuples X BG (Labels.{u} m))).IsTensorProduct T)
    {K : SSet.{u + 1}} {V : K ⟶ (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1})}
    {N N' : K ⟶ halfTwistedProd L (pointsStack X (Labels.{u} m))}
    (h : IsAction χ hχ id (V ≫ fromSpreadSheaves X BG m ≫ fibreMap S hS.choose _)
      (N ≫ crystalsToFibre hG (m + 1)) (N' ≫ crystalsToFibre hG (m + 1))) :
    AreNaturallyEquivalent (N' ≫ c₁)
      (lift (V ≫ underlyingPullback (restrictToTuple X BG (Labels.{u} m))) (N ≫ c₁) ≫ T)

end Action

/-- The functors on fibres preserve colimits, if those on the fibres of the parts without scalars
do. -/
theorem preservesSmallColimits_plainFibreMap {A B : SSet.{u + 1}}
    {QA : A ⟶ nerve HeckeActionOperad.{u + 1}} {QB : B ⟶ nerve HeckeActionOperad.{u + 1}}
    (hA : InnerFibration QA) (hB : InnerFibration QB) {Φ : plainPart QA ⟶ plainPart QB}
    (hΦ : Φ ≫ plainProj QB = plainProj QA) (P : PlainOperator.{u + 1})
    (h : SSet.PreservesSmallColimits.{u} (InfinityCat.fibreMap Φ hΦ (nerveEquiv.symm P))) :
    SSet.PreservesSmallColimits.{u} (plainFibreMap hΦ P) := by
  have : Quasicategory (fibre QA (nerveEquiv.symm P.operator) : SSet.{u + 1}) :=
    InfinityCat.quasicategory_fibre _ _
  have : Quasicategory (fibre QB (nerveEquiv.symm P.operator) : SSet.{u + 1}) :=
    InfinityCat.quasicategory_fibre _ _
  have := quasicategory_of_iso (plainFibreIso QA P).symm
  have := quasicategory_of_iso (plainFibreIso QB P).symm
  exact PresentableObj.preservesSmallColimits_comp
    (isEquivalence_of_isIso (plainFibreIso QA P).inv).preservesSmallColimits
    (PresentableObj.preservesSmallColimits_comp h
      (isEquivalence_of_isIso (plainFibreIso QB P).hom).preservesSmallColimits)

section Existence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {BG : Prestack k} {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {χ χ' : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ} {hχ' : IsDetRatio χ'}

/-- **Functors with labels**: a map of families that keeps colours extends to half-twisted crystals
on bundles with a tuple of points, and takes the action of colours to the tensor product with their
restrictions.  It is the value of the map on modules with labels, through an equivalence that keeps
the actions of colours and the pullbacks from the bundles. -/
theorem exists_labelledFunctor_of_plainMap (hH : HopfAlgebra.IsReductive k H)
    (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
      (automorphicFamily.proj k H X) S)
    {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
    {j : (QCoh (localSystems X BG) : SSet.{u + 1}) ⟶ fibre (plainProj (spectralFamily.proj X BG))
      (nerveEquiv.symm (PlainOperator.moduleObject 0))}
    (hj : j ≫ (fibre _ _).ι ≫ pullback.fst _ _ =
      spectralFamily.fromSheaves X BG ≫ (fibre _ _).ι)
    {i : (halfTwisted L : SSet.{u + 1}) ⟶ fibre (plainProj (satakeFamily.proj hχ' S))
      (nerveEquiv.symm (PlainOperator.moduleObject 0))}
    (hi : i ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ S =
      globalAutomorphicFamily.fromBunSheaves χ' hχ' ≫ (fibre _ _).ι)
    {Φ : plainPart (satakeFamily.proj hχ' S) ⟶ plainPart (spectralFamily.proj X BG)}
    (hΦ : Φ ≫ plainProj (spectralFamily.proj X BG) = plainProj (satakeFamily.proj hχ' S))
    (hcc : ∀ e, IsCoCartesianEdge (plainProj (satakeFamily.proj hχ' S)) e →
      IsCoCartesianEdge (plainProj (spectralFamily.proj X BG)) (Φ.app _ e))
    (hcolim : ∀ s, SSet.PreservesSmallColimits.{u} (InfinityCat.fibreMap Φ hΦ s))
    (hcol : AreNaturallyEquivalentOver (representationFamily.proj X BG)
      (Φ ≫ pullback.fst _ _ ≫ spectralFamily.keepColours X BG)
      (pullback.fst _ _ ≫ pullback.snd _ S))
    (hF : AreNaturallyEquivalent (i ≫ InfinityCat.fibreMap Φ hΦ _) (c ≫ j))
    (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
    (hC : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
    (hC' : leftFibrations (nerveMap (HeckeChain.toBase χ' hχ')))
    (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
    (hA' : IsCoCartesianFibration (globalAutomorphicFamily.proj χ' hχ')) (m : ℕ) :
    ∃ (D : (halfTwistedProd L (pointsStack X (Labels.{u} m)) : SSet.{u + 1}) ⟶
          fibre (satakeFamily.proj hχ' S) (nerveEquiv.symm (moduleObject (m + 1))))
      (c₁ : (halfTwistedProd L (pointsStack X (Labels.{u} m)) : SSet.{u + 1}) ⟶
        QCoh (localSystemsWithTuples X BG (Labels.{u} m))),
      InfinityCat.IsEquivalence D ∧
      (∀ {K : SSet.{u + 1}} {V : K ⟶ _} {N N' : K ⟶ _},
        IsAction χ hχ id V (N ≫ crystalsToFibre hC (m + 1)) (N' ≫ crystalsToFibre hC (m + 1)) →
          IsAction χ' hχ' id V (N ≫ D ≫ forgetSource hχ' S _) (N' ≫ D ≫ forgetSource hχ' S _)) ∧
      AreNaturallyEquivalent (c₁ ≫ fromTupleSheaves X BG (m + 1))
        (D ≫ plainFibreMap hΦ (PlainOperator.moduleObject (m + 1))) ∧
      Carries (satakeFamily.proj hχ' S) (relabelModule _ Fin.elim0)
        (i ≫ (plainFibreIso _ (PlainOperator.moduleObject 0)).hom) (halfTwistedFst L _ ≫ D) ∧
      IsLabelledFunctor hS hC c c₁ := by
  have hQ := isCoCartesianFibration_satakeFamily hχ' hS hC' hL hA'
  have hB := SpectralFibration.isCoCartesianFibration_spectralFamily X BG
  have := hB.1
  have hE := isEquivalence_fromTupleSheaves X BG (m + 1)
  have := hE.1
  have := hE.2.1
  obtain ⟨E, hE₀, hEc, hEa⟩ := exists_changeRatio hH hA hA'
  -- crystals with labels as modules over the sources of the map of colours
  have hf n := isIso_fibreMap_of_card_eq_zero (hχ := hχ') (S := S) hS.choose
    (Y := moduleObject.{u + 1} n) rfl
  choose D hD hD' using fun n => by
    have h := isEquivalence_crystalsToFibre hC n
    have : Quasicategory (fibre (globalAutomorphicFamily.proj χ hχ)
      (nerveEquiv.symm (moduleObject.{u + 1} n)) : SSet.{u + 1}) := h.2.1
    exact exists_isEquivalence_comp_eq (hf n) (h.comp (isEquivalence_of_isIso (E n).hom))
  obtain ⟨-, -, G, hG, hG'⟩ := id hE
  have hc₁ : AreNaturallyEquivalent
      ((D (m + 1) ≫ plainFibreMap hΦ (PlainOperator.moduleObject (m + 1)) ≫ G) ≫
        fromTupleSheaves X BG (m + 1))
      (D (m + 1) ≫ plainFibreMap hΦ (PlainOperator.moduleObject (m + 1))) :=
    (congrArg₂ AreNaturallyEquivalent ((Category.assoc _ _ _).trans
      (congrArg (D (m + 1) ≫ ·) (Category.assoc _ _ _)))
      (congrArg (D (m + 1) ≫ ·) (Category.comp_id _).symm)).mpr ((hG'.comp_left _).comp_left _)
  have hDa {K : SSet.{u + 1}} {V : K ⟶ _} {N N' : K ⟶ _} (h : IsAction χ hχ id V
      (N ≫ crystalsToFibre hC (m + 1)) (N' ≫ crystalsToFibre hC (m + 1))) : IsAction χ' hχ' id V
        (N ≫ D (m + 1) ≫ forgetSource hχ' S _) (N' ≫ D (m + 1) ≫ forgetSource hχ' S _) := by
    have e (M : K ⟶ halfTwistedProd L (pointsStack X (Labels.{u} m))) :
        M ≫ D (m + 1) ≫ forgetSource hχ' S _ = (M ≫ crystalsToFibre hC (m + 1)) ≫ (E _).hom :=
      (congrArg (M ≫ ·) (hD' (m + 1))).trans (Category.assoc _ _ _).symm
    rw [e, e]
    exact hEa h
  let f : moduleObject.{u + 1} 0 ⟶ moduleObject (m + 1) := relabelModule _ Fin.elim0
  let P (n : ℕ) : PlainOperator.{u + 1} := PlainOperator.moduleObject n
  -- half-twisted crystals without labels, over the sources
  have h₂ : Carries (satakeFamily.proj hχ' S) f (i ≫ (plainFibreIso _ (P 0)).hom)
      (halfTwistedFst L (pointsStack X (Labels.{u} m)) ≫ D (m + 1)) := by
    have e₀ : (halfTwistedFst L (pointsStack X (ULift.{u} (Fin 0))) ≫ crystalsToFibre hC 0) ≫
        (E 0).hom = globalAutomorphicFamily.fromBunSheaves χ' hχ' :=
      (congrArg (· ≫ (E 0).hom) (halfTwistedFst_crystalsToFibre hC)).trans hE₀
    have ei : (i ≫ (plainFibreIso _ (P 0)).hom) ≫ forgetSource hχ' S _ =
        globalAutomorphicFamily.fromBunSheaves χ' hχ' :=
      (cancel_mono (fibre _ _).ι).1 (((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (forgetSource_ι _)).trans ((Category.assoc _ _ _).trans (congrArg (i ≫ ·)
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (plainFibreIso_hom_ι _ (P 0))).trans
            (Category.assoc _ _ _))))))).trans hi)
    have eD : (halfTwistedFst L (pointsStack X (Labels.{u} m)) ≫ D (m + 1)) ≫
        forgetSource hχ' S _ = (halfTwistedFst L _ ≫ crystalsToFibre hC (m + 1)) ≫ (E _).hom :=
      (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hD' (m + 1))).trans
        (Category.assoc _ _ _).symm)
    exact carries_of_forgetSource hS hC' hL hA' rfl
      ((congrArg₂ (Carries _ f) (ei.trans e₀.symm) eD).mpr (hEc (carries_halfTwistedFst hC hA f)))
  refine ⟨D (m + 1), D (m + 1) ≫ plainFibreMap hΦ (PlainOperator.moduleObject (m + 1)) ≫ G,
    hD (m + 1), hDa, hc₁, h₂, ?_, ?_, fun {_ hq T} hT {K V N N'} h =>
      areNaturallyEquivalent_tensor_of_isAction hS hC' hL hA' hΦ hcc hcol hc₁ hT (hDa h)⟩
  · have := (hD (m + 1)).1
    have := (hD (m + 1)).2.1
    have hG : InfinityCat.IsEquivalence G := ⟨hE.2.1, hE.1, _, hG'.symm, hG.symm⟩
    exact PresentableObj.preservesSmallColimits_comp (hD (m + 1)).preservesSmallColimits
      (PresentableObj.preservesSmallColimits_comp
        (preservesSmallColimits_plainFibreMap hQ.1 hB.1 hΦ _ (hcolim _)) hG.preservesSmallColimits)
  · have h₃ := h₂.plainFibreMap (P := P 0) (P' := P (m + 1)) hΦ hQ hB hcc
    have e₁ : AreNaturallyEquivalent
        ((i ≫ (plainFibreIso _ (P 0)).hom) ≫ plainFibreMap hΦ (P 0))
        (c ≫ spectralFamily.fromSheaves X BG) := by
      have h := hF.comp_right (plainFibreIso (spectralFamily.proj X BG) (P 0)).hom
      refine (congrArg₂ AreNaturallyEquivalent ?_ ?_).mp h
      · exact (Category.assoc _ _ _).trans ((congrArg (i ≫ ·)
          (plainFibreIso_hom_comp hΦ (P 0)).symm).trans (Category.assoc _ _ _).symm)
      · exact (Category.assoc _ _ _).trans (congrArg (c ≫ ·) ((cancel_mono (fibre _ _).ι).1
          ((Category.assoc _ _ _).trans ((congrArg (j ≫ ·) (plainFibreIso_hom_ι _ (P 0))).trans
            hj))))
    -- sheaves without labels
    have h₄ := (Tori.carries_fromTupleSheaves X BG f).precomp
      (c ≫ underlyingPullback (forgetTuple X BG (ULift.{u} (Fin 0))))
    have e₂ : (c ≫ underlyingPullback (forgetTuple X BG (ULift.{u} (Fin 0)))) ≫
        fromTupleSheaves X BG 0 = c ≫ spectralFamily.fromSheaves X BG :=
      (Category.assoc _ _ _).trans (congrArg (c ≫ ·) (fromSheaves_eq X BG).symm)
    have e₃ : (c ≫ underlyingPullback (forgetTuple X BG (ULift.{u} (Fin 0)))) ≫
        underlyingPullback (tupleChange X BG fun i : ULift.{u} (Fin 0) =>
          (ULift.up (f.label i.down) : Labels.{u} m)) ≫ fromTupleSheaves X BG (m + 1) =
        (c ≫ underlyingPullback (forgetTuple X BG (Labels.{u} m))) ≫
          fromTupleSheaves X BG (m + 1) :=
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ fromTupleSheaves X BG (m + 1))
        ((congrArg (fun g => c ≫ underlyingPullback g) (tupleChange_forgetTuple X BG _).symm).trans
          ((congrArg (c ≫ ·) (Prestack.underlyingPullback_comp _ _)).trans
            (Category.assoc _ _ _).symm)).symm)
    refine hE.cancel_right ((congrArg (AreNaturallyEquivalent · _) (Category.assoc _ _ _)).mpr
      ((hc₁.comp_left _).trans ?_))
    exact (congrArg₂ AreNaturallyEquivalent (Category.assoc _ _ _) e₃).mp
      (h₃.unique hB ((congrArg (Carries _ f · _) e₂).mp h₄ |>.of_source e₁))

end Existence

end SatakeTheory.CoarseFunctor

end
