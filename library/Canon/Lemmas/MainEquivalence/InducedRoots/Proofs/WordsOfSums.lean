import Canon.Lemmas.MainEquivalence.Hecke.Proofs.SummedWords
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.CorrespondingPairs
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.LosingComparisons
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.LosingProducts
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.SheafLetters
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.KernelsOfSheaves
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.LinearActionKernels
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.WordDegrees

/-!
# Comparisons of words from those with irreducible labels

Words of graded representations have colours for a Levi subgroup and for the group.  Comparisons of
the colours of words with irreducible labels, which are isomorphisms on the chains that lose the
degree of the word, give such comparisons for all words of labels of one degree each.

## Main results

* `SatakeTheory.MainEquivalence.LetterKernels.isIsoLosing_iff`: the condition in terms of kernels.
* `MainEquivalence.LabelWord.ComparedLabels.exists_word_of_irreducible`: comparisons of words.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory HopfAlgebra DerivedGeometry InfinityCat
  ClassicalLanglands LanglandsStatement LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke SSet
  SatakeTheory Opposite SatakeTheory.MainEquivalence SatakeTheory.HeckeKernel SatakeTheory.Tori
  SatakeTheory.ModuleFibre SatakeTheory.CoarseFunctor LanglandsStatement.HeckeActionOperad
open DerivedGeometry.Prestack (point isStableCategory_qcoh)
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open LanglandsTheory.RanTuples (Labels)
open _root_.MainEquivalence (losesDegreeι)

variable {k H H' : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [CommRing H'] [HopfAlgebra k H'] [Algebra.FiniteType k H']
  {π : H →ₐc[k] H'} {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {L' R : StackLine (bunStack X (hopfGroup k H'))}
  (i : StackLine.Iso (L'.tensor (R.tensor R)) (L.pullback (bunHopfMap X π)))
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ} {χ' : RatioFamily.{u, u + 1} L'}
  {hχ' : IsDetRatio χ'} (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hM : leftFibrations (nerveMap (HeckeChain.toBase χ' hχ')))

namespace SatakeTheory.MainEquivalence.LetterKernels

variable {n : ℕ} {𝒳₁ 𝒳₂ 𝒜₁ 𝒜₂ : Type*} [Category* 𝒳₁] [Category* 𝒳₂] [Category* 𝒜₁] [Category* 𝒜₂]
  {P₁ : 𝒳₁ ⥤ FactorisationOperad.{u + 1}} {P₂ : 𝒳₂ ⥤ FactorisationOperad.{u + 1}}
  {R₁ : ColourReadings (InducedPair.exists_isHomLift (i := i) hG hM)
    (InducedPair.existsUnique_factor (i := i) hG hM) P₁}
  {R₂ : ColourReadings (InducedPair.exists_isHomLift (i := i) hG hM)
    (InducedPair.existsUnique_factor (i := i) hG hM) P₂}
  {c₁ : 𝒜₁ ⥤ 𝒳₁} {c₂ : 𝒜₂ ⥤ 𝒳₂} {𝒦₁ : 𝒜₁ ⥤ StableHomotopy
    (isStableCategory_qcoh (labelsActionFibre L' (id : Fin (n + 1) → Fin (n + 1))).deRham)}
  {𝒦₂ : 𝒜₂ ⥤ StableHomotopy
    (isStableCategory_qcoh (labelsActionFibre L' (id : Fin (n + 1) → Fin (n + 1))).deRham)}
  (l₁ : LetterKernels R₁ c₁ 𝒦₁ (kernelSheaves i hG hM n))
  (l₂ : LetterKernels R₂ c₂ 𝒦₂ (kernelSheaves i hG hM n))

/-- **A comparison of colours is an isomorphism where a degree is lost** if and only if its map of
kernels is. -/
theorem isIsoLosing_iff {W : FDComod.{u, u} k H'} {w : ℤ} {A : 𝒜₁} {B : 𝒜₂}
    (d : ColourComparison R₁ R₂ (c₁.obj A) (c₂.obj B)) : d.IsIsoLosing hG hM W w ↔
      IsIso ((hoPull (deRhamMap (losesDegreeι L' id W w))).map
        (kernelMap (isKernelFunctor_kernelSheaves i hG hM n) l₁ l₂ d)) := by
  have key := isIso_hoPull_kernelMap_iff i hG hM l₁ l₂ W w d
  constructor
  · intro h
    have h' := h (l₁.obj_eq A) (l₂.obj_eq B)
    exact key.2 h'
  · intro h m h₁ h₂
    have e := eq_of_heckeObject_eq ((l₁.obj_eq A).symm.trans h₁)
    subst e
    exact key.1 h

end SatakeTheory.MainEquivalence.LetterKernels

namespace MainEquivalence.LabelWord

attribute [local instance] additiveColours

variable [ConnectedSpace (PrimeSpectrum H)] [ConnectedSpace (PrimeSpectrum H')]
  (hH : IsReductive k H) (hH' : IsReductive k H') {BG BM : Prestack k}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {S' : representationFamily X BM ⟶ (automorphicFamily k H' X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)
  (hS' : PreservesValuesAndColimits (representationFamily.proj X BM)
    (automorphicFamily.proj k H' X) S')
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hL' : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H') (X := X))))
  (hF : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
  (hF' : IsCoCartesianFibration (globalAutomorphicFamily.proj χ' hχ'))
  (z : RepresentationsAlone hχ S) (z' : RepresentationsAlone hχ' S')
  [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  {K : SheafColours (indexFunctor (representationFamily.proj X BG)) (colourPullbacks hm)
    (labelledSpreads X BG) (firstLabels X BG) (secondLabels X BG)}
  (hK : K = (representationReading X BG hm).sheafColours rfl)
  {K' : SheafColours (indexFunctor (representationFamily.proj X BM)) (colourPullbacks hm)
    (labelledSpreads X BM) (firstLabels X BM) (secondLabels X BM)}
  (hK' : K' = (representationReading X BM hm).sheafColours rfl)
  {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]
  [ConnectedSpace (PrimeSpectrum A)] (hA : IsReductive k A) {ψ : A →ₐc[k] AddMonoidAlgebra k ℤ}
  (hψ : ∀ V : FDComod.{u, u} k A, (∀ n, 0 ≤ n → FDComod.weightSpace ψ V n = ⊥) → Subsingleton V)
  {x : point k ⟶ schemeDeRham X}
  {V : (levelRepresentations ψ).FullSubcategoryᵒᵖ ⥤ sheafColours BG} [V.Braided] [V.Additive]
  {V' : (levelRepresentations ψ).FullSubcategoryᵒᵖ ⥤ sheafColours BM} [V'.Braided] [V'.Additive]
  {J : Discrete ℕ ⥤ sheafColours (point k)} [J.Monoidal]
  {𝒢 : ℕ → (levelRepresentations ψ).FullSubcategory → Prop} {m : ℕ}
  {U : (levelRepresentations ψ).FullSubcategory} {hU : 𝒢 m U}
  (κ : ComparedLabels (z'.readings (sourceSatakeReadings i hS' hG hM hL' hF'))
    (z.readings (inducedSatakeReadings i hS hG hM hL hF)) K' K V' V J 𝒢 hU)
  {W : FDComod.{u, u} k H'}

include hH hH' hK hK' hA hψ in
/-- **Comparisons of words** come from those of words with irreducible labels. -/
theorem ComparedLabels.exists_word_of_irreducible
    (h𝒢 : ∀ {w : ℕ} {a : LabelWord x (levelRepresentations ψ).FullSubcategory},
      HasDegree a w → 𝒢 w a.total.unop)
    (h : ∀ (a : LabelWord x (levelRepresentations ψ).FullSubcategory)
      {d : Fin (a.length + 1) → ℕ} (_ : IsIrreducibleLabel (d 0) a.labels.1)
      (_ : ∀ j, IsIrreducibleLabel (d j.succ) (a.labels.2 j)) {w : ℕ} (_ : ∑ j, d j = w)
      (h : 𝒢 w a.total.unop), ∃ c : ColourComparison
          (z'.readings (sourceSatakeReadings i hS' hG hM hL' hF'))
          (z.readings (inducedSatakeReadings i hS hG hM hL hF))
          ((colours K' V').obj (op (a : Paths (LabelWord x _))))
          ((coloursWith V K (J.obj ⟨w⟩)).obj (op (a : Paths (LabelWord x _)))),
        c.IsIsoLosing hG hM W w ∧
          c.Commutes (κ.label h) (a.toTotal V' K') (a.toTotalWith V K (J.obj ⟨w⟩)))
    {w : ℕ} {a : LabelWord x (levelRepresentations ψ).FullSubcategory} (ha : HasDegree a w) :
    ∃ c : ColourComparison
          (z'.readings (sourceSatakeReadings i hS' hG hM hL' hF'))
          (z.readings (inducedSatakeReadings i hS hG hM hL hF))
          ((colours K' V').obj (op (a : Paths (LabelWord x _))))
          ((coloursWith V K (J.obj ⟨w⟩)).obj (op (a : Paths (LabelWord x _)))),
        c.IsIsoLosing hG hM W w ∧
          c.Commutes (κ.label (h𝒢 ha)) (a.toTotal V' K') (a.toTotalWith V K (J.obj ⟨w⟩)) := by
  have k₁ n := exists_isActionKernel hS'.choose hM (id : Fin (n + 1) → Fin (n + 1)) hL'
  have k₂ n := exists_isActionKernel hS.choose hG (id : Fin (n + 1) → Fin (n + 1)) hL
  have a₁ n : (k₁ n).choose.Additive := (k₁ n).choose_spec.additive hH' hS'
  have a₂ n : (k₂ n).choose.Additive := (k₂ n).choose_spec.additive hH hS
  exact κ.exists_word_of_summands (𝒥 := fun {_ _} c => c.IsIsoLosing hG hM W w)
    (isEquivalence_pullImaged_of_isNodeBijective hG hM)
    (ColourReadings.isRead_sourceSatakeReadings i hS' hG hM hL' hF' hH' z')
    (ColourReadings.isRead_inducedSatakeReadings i hS hG hM hL hF hH z)
    (ColourReadings.hasProducts_sourceSatakeReadings i hS' hG hM hL' hF' hH' z')
    (fun n => isKernelFunctor_kernelSheaves i hG hM n)
    (fun n => (nonempty_sheafLetters_source i hS' hG hM hL' hF' hK' hH' z' (k₁ n).choose_spec).some)
    (fun n => (nonempty_sheafLetters_induced i hS hG hM hL hF hK hH z (k₂ n).choose_spec).some)
    a₁ (fun n => have := a₂ n; Functor.instAdditiveComp ..)
    (F := fun n => hoPull (deRhamMap (losesDegreeι L' id W w)))
    (fun c => LetterKernels.isIsoLosing_iff i hG hM _ _ c) (S := fun V => Simple V.obj)
    (exists_simple_labels hA) (G := fun a => HasDegree a w) (fun _ _ hip ha => ha.of_retract hip)
    h𝒢 (fun {a} H h₀ h₁ => (H.exists_isIrreducibleLabel hψ h₀ h₁).elim fun _ hd =>
      h a hd.1 hd.2.1 hd.2.2 (h𝒢 H)) ha

end MainEquivalence.LabelWord

end
