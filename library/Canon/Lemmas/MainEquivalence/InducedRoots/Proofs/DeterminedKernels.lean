import Canon.Lemmas.MainEquivalence.Hecke.Proofs.AgreeingComparisons
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.CancelledColours
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.ChangedLabels
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.CorrespondingPairs
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.KernelsAlongOperations

/-!
# Comparisons of sheaves of two groups are determined where labels are changed

Let `M` be a Levi subgroup of a reductive group `G`.  Sheaves for the dual groups are colours, which
are read at the chains for `M` and the chains for `G` that they induce.  The maps between the
kernels of the sheaves for `M` have products.  So comparisons of the two kinds of colours are
determined where labels are changed.

## Main results

* `SatakeTheory.MainEquivalence.exists_sheafTensor`: products of maps of kernels.
* `SatakeTheory.MainEquivalence.eq_of_commutes_kernels`: comparisons where labels are changed.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory HopfAlgebra DerivedGeometry
  InfinityCat LanglandsStatement LanglandsSpectral LanglandsTheory SSet SatakeTheory Opposite
  SatakeTheory.HeckeKernel SatakeTheory.Tori LanglandsTheory.Hecke SatakeTheory.CoarseFunctor
  LanglandsStatement.HeckeActionOperad ClassicalLanglands
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open LanglandsTheory.RanTuples (Labels)
open LanglandsSpectral.RankOne (ColoursQCoh)
open MainEquivalence (toWholeAction)

namespace SatakeTheory.MainEquivalence

variable {k H H' : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [CommRing H'] [HopfAlgebra k H'] [Algebra.FiniteType k H']
  [ConnectedSpace (PrimeSpectrum H')] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (hH' : IsReductive k H') {p : H →ₐc[k] H'} {A' Λ : Type u}
  [CommRing A'] [HopfAlgebra k A'] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {B : BorelTorus k H' Λ} {Bd : BorelTorus k A' (Module.Dual ℤ Λ)} {BG BM : Prestack k}
  {η : classifyingPoints k A' ⟶ BM.obj}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {S' : representationFamily X BM ⟶ (automorphicFamily k H' X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)
  (hS' : IsSatakeMap B Bd η S')
  {L : StackLine (bunStack X (hopfGroup k H))} {L' R : StackLine (bunStack X (hopfGroup k H'))}
  (i : StackLine.Iso (L'.tensor (R.tensor R)) (L.pullback (bunHopfMap X p)))
  {χ : RatioFamily.{u, u + 1} L} {χ' : RatioFamily.{u, u + 1} L'} {hχ : IsDetRatio χ}
  {hχ' : IsDetRatio χ'} (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hM : leftFibrations (nerveMap (HeckeChain.toBase χ' hχ')))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hL' : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H') (X := X))))
  (hF : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
  (hF' : IsCoCartesianFibration (globalAutomorphicFamily.proj χ' hχ'))
  (z : RepresentationsAlone hχ S) (z' : RepresentationsAlone hχ' S') {n : ℕ}
  [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  {K' : SheafColours (indexFunctor (representationFamily.proj X BM)) (colourPullbacks hm)
    (labelledSpreads X BM) (firstLabels X BM) (secondLabels X BM)}
  (hK' : K' = (representationReading X BM hm).sheafColours rfl)
  {𝒦' : sheafColours (spreadPrestack X BM (Labels.{u} n)) ⥤
    StableHomotopy (isStableCategory_qcoh (labelsActionFibre L' (id : Fin (n + 1) → _)).deRham)}
  (l' : LetterKernels (z'.readings (sourceSatakeReadings i hS'.1 hG hM hL' hF'))
    (K'.colour ⟨n, Fin.elim0⟩) 𝒦' (kernelSheaves i hG hM n))

include hH' hK'

/-- **The maps between the kernels of sheaves have products.** -/
theorem exists_sheafTensor : ∃ m : ValueTensor 𝒦', ∀ {A B A' B'}
    {c : SheafComparison (z'.readings (sourceSatakeReadings i hS'.1 hG hM hL' hF'))
      (z'.readings (sourceSatakeReadings i hS'.1 hG hM hL' hF')) K' K' A B}
    {c' : SheafComparison (z'.readings (sourceSatakeReadings i hS'.1 hG hM hL' hF'))
      (z'.readings (sourceSatakeReadings i hS'.1 hG hM hL' hF')) K' K' A' B'} {d},
    ColourComparison.IsProduct c c' d → m.tensor
      (LetterKernels.kernelMap (isKernelFunctor_kernelSheaves i hG hM n) l' l' c)
        (LetterKernels.kernelMap (isKernelFunctor_kernelSheaves i hG hM n) l' l' c') =
          LetterKernels.kernelMap (isKernelFunctor_kernelSheaves i hG hM n) l' l' d :=
  ColourComparison.exists_valueTensor
    (fun o ho => isEquivalence_pullImaged_of_isNodeBijective (i := i) hG hM o ho)
    (ColourReadings.isRead_sourceSatakeReadings i hS'.1 hG hM hL' hF' hH' z')
    (ColourReadings.hasProducts_sourceSatakeReadings i hS'.1 hG hM hL' hF' hH' z')
    (splitsColours_representationFamily X BM) (isKernelFunctor_kernelSheaves i hG hM n)
    (hasTuples_representationFamily X BM) hK' l'
    (eq_of_unit_isProduct i hH' hS' hG hM hL' hF' z' hK')
    (eq_of_isProduct_unit i hH' hS' hG hM hL' hF' z' hK')

variable [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {K : SheafColours (indexFunctor (representationFamily.proj X BG)) (colourPullbacks hm)
    (labelledSpreads X BG) (firstLabels X BG) (secondLabels X BG)}
  {𝒦 : sheafColours (spreadPrestack X BG (Labels.{u} n)) ⥤
    StableHomotopy (isStableCategory_qcoh (labelsActionFibre L' (id : Fin (n + 1) → _)).deRham)}
  (l : LetterKernels (z.readings (inducedSatakeReadings i hS hG hM hL hF))
    (K.colour ⟨n, Fin.elim0⟩) 𝒦 (kernelSheaves i hG hM n))
  {C : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C] [TensorCat.IsSemisimple C]
  [MonoidalCategory C] [MonoidalPreadditive C]
  (V : C ⥤ ColoursQCoh hm ((labelledSpreads X BM).obj (op ⟨n, Fin.elim0⟩))) [V.Monoidal]
  [(V ⋙ 𝒦').Additive]

include hH l' l

/-- **Comparisons of sheaves are determined where labels are changed**, if the sheaf for `M` is the
value of an object of a semisimple category, and the kernel of the sheaf for `G` has a map `t` from
that of another object, with an inverse `τ` on the maps in question. -/
theorem eq_of_commutes_kernels {m : ℕ}
    {s : (⟨n, Fin.elim0⟩ : NewLabels.{u + 1} 0) ⟶ ⟨m, Fin.elim0⟩}
    (h : ∀ (U : C) [Simple U], IsEmpty (U ≅ 𝟙_ C) →
      ∀ g : 𝒦'.obj (V.obj (𝟙_ C)) ⟶ 𝒦'.obj (V.obj U), g = 0)
    (h₁ : ∀ r : 𝒦'.obj (V.obj (𝟙_ C)) ⟶ 𝒦'.obj (V.obj (𝟙_ C)),
      (hoPull (deRhamMap (rootedCurveTransport L' (toOwnLabels s ≫ toWholeAction n)))).map r = 0 →
        r = 0) {U U' : C} [HasRightDual U]
    {A : ColoursQCoh hm ((labelledSpreads X BM).obj (op ⟨n, Fin.elim0⟩))} (j : A ≅ V.obj U)
    {T : ColoursQCoh hm ((labelledSpreads X BG).obj (op ⟨n, Fin.elim0⟩))}
    {t : 𝒦'.obj (V.obj U') ⟶ 𝒦.obj T} {τ} (hτ : t ≫ τ = 𝟙 _)
    (hτ' : ∀ g : 𝒦'.obj (V.obj U) ⟶ _, g ≫ τ ≫ t = g)
    {c d : SheafComparison (z'.readings (sourceSatakeReadings i hS'.1 hG hM hL' hF'))
      (z.readings (inducedSatakeReadings i hS hG hM hL hF)) K' K A T} {S₁ S₂} {t₁ : _ ⟶ S₁}
    {t₂ : _ ⟶ S₂} (ht₁ : (indexFunctor (representationFamily.proj X BM)).IsStronglyCocartesian
      (NewLabels.colour.map s) t₁)
    (ht₂ : (indexFunctor (representationFamily.proj X BG)).IsStronglyCocartesian
      (NewLabels.colour.map s) t₂) {e} (hc : c.Commutes e t₁ t₂) (hd : d.Commutes e t₁ t₂) :
    c = d := by
  refine (exists_sheafTensor hH' hS' i hG hM hL' hF' z' hK' l').elim fun N hN => ?_
  exact ColourComparison.eq_of_commutes
    (fun o ho => isEquivalence_pullImaged_of_isNodeBijective (i := i) hG hM o ho)
    (ColourReadings.isRead_sourceSatakeReadings i hS'.1 hG hM hL' hF' hH' z')
    (ColourReadings.isRead_inducedSatakeReadings i hS hG hM hL hF hH z)
    (ColourReadings.hasProducts_sourceSatakeReadings i hS'.1 hG hM hL' hF' hH' z')
    (changesLabels_satakeReadings hS hG hL hF (PairedChain.toSecond_comp _) hH z)
    (splitsColours_representationFamily X BM) s (isKernelFunctor_kernelSheaves i hG hM n)
    (R := hoPull (deRhamMap (rootedCurveTransport L' (toOwnLabels s ≫ toWholeAction n))))
    (map_kernelSheaves_eq_iff i hG hM (toOwnLabels s)) l' hN l V h h₁ j hτ hτ' ht₁ ht₂ hc hd

end SatakeTheory.MainEquivalence

end
