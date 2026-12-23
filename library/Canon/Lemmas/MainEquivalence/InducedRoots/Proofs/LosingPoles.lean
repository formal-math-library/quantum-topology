import Canon.Lemmas.MainEquivalence.HighestParts.Proofs.UnipotentCharacters
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.CorrespondingPairs
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.LosingKernelPairs
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.LosingTensors
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.SheafDegrees
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.SheafLetters
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.KernelsOfSheaves
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.HomotopyColours

/-!
# Products of maps of kernels and the degrees of the kernels

Let `M` be a Levi subgroup of a reductive group `G`.  Maps from kernels of sheaves for `M` to those
of sheaves for `G`, on the chains of bundles of `M`, have products.  Let the kernels for `M` live on
the chains that lose given degrees, and let those for `G` have poles of at most these orders.  If
the factors are isomorphisms where their degrees are lost, then the product is one where the sum is
lost.

## Main result

* `MainEquivalence.isIso_hoPull_tensor_of_losses`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra DerivedGeometry InfinityCat MonoidalCategory
  LanglandsStatement LanglandsSpectral LanglandsTheory SSet SatakeTheory SatakeTheory.MainEquivalence
  SatakeTheory.CoarseFunctor ClassicalLanglands SatakeTheory.Tori SatakeTheory.HeckeKernel
  LanglandsStatement.HeckeActionOperad
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open LanglandsTheory.RanTuples (Labels)
open SatakeTheory.Parabolic (fixedIdeal innerAction)

namespace MainEquivalence

variable {k H H' Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [CommRing H'] [HopfAlgebra k H']
  [Algebra.FiniteType k H'] [ConnectedSpace (PrimeSpectrum H')] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : IsReductive k H) (hH' : IsReductive k H')
  -- the Levi subgroup
  {P : Pinning k H Λ} {P' : Pinning k H' Λ} {μ : Λ →+ ℤ} (hμ : P.IsDominant μ) {p : H →ₐc[k] H'}
  (hp : Function.Surjective p) (hker : RingHom.ker p = fixedIdeal (innerAction P.torus) μ)
  (hP : P'.torus.comp p = P.torus) (hpos : P'.positiveRoots = {α ∈ P.positiveRoots | μ α = 0})
  {BG BM : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {S' : representationFamily X BM ⟶ (automorphicFamily k H' X : SSet.{u + 1})}
  {hS : PreservesValuesAndColimits (representationFamily.proj X BG) (automorphicFamily.proj k H X)
    S}
  {hS' : PreservesValuesAndColimits (representationFamily.proj X BM)
    (automorphicFamily.proj k H' X) S'}
  -- the lines
  {L : StackLine (bunStack X (hopfGroup k H))} {L' R : StackLine (bunStack X (hopfGroup k H'))}
  {i : StackLine.Iso (L'.tensor (R.tensor R)) (L.pullback (bunHopfMap X p))}
  {χ : RatioFamily.{u, u + 1} L} {χ' : RatioFamily.{u, u + 1} L'} {hχ : IsDetRatio χ}
  {hχ' : IsDetRatio χ'} {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {hG' : leftFibrations (nerveMap (HeckeChain.toBase χ' hχ'))}
  {hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X)))}
  {hL' : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H') (X := X)))}
  {hF : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ)}
  {hF' : IsCoCartesianFibration (globalAutomorphicFamily.proj χ' hχ')}
  {z : RepresentationsAlone hχ S} {z' : RepresentationsAlone hχ' S'}
  -- the degree of a chain
  {W : FDComod.{u, u} k H'} (hW : Module.finrank k W = 1)
  (hW' : FDComod.weightSpace P'.torus W (P.twoRho - P'.twoRho) = ⊤)
  -- the colours of sheaves and their kernels
  [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  {K : SheafColours (indexFunctor (representationFamily.proj X BG)) (colourPullbacks hm)
    (labelledSpreads X BG) (firstLabels X BG) (secondLabels X BG)}
  (hK : K = (representationReading X BG hm).sheafColours rfl)
  {K' : SheafColours (indexFunctor (representationFamily.proj X BM)) (colourPullbacks hm)
    (labelledSpreads X BM) (firstLabels X BM) (secondLabels X BM)}
  (hK' : K' = (representationReading X BM hm).sheafColours rfl)
  {𝒦 : sheafColours (spreadPrestack X BG (Labels.{u} 0)) ⥤
    StableHomotopy (isStableCategory_qcoh (labelsActionFibre L (id : Fin 1 → Fin 1)).deRham)}
  {𝒦' : sheafColours (spreadPrestack X BM (Labels.{u} 0)) ⥤
    StableHomotopy (isStableCategory_qcoh (labelsActionFibre L' (id : Fin 1 → Fin 1)).deRham)}
  (l' : LetterKernels (z'.readings (sourceSatakeReadings i hS' hG hG' hL' hF'))
    (K'.colour ⟨0, Fin.elim0⟩) 𝒦' (kernelSheaves i hG hG' 0))
  (l : LetterKernels (z.readings (inducedSatakeReadings i hS hG hG' hL hF))
    (K.colour ⟨0, Fin.elim0⟩) (𝒦 ⋙ hoPull (deRhamMap (inducedFibre i _)))
      (kernelSheaves i hG hG' 0))

include hH hH' hμ hp hker hP hpos hW hW' hK hK' in
/-- **Products of maps of kernels** that are isomorphisms where given degrees are lost are
isomorphisms where their sum is lost, if these are the degrees of the kernels. -/
theorem isIso_hoPull_tensor_of_losses {v w : ℤ}
    {A' B' : sheafColours (spreadPrestack X BM (Labels.{u} 0))}
    {A B : sheafColours (spreadPrestack X BG (Labels.{u} 0))}
    (hA' : HasLosses hG' hS'.choose A' W v) (hB' : HasLosses hG' hS'.choose B' W w)
    (hA : HasSheafPoles hG hS.choose A P (P.twoRho - P'.twoRho) fun _ => v)
    (hB : HasSheafPoles hG hS.choose B P (P.twoRho - P'.twoRho) fun _ => w)
    {f : 𝒦'.obj A' ⟶ (𝒦 ⋙ hoPull (deRhamMap (inducedFibre i _))).obj A}
    {g : 𝒦'.obj B' ⟶ (𝒦 ⋙ hoPull (deRhamMap (inducedFibre i _))).obj B}
    {t : 𝒦'.obj (A' ⊗ B') ⟶ (𝒦 ⋙ hoPull (deRhamMap (inducedFibre i _))).obj (A ⊗ B)}
    (ht : ∀ {c : SheafComparison _ _ K' K A' A} {c' : SheafComparison _ _ K' K B' B} {d},
      ColourComparison.IsProduct c c' d →
        LetterKernels.kernelMap (isKernelFunctor_kernelSheaves i hG hG' 0) l' l c = f →
        LetterKernels.kernelMap (isKernelFunctor_kernelSheaves i hG hG' 0) l' l c' = g →
          t = LetterKernels.kernelMap (isKernelFunctor_kernelSheaves i hG hG' 0) l' l d)
    (hf : IsIso ((hoPull (deRhamMap (losesDegreeι L' id W v))).map f))
    (hg : IsIso ((hoPull (deRhamMap (losesDegreeι L' id W w))).map g)) :
    IsIso ((hoPull (deRhamMap (losesDegreeι L' id W (v + w)))).map t) := by
  obtain ⟨V, v₀, ξ, hV, hVξ, hv₀, hξv, hξ, hlt, hV₁⟩ :=
    exists_simple_coact_eq hH hH' hμ hp hker hP hpos hW hW'
  obtain ⟨𝒦₁, h₁⟩ := exists_isActionKernel hS'.choose hG' (sameLabels 0 ∘ leftLabel 0 0) hL'
  obtain ⟨𝒦₂, h₂⟩ := exists_isActionKernel hS'.choose hG' (sameLabels 0 ∘ rightLabel 0 0) hL'
  obtain ⟨𝒦₃, h₃⟩ := exists_isActionKernel hS.choose hG (sameLabels 0 ∘ leftLabel 0 0) hL
  obtain ⟨𝒦₄, h₄⟩ := exists_isActionKernel hS.choose hG (sameLabels 0 ∘ rightLabel 0 0) hL
  have hP₁ : (z'.readings (sourceSatakeReadings i hS' hG hG' hL' hF')).HasProducts :=
    ColourReadings.hasProducts_sourceSatakeReadings i hS' hG hG' hL' hF' hH' z'
  exact ColourComparison.isIso_hoPull_tensor hG hG'
    (isEquivalence_pullImaged_of_isNodeBijective (i := i) hG hG')
    (ColourReadings.isRead_sourceSatakeReadings i hS' hG hG' hL' hF' hH' z')
    (ColourReadings.isRead_inducedSatakeReadings i hS hG hG' hL hF hH z) hP₁
    (splitsColours_representationFamily X BM) (splitsColours_representationFamily X BG) l' l ht
    (fun hT hJ ha hb ht => isUniversalLosing_source hH hH' hp i hS' hG hG' hL' hF' hK' _
      (surjective_sameLabels 0) hW z' (h₁.isActionKernelClass hL' A')
      (h₂.isActionKernelClass hL' B') (fun x hx hx' => by_contra fun hf => hx (hA' h₁ hx' hf))
      (fun x hx hx' => by_contra fun hf => hx (hB' h₂ hx' hf)) ha hb ht hT hJ)
    (fun hT hJ ha hb ht => isUniversalLosing_induced hH hH' hp i hS hG hG' hL hF hK _
      (surjective_sameLabels 0) hW hμ hker hpos hv₀ hξv hξ hlt hV₁ (Module.finBasis k V) z
      (h₃.isActionKernelClass hL A) (h₄.isActionKernelClass hL B) (Fin.sum_univ_one _)
      (Fin.sum_univ_one _) (hA h₃ hV hVξ _) (hB h₄ hV hVξ _) ha hb ht hT hJ) hf hg

end MainEquivalence

end
