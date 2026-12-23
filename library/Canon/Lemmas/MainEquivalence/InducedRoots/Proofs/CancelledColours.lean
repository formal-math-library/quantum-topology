import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.CancelledTurns
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.CorrespondingPairs
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.UnitTensors

/-!
# The trivial colour cancels

Comparisons of the colours of representations are equal if their products with the identity of the
trivial colour are.

## Main results

* `SatakeTheory.MainEquivalence.eq_of_isProduct_unit`,
  `SatakeTheory.MainEquivalence.eq_of_unit_isProduct`: the trivial colour on the right or on the left.
-/

universe u

open CategoryTheory AlgebraicGeometry SSet DerivedGeometry ClassicalLanglands InfinityCat
  LanglandsStatement LanglandsTheory LanglandsSpectral LanglandsStatement.HeckeActionOperad
  HopfAlgebra MonoidalCategory Opposite SatakeTheory SatakeTheory.CoarseFunctor SatakeTheory.Tori
  SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel
open LanglandsSpectral.RankOne (ColoursQCoh)
open _root_.MainEquivalence

noncomputable section

namespace SatakeTheory.MainEquivalence

open ColourComparison

variable {k H H' : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [CommRing H'] [HopfAlgebra k H'] [Algebra.FiniteType k H']
  [ConnectedSpace (PrimeSpectrum H')] {π : H →ₐc[k] H'} {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {L : StackLine (bunStack X (hopfGroup k H))}
  {L' R : StackLine (bunStack X (hopfGroup k H'))}
  (i : StackLine.Iso (L'.tensor (R.tensor R)) (L.pullback (bunHopfMap X π)))
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ} {χ' : RatioFamily.{u, u + 1} L'}
  {hχ' : IsDetRatio χ'} {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : BorelTorus k H' Λ} {Pd : BorelTorus k Hd (Module.Dual ℤ Λ)} {BM : Prestack k}
  {η : classifyingPoints k Hd ⟶ BM.obj}
  {S' : representationFamily X BM ⟶ (automorphicFamily k H' X : SSet.{u + 1})}
  (hH' : IsReductive k H') (hS' : IsSatakeMap P Pd η S')
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hM : leftFibrations (nerveMap (HeckeChain.toBase χ' hχ')))
  (hL' : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H') (X := X))))
  (hA' : IsCoCartesianFibration (globalAutomorphicFamily.proj χ' hχ'))
  (z : RepresentationsAlone hχ' S') [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  {K : SheafColours (indexFunctor (representationFamily.proj X BM)) (colourPullbacks hm)
    (labelledSpreads X BM) (firstLabels X BM) (secondLabels X BM)}
  (hK : K = (representationReading X BM hm).sheafColours rfl) {n : ℕ}
  {A B : ColoursQCoh hm ((labelledSpreads X BM).obj (op ⟨n, Fin.elim0⟩))}
  {c d : SheafComparison (z.readings (sourceSatakeReadings i hS'.1 hG hM hL' hA'))
    (z.readings (sourceSatakeReadings i hS'.1 hG hM hL' hA')) K K A B}

include hH' hK

/-- **The trivial colour cancels** on the right. -/
theorem eq_of_isProduct_unit {e} (hc : IsProduct c (ofMap _ (𝟙 (𝟙_ _))) e)
    (hd : IsProduct d (ofMap _ (𝟙 (𝟙_ _))) e) : c = d := by
  refine (exists_pairsBesideUnit i hG hM (surjective_elimLabels_id n)
    (elimLabels_comp_leftLabel id id)).elim fun J hJ => ?_
  refine hJ.elim fun ξ hJ => ?_
  refine hJ.elim fun W hJ => ?_
  refine hJ.1.elim fun β => ?_
  refine hJ.2.1.elim fun δ => ?_
  refine hJ.2.2.elim fun δ' => ?_
  refine (exists_isActionKernelClass hM (id ∘ elimLabels id id ∘ rightLabel n n)
    hS'.1.choose 1).elim fun f hf => ?_
  exact hc.eq_of_second (isEquivalence_pullImaged_of_isNodeBijective (i := i) hG hM)
    (ColourReadings.isRead_sourceSatakeReadings i hS'.1 hG hM hL' hA' hH' z)
    (splitsColours_representationFamily X BM) δ hd
    (fun ha hb _ _ hf hT hE => isUniversalArrow_joined_later i hH' hS' hG hM hL' hA' z hK hT hE hf
      ha hb β) (o := toOwnAction (elimLabels_comp_leftLabel id id)) rfl δ'
    (Φ := BasedFunctor.id _) fun hb hT => isClassOf_second_one i hG hM hL' hH' hS'
      (ColourReadings.isRead_sourceSatakeReadings i hS'.1 hG hM hL' hA' hH' z) _ hT _
        (K.obj_colour _) hb β (isClassOf_sheafLetter i hS'.1 hG hM hL' hA' hK z hf _) hf _

/-- **The trivial colour cancels** on the left. -/
theorem eq_of_unit_isProduct {e} (hc : IsProduct (ofMap _ (𝟙 (𝟙_ _))) c e)
    (hd : IsProduct (ofMap _ (𝟙 (𝟙_ _))) d e) : c = d := by
  refine (exists_pairsAfterUnit i hG hM (surjective_elimLabels_id n)
    (elimLabels_comp_rightLabel id id)).elim fun J hJ => ?_
  refine hJ.elim fun W hJ => ?_
  refine hJ.1.elim fun β => ?_
  refine hJ.2.elim fun δ' => ?_
  refine ((isPointEquivalence_imagedPairsPart i hG hM (isPointEquivalence_forgetKept (r := n) L'
    (id ∘ elimLabels id id ∘ leftLabel n n))).exists_lift
      ((J.comp (imagedPairsPart i hG hM (toJointAction _))).comp
        (imagedPairsPart i hG hM (keptOfPair _ _ id)))).elim fun ξ hξ => ?_
  refine hξ.elim fun δ => ?_
  refine (exists_isActionKernelClass hM (id ∘ elimLabels id id ∘ leftLabel n n)
    hS'.1.choose 1).elim fun f hf => ?_
  exact hc.eq_of_first (isEquivalence_pullImaged_of_isNodeBijective (i := i) hG hM)
    (ColourReadings.isRead_sourceSatakeReadings i hS'.1 hG hM hL' hA' hH' z)
    (splitsColours_representationFamily X BM) δ hd
    (fun ha hb _ _ hf hT hE => isUniversalArrow_joined_first i hH' hS' hG hM hL' hA' z hK hT hE hf
      ha hb β) (o := toOwnAction (elimLabels_comp_rightLabel id id)) rfl δ'
    (Φ := BasedFunctor.id _) fun ha hT => isClassOf_first_one i hG hM hL' hH' hS'
      (ColourReadings.isRead_sourceSatakeReadings i hS'.1 hG hM hL' hA' hH' z) _ hT _
        (K.obj_colour _) ha β (isClassOf_sheafLetter i hS'.1 hG hM hL' hA' hK z hf _) hf _

end SatakeTheory.MainEquivalence

end
