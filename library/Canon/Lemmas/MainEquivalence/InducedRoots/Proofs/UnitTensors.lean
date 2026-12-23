import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ComparedProducts
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.LetterClasses
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.TensorTurns
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.UnitLetters
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.TrivialJoins

/-!
# Products with the trivial colour

A colour and the trivial one act on the module in turn.  Their product is a universal arrow from the
pair of their sheaves.  Where the trivial colour changes nothing, it is the tensor product of these
sheaves.

## Main results

* `SatakeTheory.MainEquivalence.isUniversalArrow_joined_later`: the trivial colour acts second.
* `SatakeTheory.MainEquivalence.isUniversalArrow_joined_first`: it acts first.
-/

universe u

open CategoryTheory AlgebraicGeometry SSet DerivedGeometry ClassicalLanglands InfinityCat
  LanglandsStatement LanglandsTheory LanglandsSpectral LanglandsStatement.HeckeActionOperad
  HopfAlgebra SatakeTheory SatakeTheory.CoarseFunctor SatakeTheory.Tori MonoidalCategory
open InfinityCat.Operators (IsUniversalArrow)
open _root_.MainEquivalence

noncomputable section

namespace SatakeTheory.MainEquivalence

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
  {K' : SheafColours (indexFunctor (representationFamily.proj X BM)) (colourPullbacks hm)
    (labelledSpreads X BM) (firstLabels X BM) (secondLabels X BM)}
  (hK' : K' = (representationReading X BM hm).sheafColours rfl) {n r t : ℕ}
  {q : Fin (n + r + 1 + 1) → Fin (t + 1)} {hq : Function.Surjective q} {T K} {B} (hT hK)
  {a : T ⟶ K}
  (ha : (indexFunctor (representationFamily.proj X BM)).IsStronglyCocartesian (pairJoin q hq) a)
  {S : ClassicalPrestack k}
  {j : S.toBasedCategory ⥤ᵇ (imagedPairs i hG hM (joinedAction (pairJoin q hq))).toBasedCategory}

include hH' hK'

/-- **The product with the trivial colour**, which acts second, is the tensor product where this
colour changes nothing. -/
theorem isUniversalArrow_joined_later {a₁ : T ⟶ (K'.colour ⟨n, Fin.elim0⟩).obj B}
    {a₂ : T ⟶ (K'.colour ⟨r, Fin.elim0⟩).obj (𝟙_ _)}
    (ha₁ : (indexFunctor (representationFamily.proj X BM)).IsStronglyCocartesian (keepFirst n r) a₁)
    (ha₂ : (indexFunctor (representationFamily.proj X BM)).IsStronglyCocartesian
      (actFirstMap n r).points a₂)
    {V : S.toBasedCategory ⥤ᵇ (droppedPairs L' r (id ∘ q ∘ rightLabel n r)).toBasedCategory}
    (β : ((j.comp (imagedCurve i hG hM _)).comp (turnTransport L' q hq)).comp
      (laterOfPair L' q hq id) ⟶ V.comp (colouredSection L' r _)) :
    IsUniversalArrow (valuePositions S.deRham) ((restrictImaged j).map
      ((z.readings (sourceSatakeReadings i hS'.1 hG hM hL' hA')).joined hT hK ha.toIsHomLift)) := by
  have hj := actionDisc_obj_mem_agreeing (hG := hM) hL' β
  let B' : sheafColours (spreadPrestack X BM (LanglandsTheory.RanTuples.Labels.{u} n)) := B
  refine (exists_isActionKernelClass hM (id ∘ q ∘ leftLabel n r) hS'.1.choose
    (toSkeleton B')).elim fun f hf => ?_
  refine (exists_isActionKernelClass hM (id ∘ q ∘ rightLabel n r) hS'.1.choose 1).elim
    fun f' hf' => ?_
  exact isUniversalArrow_restrict_joined hG hM hq
    (ColourReadings.isRead_sourceSatakeReadings i hS'.1 hG hM hL' hA' hH' z)
    (ColourReadings.hasProducts_sourceSatakeReadings i hS'.1 hG hM hL' hA' hH' z) hT
    (K'.obj_colour _) (K'.obj_colour _) hK ha₁ ha₂ ha j
    (isClassOf_sheafLetter i hS'.1 hG hM hL' hA' hK' z hf _)
    (isClassOf_sheafLetter i hS'.1 hG hM hL' hA' hK' z hf' _)
    fun hζ h => hf.isIso_map_later hL' hH' hS' hf' hζ h hj

/-- **The product with the trivial colour**, which acts first, is the tensor product where this
colour changes nothing. -/
theorem isUniversalArrow_joined_first {a₁ : T ⟶ (K'.colour ⟨n, Fin.elim0⟩).obj (𝟙_ _)}
    {a₂ : T ⟶ (K'.colour ⟨r, Fin.elim0⟩).obj B}
    (ha₁ : (indexFunctor (representationFamily.proj X BM)).IsStronglyCocartesian (keepFirst n r) a₁)
    (ha₂ : (indexFunctor (representationFamily.proj X BM)).IsStronglyCocartesian
      (actFirstMap n r).points a₂)
    {V : S.toBasedCategory ⥤ᵇ (droppedPairs L' n (id ∘ q ∘ leftLabel n r)).toBasedCategory}
    (β : ((j.comp (imagedCurve i hG hM _)).comp (turnTransport L' q hq)).comp
      (firstOfPair L' q hq id) ⟶ V.comp (colouredSection L' n _)) :
    IsUniversalArrow (valuePositions S.deRham) ((restrictImaged j).map
      ((z.readings (sourceSatakeReadings i hS'.1 hG hM hL' hA')).joined hT hK ha.toIsHomLift)) := by
  have hj := actionDisc_obj_mem_agreeing (hG := hM) hL' β
  let B' : sheafColours (spreadPrestack X BM (LanglandsTheory.RanTuples.Labels.{u} r)) := B
  refine (exists_isActionKernelClass hM (id ∘ q ∘ leftLabel n r) hS'.1.choose 1).elim
    fun f hf => ?_
  refine (exists_isActionKernelClass hM (id ∘ q ∘ rightLabel n r) hS'.1.choose
    (toSkeleton B')).elim fun f' hf' => ?_
  exact isUniversalArrow_restrict_joined hG hM hq
    (ColourReadings.isRead_sourceSatakeReadings i hS'.1 hG hM hL' hA' hH' z)
    (ColourReadings.hasProducts_sourceSatakeReadings i hS'.1 hG hM hL' hA' hH' z) hT
    (K'.obj_colour _) (K'.obj_colour _) hK ha₁ ha₂ ha j
    (isClassOf_sheafLetter i hS'.1 hG hM hL' hA' hK' z hf _)
    (isClassOf_sheafLetter i hS'.1 hG hM hL' hA' hK' z hf' _)
    fun hζ h => hf.isIso_map_first hL' hH' hS' hf' hζ h hj

end SatakeTheory.MainEquivalence

end
