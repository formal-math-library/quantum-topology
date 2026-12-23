import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.GroupLetters
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.SatakeColours

/-!
# The letters of sheaves are kernels

Sheaves on the tuples of points of a curve with values in the dual group are colours.  At the chains
of a Levi subgroup and the chains that they induce, their letters are the kernels of their actions.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_sheafLetters_source`: sheaves for the Levi subgroup.
* `SatakeTheory.MainEquivalence.nonempty_sheafLetters_induced`: sheaves for the group.
-/

universe u

open CategoryTheory AlgebraicGeometry SSet DerivedGeometry ClassicalLanglands InfinityCat
  LanglandsStatement LanglandsTheory LanglandsSpectral LanglandsStatement.HeckeActionOperad
  HopfAlgebra SatakeTheory SatakeTheory.CoarseFunctor SatakeTheory.Tori
open InfinityCat.SegalFibration (mapHo)
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open LanglandsTheory.RanTuples (Labels)
open MainEquivalence (IsActionKernel inducedFibre)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- Functors that are equal are isomorphic over identities. -/
theorem exists_iso_over_of_eq {𝒜 ℬ 𝒳 𝒟 : Type*} [Category* 𝒜] [Category* ℬ] [Category* 𝒳]
    [Category* 𝒟] {T : 𝒜 ⥤ ℬ} {c : ℬ ⥤ 𝒳} {P : 𝒳 ⥤ 𝒟} {Y : 𝒟}
    (hc : ∀ {A B} (f : A ⟶ B), P.IsHomLift (𝟙 Y) (c.map f)) {V : 𝒜 ⥤ 𝒳} (e : T ⋙ c = V) :
    ∃ j : T ⋙ c ≅ V, ∀ M, P.IsHomLift (𝟙 Y) (j.hom.app M) := by
  subst e
  exact ⟨Iso.refl _, fun M => cast (congrArg (P.IsHomLift _) (c.map_id _)) (hc (𝟙 (T.obj M)))⟩

section

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  {W : Prestack k} {K : SheafColours (indexFunctor (representationFamily.proj X W))
    (colourPullbacks hm) (labelledSpreads X W) (firstLabels X W) (secondLabels X W)}

/-- The colours of sheaves in the family of representations, on homotopy categories. -/
theorem exists_sheafColours_iso (hK : K = (representationReading X W hm).sheafColours rfl) (n : ℕ) :
    ∃ j : toColours hm _ ⋙ K.colour ⟨n, Fin.elim0⟩ ≅
        mapHo (fromSpreadSheaves X W n ≫ (fibre _ _).ι),
      ∀ M, (indexFunctor (representationFamily.proj X W)).IsHomLift
        (𝟙 (heckeObject.{u + 1} n).points) (j.hom.app M) :=
  exists_iso_over_of_eq (fun f => K.isHomLift_map f) (by
    subst hK
    exact toColours_comp_sheafColour X W hm n)

end

variable {k H H' : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [CommRing H'] [HopfAlgebra k H'] [Algebra.FiniteType k H']
  {π : H →ₐc[k] H'} {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {L' R : StackLine (bunStack X (hopfGroup k H'))}
  (i : StackLine.Iso (L'.tensor (R.tensor R)) (L.pullback (bunHopfMap X π)))
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ} {χ' : RatioFamily.{u, u + 1} L'}
  {hχ' : IsDetRatio χ'} {BG BM : Prestack k}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {S' : representationFamily X BM ⟶ (automorphicFamily k H' X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)
  (hS' : PreservesValuesAndColimits (representationFamily.proj X BM)
    (automorphicFamily.proj k H' X) S')
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hM : leftFibrations (nerveMap (HeckeChain.toBase χ' hχ')))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hL' : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H') (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
  (hA' : IsCoCartesianFibration (globalAutomorphicFamily.proj χ' hχ')) {n : ℕ}
  [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  {K : SheafColours (indexFunctor (representationFamily.proj X BG)) (colourPullbacks hm)
    (labelledSpreads X BG) (firstLabels X BG) (secondLabels X BG)}
  (hK : K = (representationReading X BG hm).sheafColours rfl)
  {K' : SheafColours (indexFunctor (representationFamily.proj X BM)) (colourPullbacks hm)
    (labelledSpreads X BM) (firstLabels X BM) (secondLabels X BM)}
  (hK' : K' = (representationReading X BM hm).sheafColours rfl)

include hK' in
/-- **The letters of sheaves for the Levi subgroup** are their kernels. -/
theorem nonempty_sheafLetters_source [ConnectedSpace (PrimeSpectrum H')] (hH' : IsReductive k H')
    (z : RepresentationsAlone hχ' S')
    {𝒦 : sheafColours (spreadPrestack X BM (Labels.{u} n)) ⥤
      StableHomotopy (isStableCategory_qcoh (labelsActionFibre L' (id : Fin (n + 1) → _)).deRham)}
    (h𝒦 : IsActionKernel hS'.choose hM id 𝒦) :
    Nonempty (LetterKernels (z.readings (sourceSatakeReadings i hS' hG hM hL' hA'))
      (K'.colour ⟨n, Fin.elim0⟩) 𝒦 (kernelSheaves i hG hM n)) :=
  (exists_sheafColours_iso hK' n).elim fun j hj => nonempty_letterKernels_source i hS' hG hM hL' hA'
    hm z (ColourReadings.isRead_sourceSatakeReadings i hS' hG hM hL' hA' hH' z)
      (fun f => K'.isHomLift_map f) j hj h𝒦

include hK in
/-- **The letters of sheaves for the group** are the inverse images of their kernels on the chains
of the Levi subgroup. -/
theorem nonempty_sheafLetters_induced [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
    (z : RepresentationsAlone hχ S)
    {𝒦 : sheafColours (spreadPrestack X BG (Labels.{u} n)) ⥤
      StableHomotopy (isStableCategory_qcoh (labelsActionFibre L (id : Fin (n + 1) → _)).deRham)}
    (h𝒦 : IsActionKernel hS.choose hG id 𝒦) :
    Nonempty (LetterKernels (z.readings (inducedSatakeReadings i hS hG hM hL hA))
      (K.colour ⟨n, Fin.elim0⟩) (𝒦 ⋙ hoPull (deRhamMap (inducedFibre i _)))
        (kernelSheaves i hG hM n)) :=
  (exists_sheafColours_iso hK n).elim fun j hj => nonempty_letterKernels_induced i hS hG hM hL hA hm
    z (ColourReadings.isRead_inducedSatakeReadings i hS hG hM hL hA hH z)
      (fun f => K.isHomLift_map f) j hj h𝒦

end SatakeTheory.MainEquivalence

end
