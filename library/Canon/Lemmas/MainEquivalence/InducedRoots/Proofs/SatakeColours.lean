import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.AloneModules
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.AloneProducts
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.ComparedFamilies
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.KeptRepresentations

/-!
# Readings of representations as colours

Representations without a module are read at objects that a functor carries to chains.  These
readings have the properties of readings of colours.  In particular this holds for the
representations of a group and for those of a Levi subgroup, at the pairs of chains of the two.

## Main results

* `SatakeTheory.MainEquivalence.ColourReadings.isRead_satakeReadings`: any objects.
* `SatakeTheory.MainEquivalence.ColourReadings.isRead_sourceSatakeReadings`: the Levi subgroup.
* `SatakeTheory.MainEquivalence.ColourReadings.isRead_inducedSatakeReadings`: the group.
* `SatakeTheory.MainEquivalence.ColourReadings.hasProducts_sourceSatakeReadings`: products for the
  Levi subgroup.
-/

universe u

open CategoryTheory AlgebraicGeometry SSet DerivedGeometry ClassicalLanglands HopfAlgebra
  InfinityCat LanglandsStatement LanglandsTheory
open SatakeTheory.Tori (bunHopfMap)

namespace SatakeTheory.MainEquivalence

section General

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ} {BG : Prestack k}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
  {Q : Type (u + 1)} [Category.{u} Q] {q : Q ⥤ HeckeOperationWithAlgebra k}
  {hlift : ∀ (a : Q) {d : HeckeOperationWithAlgebra k} (f : q.obj a ⟶ d),
    ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {F : Q ⥤ HeckeChain χ hχ} (hF : F ⋙ HeckeChain.toBase χ hχ = q)

/-- **Representations alone are read as colours.** -/
theorem ColourReadings.isRead_satakeReadings (hH : IsReductive k H)
    (z : RepresentationsAlone hχ S) :
    ColourReadings.IsRead (z.readings (satakeReadings hS hG hL hA hlift hfac hF)) where
  keepsSelections := ImagedReadings.KeepsSelections.comap z.alone z.isHomLift_toHecke
    ((keepsLifts_satakeValues hχ hS hG hL hA).keepsSelections
      (ImagedReadings.keepsSelections_ofFamily _ _ _ _ _))
  existsUnique_module _ _ v _ f := existsUnique_read_alone hS hG hL hA hF hH z v f
  isIso_read _ _ _ a ha _ _ hj v w f e := isIso_read_alone hS hG hL hA hF hH z a ha hj v w f e

end General

variable {k H H' : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [CommRing H'] [HopfAlgebra k H'] [Algebra.FiniteType k H']
  {π : H →ₐc[k] H'} {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {L : StackLine (bunStack X (hopfGroup k H))}
  {L' R : StackLine (bunStack X (hopfGroup k H'))}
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
  (hA' : IsCoCartesianFibration (globalAutomorphicFamily.proj χ' hχ'))

/-- **Representations for a Levi subgroup are read as colours** at the pairs of chains. -/
theorem ColourReadings.isRead_sourceSatakeReadings [ConnectedSpace (PrimeSpectrum H')]
    (hH' : IsReductive k H') (z : RepresentationsAlone hχ' S') :
    ColourReadings.IsRead (z.readings (sourceSatakeReadings i hS' hG hM hL' hA')) :=
  isRead_satakeReadings hS' hM hL' hA' rfl hH' z

/-- **Representations for the group are read as colours** at the pairs of chains. -/
theorem ColourReadings.isRead_inducedSatakeReadings [ConnectedSpace (PrimeSpectrum H)]
    (hH : IsReductive k H) (z : RepresentationsAlone hχ S) :
    ColourReadings.IsRead (z.readings (inducedSatakeReadings i hS hG hM hL hA)) :=
  isRead_satakeReadings hS hG hL hA (PairedChain.toSecond_comp _) hH z

/-- **Products of representations for a Levi subgroup** are read as universal arrows at the pairs of
chains. -/
theorem ColourReadings.hasProducts_sourceSatakeReadings [ConnectedSpace (PrimeSpectrum H')]
    (hH' : IsReductive k H') (z : RepresentationsAlone hχ' S') :
    ColourReadings.HasProducts (z.readings (sourceSatakeReadings i hS' hG hM hL' hA')) :=
  hasProducts_satakeReadings hS' hM hL' hA' rfl hH' (fun hρ R _ =>
    PairedChain.isEquivalence_toFirst _ _ _ _ _ (toBase_right_ne hρ) R) z

end SatakeTheory.MainEquivalence
