import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ComparedValues
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.CrystalWords
import Canon.Lemmas.MainEquivalence.HeckeAtPoints.Proofs.EmbeddedFunctors
import Canon.Lemmas.MainEquivalence.HeckeAtPoints.Proofs.EmbeddedSheaves
import Canon.Lemmas.MainEquivalence.HeckeAtPoints.Proofs.RationalPoints
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.BundleReadings
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.SatakeColours
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.SatakePairs
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.SheavesAlong

/-!
# Words on the half-twisted crystals of two groups

For a map of groups `M → G`, bundles for `M` induce bundles for `G`.  Half-twisted crystals at a
point of the curve commute with inverse images along induced bundles.  Words of labels act on the
crystals of both groups, and comparisons of these crystals give comparisons of their values.

## Main results

* `SatakeTheory.MainEquivalence.PointWords.full_faithful`: crystals as crystals at the point.
* `SatakeTheory.MainEquivalence.PointEmbedding.nonempty_induced_iso`: inverse images of crystals.
* `SatakeTheory.MainEquivalence.PointWords.exists_comparedValues`: comparisons of the values.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry SSet DerivedGeometry ClassicalLanglands HopfAlgebra
  InfinityCat LanglandsStatement LanglandsSpectral SatakeTheory.CoarseFunctor
open DerivedGeometry.Prestack (point)
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open LanglandsTheory.RanTuples (Labels)
open MainEquivalence (LabelWord)
open MainEquivalence.LabelWord (ComparedWords ComparedValues)
open MainEquivalence.LeviTwist (halfTwistedAlong rootTwistAlong)
open SatakeTheory.Tori (bunHopfMap)

namespace SatakeTheory.MainEquivalence

section Spaces

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {B C : ClassicalPrestack k}
  (F : B.toBasedCategory ⥤ᵇ C.toBasedCategory) (n : ℕ)

theorem deRhamMap_timesMap_base : deRhamMap (timesMap F (pointsStack X (ULift.{u} (Fin n)))) ≫
    (splitProd X C).base n = (splitProd X B).base n ≫ deRhamMap F :=
  deRhamMap_timesMap F _

theorem deRhamMap_timesMap_tuple : deRhamMap (timesMap F (pointsStack X (ULift.{u} (Fin n)))) ≫
    (prodSpaces X C).tuple n = (prodSpaces X B).tuple n :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (deRhamMap_timesMap_snd F _))

end Spaces

/-- Functors that agree after others, up to isomorphisms of all of them. -/
theorem nonempty_comp_iso {C C' D D' 𝒮 𝒮' : Type*} [Category* C] [Category* C'] [Category* D]
    [Category* D'] [Category* 𝒮] [Category* 𝒮'] {M : C ⥤ C'} {E : C ⥤ D} {E' : C' ⥤ D'}
    {I J : D ⥤ 𝒮} {I' J' : D' ⥤ 𝒮'} {f : 𝒮 ⥤ 𝒮'} (j : M ⋙ E' ⋙ I' ≅ E ⋙ I ⋙ f) (a : I ≅ J)
    (a' : I' ≅ J') {N : C ⥤ C} {G : C ⥤ C'} (e : G ≅ N ⋙ M) :
    Nonempty (G ⋙ E' ⋙ J' ≅ (N ⋙ E) ⋙ J ⋙ f) :=
  ⟨Functor.isoWhiskerRight e (E' ⋙ J') ≪≫ (Functor.isoWhiskerLeft N
    ((Functor.isoWhiskerLeft (M ⋙ E') a'.symm :) ≪≫ j ≪≫
      (Functor.isoWhiskerLeft E (Functor.isoWhiskerRight a f) :)) :)⟩

attribute [local instance] quasicategory_dgAlgebra Tori.flat_hopfGroup
  Tori.locallyOfFinitePresentation_hopfGroup

variable {k H H' : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [CommRing H'] [HopfAlgebra k H'] {π : H →ₐc[k] H'}
  {X : Over (Spec (CommRingCat.of k))} {L : StackLine (bunStack X (hopfGroup k H))}
  {L' R : StackLine (bunStack X (hopfGroup k H'))}
  (i : StackLine.Iso (L'.tensor (R.tensor R)) (L.pullback (bunHopfMap X π)))

theorem pull_relabel_inducedBundles {m n : ℕ} (r : Fin m → Fin n) :
    colourPullback (deRhamMap (inducedBundles i m)) ⋙
      (prodSpaces X (squareRootGerbe L')).pullSheaves r =
        (prodSpaces X (squareRootGerbe L)).pullSheaves r ⋙
          colourPullback (deRhamMap (inducedBundles i n)) :=
  (splitProd X (squareRootGerbe L)).pull_relabel (splitProd X (squareRootGerbe L'))
    (deRhamMap_timesMap_base (rootTwistAlong (bunHopfMap X π) i))
      (deRhamMap_timesMap_tuple (rootTwistAlong (bunHopfMap X π) i)) r

variable [IsSmoothProjectiveCurve X.hom]

/-- **Crystals at a point** commute with inverse images along induced bundles. -/
theorem PointEmbedding.nonempty_induced_iso {z z' : point k ⟶ tuplesDeRham X (Labels.{u} 0)}
    (E : PointEmbedding L z) (E' : PointEmbedding L' z') (hz : z = z')
    {N : HoHalfTwisted L ⥤ HoHalfTwisted L} {G : HoHalfTwisted L ⥤ HoHalfTwisted L'}
    (e : G ≅ N ⋙ StableHomotopy.map _ _ (halfTwistedAlong (bunHopfMap X π) i)) :
    Nonempty (G ⋙ E'.functor ⋙ crystalsAtStart L' 1 ≅ (N ⋙ E.functor) ⋙ crystalsAtStart L 1 ⋙
      colourPullback (deRhamMap (inducedBundles i 1))) := by
  obtain ⟨j⟩ := E.nonempty_along_iso (bunHopfMap X π) i hz E'
    (deRhamMap_timesMap_base (rootTwistAlong (bunHopfMap X π) i) 1)
      (deRhamMap_timesMap_tuple (rootTwistAlong (bunHopfMap X π) i) 1)
  exact nonempty_comp_iso j (crystalsAtStartIso L 1) (crystalsAtStartIso L' 1) e

variable [Algebra.FiniteType k H'] {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {χ' : RatioFamily.{u, u + 1} L'}
  {hχ' : IsDetRatio χ'} {BG BM : Prestack k}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {S' : representationFamily X BM ⟶ (automorphicFamily k H' X : SSet.{u + 1})}
  {hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S}
  {hS' : PreservesValuesAndColimits (representationFamily.proj X BM)
    (automorphicFamily.proj k H' X) S'}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {hM : leftFibrations (nerveMap (HeckeChain.toBase χ' hχ'))}
  {x : point k ⟶ schemeDeRham X} {𝒱 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱]

/-- **Crystals are crystals at the point of a word.** -/
theorem PointWords.full_faithful {V : 𝒱ᵒᵖ ⥤ sheafColours BG} [V.Monoidal] {U : 𝒱}
    {W : HoHalfTwisted L ⥤ HoHalfTwisted L} (A : PointWords hS hG x V U W) :
    A.embedding.functor.Full ∧ A.embedding.functor.Faithful := by
  obtain ⟨p, z, hz, hz'⟩ := exists_constant_entryPoint (X := X) (Labels.{u} 0) x
  obtain rfl : z = A.tuple := hom_ext_entryPoint fun j => (hz' ⟨j⟩).trans (A.tuple_comp ⟨j⟩).symm
  exact A.embedding.full_faithful (hz _)

variable [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] [ConnectedSpace (PrimeSpectrum H')]
  (hH : IsReductive k H) (hH' : IsReductive k H')
  {hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X)))}
  {hL' : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H') (X := X)))}
  {hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ)}
  {hA' : IsCoCartesianFibration (globalAutomorphicFamily.proj χ' hχ')} [BraidedCategory 𝒱]
  {V : 𝒱ᵒᵖ ⥤ sheafColours BG} [V.Braided] {V' : 𝒱ᵒᵖ ⥤ sheafColours BM} [V'.Braided] {U : 𝒱}
  {W : HoHalfTwisted L ⥤ HoHalfTwisted L} {W' : HoHalfTwisted L' ⥤ HoHalfTwisted L'}
  (A : PointWords hS hG x V U W) (A' : PointWords hS' hM x V' U W')
  {z : RepresentationsAlone hχ S} {z' : RepresentationsAlone hχ' S'}
  {J : Discrete ℕ ⥤ sheafColours (point k)} [J.Monoidal] {m : ℕ} {𝒟 : ℕ → LabelWord x 𝒱 → Prop}
  (κ : ComparedWords (z'.readings (sourceSatakeReadings i hS' hG hM hL' hA'))
    (z.readings (inducedSatakeReadings i hS hG hM hL hA)) (representationColours X BM)
      (representationColours X BG) V' V J 𝒟 U m)
  {N : ℕ → HoHalfTwisted L ⥤ HoHalfTwisted L}
  (B : A.words.ValuesWith J m fun w => N w ⋙ A.embedding.functor ⋙ labelledModules hS hG 1)
  {G : ℕ → HoHalfTwisted L ⥤ HoHalfTwisted L'}
  {ε : ∀ w T, Comparison (sourceSatakeReadings i hS' hG hM hL' hA')
    (inducedSatakeReadings i hS hG hM hL hA) moduleOutputs
      ((A'.embedding.functor ⋙ labelledModules hS' hM 1).obj ((G w).obj T))
      ((N w ⋙ A.embedding.functor ⋙ labelledModules hS hG 1).obj T)}

include hH hH' in
/-- **The values of words are compared** if the crystals of `M` are carried to those of `G`. -/
theorem PointWords.exists_comparedValues (hε : ∀ w {S T} (f : S ⟶ T), (ε w S).Commutes (ε w T)
      ((A'.embedding.functor ⋙ labelledModules hS' hM 1).map ((G w).map f))
        ((N w ⋙ A.embedding.functor ⋙ labelledModules hS hG 1).map f))
    (hu : ∀ w {S T} (d : Comparison (sourceSatakeReadings i hS' hG hM hL' hA')
      (inducedSatakeReadings i hS hG hM hL hA) moduleOutputs
        ((A'.embedding.functor ⋙ labelledModules hS' hM 1).obj S)
        ((N w ⋙ A.embedding.functor ⋙ labelledModules hS hG 1).obj T)), ∃! f : S ⟶ (G w).obj T,
          d.Commutes (ε w T) ((A'.embedding.functor ⋙ labelledModules hS' hM 1).map f) (𝟙 _)) :
    ∃ τ : ∀ w, G (w + m) ⋙ W' ⟶ W ⋙ G w, Nonempty (ComparedValues κ A'.words B ε τ) :=
  LabelWord.exists_comparedValues (splitsColours_representationFamily X BM)
    (splitsColours_representationFamily X BG) (isColouring_satakeFamily hχ' hS' hM hL' hA')
      (isColouring_satakeFamily hχ hS hG hL hA) (isEquivalence_pullImaged_of_isNodeBijective hG hM)
        (ColourReadings.isRead_sourceSatakeReadings i hS' hG hM hL' hA' hH' z')
          (ColourReadings.isRead_inducedSatakeReadings i hS hG hM hL hA hH z)
            (comparesValues_satake i hG hM hL hL' hA hA' hS hS' hH hH' z' z)
              (fun f => isHomLift_labelledModules hS' hM (A'.embedding.functor.map f))
                (fun w _ _ f => isHomLift_labelledModules hS hG
                  ((N w ⋙ A.embedding.functor).map f)) hε hu

end SatakeTheory.MainEquivalence

end
