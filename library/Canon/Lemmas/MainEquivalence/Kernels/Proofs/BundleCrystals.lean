import Canon.Lemmas.LanglandsTheory.RanTuples.Spread.Sections
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.CanonicalLoops
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.ModifiedRoot
import Canon.Lemmas.MainEquivalence.Whittaker.Proofs.KilledAt

/-!
# Crystals on the bundles that loops make of a bundle

A loop at a point of the curve changes a bundle there, and with it a square root of its line.  A
crystal on the gerbe of square roots has values at all changed bundles: they form a crystal on the
loops and the points under the bundle.

## Main results

* `SatakeTheory.MainEquivalence.exists_loopCrystal`: the functor to crystals on loops.
* `SatakeTheory.MainEquivalence.exists_isLoopValue`: the same for half-twisted crystals.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral DerivedGeometry SSet LanglandsTheory LanglandsTheory.Hecke
open LanglandsTheory.RanTuples (Labels)
open DerivedGeometry.ClassicalPrestack (dmodPullback)
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open SatakeTheory.CoarseFunctor SatakeTheory.ModuleFibre SatakeTheory.OneLabel SatakeTheory.OpenWindow
open SatakeTheory.PointFibre (ratPoint)

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : HopfAlgebra.IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (𝒜 : HalfFormAtlas X)
  (F : AdjointForm k H) {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  {x : Labels.{u} 0 → (testScheme (CommAlgCat.of k k) ⟶ X)}
  {t : X.left.presheaf.stalk (ratPointImage (ratPoint (x ⟨0⟩)))}
  (ht : IsUniformizerAt (ratPoint (x ⟨0⟩)) t)
  {b : (squareRootGerbe L).obj} (σ : DiscSection (x ⟨0⟩) ((squareRootGerbeProj L).obj b))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))

/-- `Θ` takes a half-twisted crystal to its values at the bundles that loops make of the bundle of
`b`. -/
def IsLoopValue (Θ : StableHomotopy (isStableCategory_halfTwisted L) ⥤
    StableHomotopy (isStableCategory_qcoh
      ((framedChains k H 1).prod (sliceBase b)).deRham)) : Prop :=
  Nonempty (Θ ⋙ StableHomotopy.map _ (isStableCategory_qcoh _)
      (dmodPullback (timesMap (canonicalLoops hH 𝒜 F ht) (sliceBase b))) ≅
    ofHalfTwisted L ⋙ StableHomotopy.map _ (isStableCategory_qcoh _)
      (dmodPullback (modifiedRoot hH 𝒜 F hG (e := (id : Fin (0 + 1) → Fin (0 + 1))) σ hL)))

/-- **Crystals on the gerbe of square roots give crystals on loops.** -/
theorem exists_loopCrystal :
    ∃ Θ : StableHomotopy (isStableCategory_qcoh (squareRootGerbe L).deRham) ⥤
      StableHomotopy (isStableCategory_qcoh ((framedChains k H 1).prod (sliceBase b)).deRham),
    Nonempty (Θ ⋙ StableHomotopy.map _ (isStableCategory_qcoh _)
        (dmodPullback (timesMap (canonicalLoops hH 𝒜 F ht) (sliceBase b))) ≅
      StableHomotopy.map _ (isStableCategory_qcoh _)
        (dmodPullback (modifiedRoot hH 𝒜 F hG (e := (id : Fin (0 + 1) → Fin (0 + 1))) σ hL))) ∧
      IsLoopValue hH 𝒜 F hG ht σ hL (ofHalfTwisted L ⋙ Θ) := by
  have := Prestack.quasicategory_qcoh ((framedChains k H 1).prod (sliceBase b)).deRham
  have := Prestack.quasicategory_qcoh ((canonicalFibre hH 𝒜 F (x ⟨0⟩)).prod (sliceBase b)).deRham
  let R : StableHomotopy (isStableCategory_qcoh
      ((framedChains k H 1).prod (sliceBase b)).deRham) ⥤ StableHomotopy
        (isStableCategory_qcoh ((canonicalFibre hH 𝒜 F (x ⟨0⟩)).prod (sliceBase b)).deRham) :=
    StableHomotopy.map _ _ (dmodPullback (timesMap (canonicalLoops hH 𝒜 F ht) (sliceBase b)))
  have : R.IsEquivalence := InfinityCat.isEquivalence_hoFunctor_map
    (isEquivalence_dmodPullback_canonicalLoops hH 𝒜 F ht (sliceBase b))
  let S := StableHomotopy.map (isStableCategory_qcoh (squareRootGerbe L).deRham)
    (isStableCategory_qcoh _)
    (dmodPullback (modifiedRoot hH 𝒜 F hG (e := (id : Fin (0 + 1) → Fin (0 + 1))) σ hL))
  let i : (S ⋙ R.inv) ⋙ R ≅ S := Functor.isoWhiskerLeft S R.asEquivalence.counitIso
  exact ⟨S ⋙ R.inv, ⟨i⟩, ⟨Functor.isoWhiskerLeft (ofHalfTwisted L) i⟩⟩

/-- **The values of half-twisted crystals at the bundles that loops make of a bundle.** -/
theorem exists_isLoopValue : ∃ Θ, IsLoopValue hH 𝒜 F hG ht σ hL Θ :=
  let ⟨_, _, h⟩ := exists_loopCrystal hH 𝒜 F hG ht σ hL
  ⟨_, h⟩

end SatakeTheory.MainEquivalence

end
