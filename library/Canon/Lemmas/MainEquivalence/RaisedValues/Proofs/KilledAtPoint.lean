import Canon.Lemmas.MainEquivalence.HeckeAtPoints.Proofs.Representations
import Canon.Lemmas.MainEquivalence.HeckeAtPoints.Proofs.RetractedValues
import Canon.Lemmas.MainEquivalence.RaisedValues.Proofs.RaisedBound

/-!
# Crystals that are killed at a point

## Main results

* `SatakeTheory.MainEquivalence.isZero_of_killedAt`: a half-twisted crystal is zero if it is killed at
  a point with the values of all representations there, and these have one bound on each chart.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Limits ClassicalLanglands SSet LanglandsStatement
  DerivedGeometry SatakeTheory.CoarseFunctor MonoidalCategory HopfAlgebra
open LanglandsTheory.RanTuples (Labels)
open DerivedGeometry.Prestack (QCoh)
open SatakeTheory.PointFibre (ratPoint)

namespace SatakeTheory.MainEquivalence

/-- **What is killed at a point is zero** if it is killed with the values of all representations
there, and these have one bound on each chart. -/
theorem isZero_of_killedAt {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
    [HopfAlgebra k H] [Algebra.FiniteType k H] [Algebra.FinitePresentation k H]
    [ConnectedSpace (PrimeSpectrum H)]
    [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    (hH : IsReductive k H) {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    {P : Pinning k H Λ} {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
    [ConnectedSpace (PrimeSpectrum Hd)]
    (hHd : IsReductive k Hd) {Pd : Pinning k Hd (Module.Dual ℤ Λ)} (hdual : P.IsDual Pd)
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj} (hη : IsClassifyingStack k Hd η)
    {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
    {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
    {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
    {a : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
      (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶
        halfTwistedProd L (pointsStack X (Labels.{u} 0))}
    (ha : IsColourValue hS.1 hG a) {x : Labels.{u} 0 → (testScheme (CommAlgCat.of k k) ⟶ X)}
    {t : X.left.presheaf.stalk (ratPointImage (ratPoint (x ⟨0⟩)))}
    (ht : IsUniformizerAt (ratPoint (x ⟨0⟩)) t) (θ : CanonicalSquareRoot X.hom) {ι : Type u}
    [Finite ι] {D : CellDatum k H ι Λ (Λ →+ ℤ)} [D.P.IsReduced] (R : RootDecomposition P.torus D.P)
    (hroot : D.root = R.rootCurve) (hev : ∀ x l, D.P.toLinearMap x l = l x)
    (hD : D.torus = P.torus) {β : D.P.Base} (hlpos : ∀ i, i ∈ D.lpos ↔ β.IsPos i) (μ : Λ →+ ℤ)
    {F : StableHomotopy (isStableCategory_halfTwisted L)}
    (hF : ∀ O : RepresentationSheaf X η,
      killedAt L ht D β (fun i => D.P.root' i μ) ((satakeAt η a x O).obj F))
    (hF' : boundedValues (satakeAt η a x) (chartValues L) F) : IsZero F := by
  obtain ⟨O₀, h₀, hlow⟩ := exists_raises hH hHd hdual hη hS ha ht θ R hroot hev hD hlpos μ
  obtain ⟨O₁, ⟨h₁⟩⟩ := exists_satakeAt_iso_id (hS := hS) hH hη ha x
  exact isZero_of_raises (H := fun w : FramedChart L (x ⟨0⟩) => chartValues L w.1)
    (fun _ => isZero_of_framedChart hH) (exists_satakeAt_comp_iso (hS := hS) hH hη ha x) h₁
    (exists_retract_hoActionAtPoint (hS := hS) hH hHd hη ha x h₀) hlow hF fun w => hF' w.1

end SatakeTheory.MainEquivalence
