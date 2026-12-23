import Canon.Lemmas.MainEquivalence.RaisedValues.Proofs.KilledAtPoint
import Canon.Lemmas.MainEquivalence.Whittaker.Proofs.KilledByLanglands

/-!
# Crystals that a Langlands functor kills

## Main results

* `SatakeTheory.MainEquivalence.isZero_of_isZero_langlands`: a half-twisted crystal is zero if the
  Langlands functor kills the values of all representations at a point, and these have one bound on
  each chart.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Limits ClassicalLanglands SSet LanglandsStatement
  LanglandsTheory DerivedGeometry SatakeTheory.CoarseFunctor MonoidalCategory HopfAlgebra
open LanglandsTheory.RanTuples (Labels)
open DerivedGeometry.Prestack (QCoh)
open SatakeTheory.PointFibre (ratPoint)

namespace SatakeTheory.MainEquivalence

/-- **A Langlands functor is conservative on crystals with bounded values**: a half-twisted crystal
is zero if the functor kills the values of all representations at a point, and these have one bound
on each chart. -/
theorem isZero_of_isZero_langlands {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)]
    {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
    {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
    {L : StackLine (bunStack X (hopfGroup k H))}
    {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})} {θ : X.left.Modules}
    (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom))
    (hG : IsReductive k H) {P : Pinning k H Λ} (hGd : IsReductive k Hd)
    {Pd : Pinning k Hd (Module.Dual ℤ Λ)} (hdual : P.IsDual Pd) (hη : IsClassifyingStack k Hd η)
    (hL : IsDetLine L) (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
    {coeff : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ QCoh (Prestack.point k)}
    (hcoeff : IsVacuumCoefficient P θ coeff) (hcorep : IsCompactlyCorepresented coeff)
    {c : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
    (hc : SSet.PreservesSmallColimits.{u} c) (hc' : HasLanglandsLaws η S coeff c)
    {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
    {hG' : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
    {b : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
      (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶
        halfTwistedProd L (pointsStack X (Labels.{u} 0))}
    (hb : IsColourValue hS.1 hG' b) (p : Labels.{u} 0 → (testScheme (CommAlgCat.of k k) ⟶ X))
    {F : StableHomotopy (isStableCategory_halfTwisted L)}
    (h₀ : ∀ O : RepresentationSheaf X η, IsZero ((StableHomotopy.map
      (isStableCategory_halfTwisted L) (Prestack.isStableCategory_qcoh _) c).obj
        ((satakeAt η b p O).obj F)))
    (hF : boundedValues (satakeAt η b p) (chartValues L) F) : IsZero F := by
  obtain ⟨ι, _, D, β, R, hD, hR, -, _, hev, hlpos, -, -, hβ, -⟩ := P.exists_cellDatum hG
  have := Fintype.ofFinite ι
  have := hG.1.finitePresentation
  obtain ⟨t, ht⟩ := LoopFamilies.exists_uniformizer (ratPoint (p ⟨0⟩))
  obtain ⟨θ₀⟩ := nonempty_canonicalSquareRoot X
  have hμ (i : ι) (hi : i ∈ β.support) :
      0 < D.P.root' i (∑ᶠ (l) (_ : β.IsPos l), D.P.coroot l) :=
    (β.isPos_iff_zero_lt_sum_posCoroot i).1 (β.isPos_of_mem_support hi)
  exact isZero_of_killedAt hG hGd hdual hη hS hb ht θ₀ R hR hev hD hlpos _ (fun O =>
    killedAt_of_isZero_langlands hθω hG hGd hdual hη hL hS hcoeff hR hD hev hlpos hβ hcorep hc hc'
      (h₀ O) ht hμ) hF

end SatakeTheory.MainEquivalence
