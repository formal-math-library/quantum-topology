import Canon.Lemmas.MainEquivalence.Covectors.Proofs.FactorDirection
import Canon.Lemmas.MainEquivalence.Covectors.Proofs.GerbeCharts
import Canon.Lemmas.MainEquivalence.Covectors.Proofs.TupleCharts
import Canon.Lemmas.MainEquivalence.Eigenobjects.Proofs.Basic

/-!
# Crystals of representations that do not vary along the curve

If the crystals that representations give along the curve are finite over the functions on the
curve, with coefficients in an algebra that acts, then they do not vary along the curve.

## Main results

* `SatakeTheory.MainEquivalence.hasNoCodirectionFor_of_isFiniteAlong`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial DerivedGeometry DerivedGeometry.Prestack
  InfinityCat LanglandsStatement SSet ClassicalLanglands LanglandsTheory LanglandsSpectral
  MonoidalCategory CartesianMonoidalCategory SatakeTheory.CoarseFunctor
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] {BG : Prestack k}
  {η : classifyingPoints k Hd ⟶ BG.obj} {L : StackLine (bunStack X (hopfGroup k H))}
  {b : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
    (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} 0))}
  {N : StableHomotopy (isStableCategory_halfTwisted L)}
  {A : Type u} [CommRing A] [Algebra k A] [IsNoetherianRing A]

/-- **Crystals of representations that are finite along the curve** do not vary along it. -/
theorem hasNoCodirectionFor_of_isFiniteAlong (hG : HopfAlgebra.IsReductive k H)
    {α : A →ₐ[k] End ((ofHalfTwisted L).obj N)}
    (h : ∀ {V : FDComod.{u, u} k Hd} {c : SheafClasses BG},
      IsRepresentationClass η (degreeZero V) c →
        ∀ {O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌},
          sheafClass O = pullbackClass (Tori.entryValue X BG ⟨0⟩) c →
        ∀ β : A →ₐ[k] End ((valuesAlong b O).obj N),
          (∀ (a : A) (f : N ⟶ N), (ofHalfTwisted L).map f = α a →
            β a = (valuesAlong b O).map f) → Joint.IsFiniteAlong β (openTuples X (Labels.{u} 0))) :
    HasNoCodirectionFor η b α := by
  intro V c hV O hO β hβ z _ χ ξ hξ v g D w m hD
  let _ : Unique (Labels.{u} 0) := inferInstanceAs (Unique (ULift.{u} (Fin 1)))
  have := SmoothOfRelativeDimension.smooth 1 X.hom
  exact hξ.eq_zero_of_isFiniteAlong (hasAffineDiagonal_squareRootGerbe L)
    (hasAffineDiagonal_pointsStack X _) (hasFieldCharts_squareRootGerbe L hG)
    (hasFieldCharts_pointsStack X _) (h hV hO β hβ) g D m hD

end SatakeTheory.MainEquivalence

end
