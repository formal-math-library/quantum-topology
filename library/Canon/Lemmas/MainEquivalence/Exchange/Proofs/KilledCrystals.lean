import Canon.Lemmas.MainEquivalence.Exchange.Proofs.KilledIntegrals
import Canon.Lemmas.MainEquivalence.Exchange.Proofs.KilledValues
import Canon.Lemmas.MainEquivalence.Exchange.Proofs.LanglandsKernel
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.VacuumSections
import Canon.Lemmas.MainEquivalence.VacuumCharacter.Proofs.VacuumFrame

/-!
# What is killed at a point of the curve, a Langlands functor kills

Consider the half-twisted crystals on the stack of bundles whose values of all representations of
the dual group at one point of the curve are killed there by the Whittaker character.  Hecke
functors at the other points keep them, so their integrals over the curve do.  They have no vacuum
coefficient.  Hence a Langlands functor kills them.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main results

* `SatakeTheory.MainEquivalence.isZero_langlands_of_killedAt`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry SSet DerivedGeometry
  DerivedGeometry.Prestack ClassicalLanglands HopfAlgebra LanglandsStatement
  SatakeTheory.CoarseFunctor
open LanglandsTheory.RanTuples (Labels)
open SatakeTheory.PointFibre (ratPoint)

namespace SatakeTheory.MainEquivalence

/-- **What is killed at a point of the curve** with the values of all representations there, a
Langlands functor kills. -/
theorem isZero_langlands_of_killedAt {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
    {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : Pinning k H Λ}
    {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
    {Pd : Pinning k Hd (Module.Dual ℤ Λ)} {BG : Prestack k}
    {η : classifyingPoints k Hd ⟶ BG.obj} {L : StackLine (bunStack X (hopfGroup k H))}
    {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    {θ : X.left.Modules}
    (hθ : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom))
    (hG : IsReductive k H) (hGd : IsReductive k Hd) (hdual : P.IsDual Pd)
    (hη : IsClassifyingStack k Hd η) (hL : IsDetLine L)
    (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
    {coeff : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k)}
    (hcoeff : IsVacuumCoefficient P θ coeff)
    {c : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
    (hc : SSet.PreservesSmallColimits.{u} c) (hc' : HasLanglandsLaws η S coeff c)
    {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
    {hG' : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
    {a : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
      (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶
        halfTwistedProd L (pointsStack X (Labels.{u} 0))}
    (ha : IsColourValue hS.1 hG' a) {y : testScheme (CommAlgCat.of k k) ⟶ X}
    {s : X.left.presheaf.stalk (ratPointImage (ratPoint y))}
    (hs : IsUniformizerAt (ratPoint y) s) {ι Y : Type u} [Finite ι] [AddCommGroup Y]
    {D : CellDatum k H ι Λ Y} {b : D.P.Base} (hD : D.torus = P.torus)
    (hlpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i) (hb : P.HasBasedRootDatum D.P b)
    {T : HoHalfTwisted L} (hT : ∀ V : RepresentationSheaf X η,
      killedAt L hs D b b.height ((satakeAt η a (fun _ => y) V).obj T)) :
    IsZero ((StableHomotopy.map (isStableCategory_halfTwisted L)
      (isStableCategory_qcoh (localSystems X BG)) c).obj T) := by
  refine isZero_langlands_of_colourIntegrals hG hGd hη hL hS ha
    (isCompactlyCorepresented_of_isVacuumCoefficient hG hcoeff) hc hc' (K := fun T => ∀ V,
      killedAt L hs D b b.height ((satakeAt η a (fun _ => y) V).obj T)) (fun T T' hT h V =>
    killedAt_satakeAt_of_isColourIntegral hG (hS := hS) ha hGd hη (fun hF V P _ z hz =>
      hasNoCoefficientAt_valuesAlong hG hGd hdual hη hS ha hF V P z hz) hT h V) (fun T hT => ?_) hT
  obtain ⟨O, ⟨i⟩⟩ := exists_satakeAt_iso_id hG hη (hS := hS) ha (fun _ => y)
  exact isZero_coeff_of_killedAt (ht := hs) hG hD hlpos hb hθ hcoeff fun P _ w _ =>
    (hT O P _ w _).of_iso ((w.coefficient _).mapIso (i.app T).symm)

end SatakeTheory.MainEquivalence
