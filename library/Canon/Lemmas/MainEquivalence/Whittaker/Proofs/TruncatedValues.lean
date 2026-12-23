import Canon.Lemmas.MainEquivalence.Exchange.Proofs.KilledCrystals
import Canon.Lemmas.MainEquivalence.Whittaker.Proofs.HeckeExactness

/-!
# Representations are exact up to what a Langlands functor kills

The representations of the dual group act at a point of the curve by functors on half-twisted
crystals.  A Langlands functor kills the truncations that keep these from being exact: they are
killed at the point with the values of all representations there.

See more: Faergeman–Raskin, *Non-vanishing of geometric Whittaker coefficients for reductive
groups*, Section 5.

## Main results

* `SatakeTheory.MainEquivalence.isZero_langlands_trunc`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry SSet DerivedGeometry
  DerivedGeometry.Prestack ClassicalLanglands HopfAlgebra LanglandsStatement LanglandsTheory
  SatakeTheory.CoarseFunctor
open LanglandsTheory.RanTuples (Labels)
open SatakeTheory.PointFibre (ratPoint)

namespace SatakeTheory.MainEquivalence

/-- **Representations at a point are exact up to what a Langlands functor kills.** -/
theorem isZero_langlands_trunc {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)]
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
    (ha : IsColourValue hS.1 hG' a) (x : Labels.{u} 0 → (testScheme (CommAlgCat.of k k) ⟶ X))
    (O : RepresentationSheaf X η) (F : HoHalfTwisted L) :
    let R := StableHomotopy.map (isStableCategory_halfTwisted L)
      (isStableCategory_qcoh (localSystems X BG)) c
    let t := halfTwistedTStructure hG L
    (t.ge 0 F → IsZero (R.obj ((t.truncLT 0).obj ((satakeAt η a x O).obj F)))) ∧
      (t.le 0 F → IsZero (R.obj ((t.truncGT 0).obj ((satakeAt η a x O).obj F)))) := by
  have : Algebra.FinitePresentation k H := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  obtain ⟨y, rfl⟩ : ∃ y, x = fun _ => y :=
    ⟨x ⟨0⟩, funext fun i => congrArg x (Subsingleton.elim (α := ULift (Fin 1)) _ _)⟩
  obtain ⟨ι, _, D, b, R, hD, hR, -, _, hev, hlpos, -, -, hb, -⟩ :=
    P.toBorelTorus.exists_cellDatum hG
  let := Fintype.ofFinite ι
  obtain ⟨t, ht⟩ := LoopFamilies.exists_uniformizer (ratPoint y)
  have h := isTExactUpTo_satakeAt (hS := hS) hG hGd hdual hη ha (fun _ => y) ht hR hD hev hlpos hb
    O
  have key {T : HoHalfTwisted L} (hT : ∀ V : RepresentationSheaf X η,
      killedAt L ht D b b.height ((satakeAt η a (fun _ => y) V).obj T)) :=
    isZero_langlands_of_killedAt hθ hG hGd hdual hη hL hS hcoeff hc hc' ha ht hD hlpos hb hT
  exact ⟨fun hF => key (h.truncLT F 0 ⟨hF⟩), fun hF => key (h.truncGT F 0 ⟨hF⟩)⟩

end SatakeTheory.MainEquivalence
