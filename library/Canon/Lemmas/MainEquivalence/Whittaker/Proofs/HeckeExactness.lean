import Canon.Lemmas.MainEquivalence.HeckeAtPoints.Proofs.Representations
import Canon.Lemmas.MainEquivalence.Irregular.Proofs.WhittakerSteps
import Canon.Lemmas.MainEquivalence.Whittaker.Proofs.ExactCoefficient
import Canon.Lemmas.MainEquivalence.Whittaker.Proofs.ExactValues

/-!
# Hecke functors are exact up to crystals without coefficients

Let `V` be a representation of the dual group.  The Hecke functor of `V` at a point carries a
half-twisted crystal in one half of the t-structure to a crystal whose truncation `T` in the other
half has no Whittaker coefficients on the orbit of `1`, and neither have the values of `T` under
Hecke functors.

## Main results

* `SatakeTheory.MainEquivalence.isTExactUpTo_satakeAt`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry LanglandsStatement
  HopfAlgebra SatakeTheory.CoarseFunctor MonoidalCategory SSet
open LanglandsTheory.RanTuples (Labels)
open DerivedGeometry.Prestack (QCoh)
open SatakeTheory.PointFibre (ratPoint)

namespace SatakeTheory.MainEquivalence

/-- **Representations are exact up to the crystals `T` with `V ⋆ T` killed for all `V`.** -/
theorem isTExactUpTo_satakeAt {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
    [HopfAlgebra k H] [Algebra.FiniteType k H] [Algebra.FinitePresentation k H]
    [ConnectedSpace (PrimeSpectrum H)] [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    (hG : IsReductive k H) {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    {P : Pinning k H Λ} {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
    (hGd : IsReductive k Hd) [ConnectedSpace (PrimeSpectrum Hd)]
    {Pd : Pinning k Hd (Module.Dual ℤ Λ)} (hdual : P.IsDual Pd)
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {BG : Prestack k}
    {η : classifyingPoints k Hd ⟶ BG.obj} (hη : IsClassifyingStack k Hd η)
    {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    {hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S}
    {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
    {hG' : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
    {a : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
      (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶
        halfTwistedProd L (pointsStack X (Labels.{u} 0))}
    (ha : IsColourValue hS.1 hG' a) (x : Labels.{u} 0 → (testScheme (CommAlgCat.of k k) ⟶ X))
    {t : X.left.presheaf.stalk (ratPointImage (ratPoint (x ⟨0⟩)))}
    (ht : IsUniformizerAt (ratPoint (x ⟨0⟩)) t) {ι : Type u} [Fintype ι]
    {D : CellDatum k H ι Λ (Λ →+ ℤ)} {b : D.P.Base} {R : RootDecomposition P.torus D.P}
    (hDr : D.root = R.rootCurve) (hDt : D.torus = P.torus) (hDl : ∀ x l, D.P.toLinearMap x l = l x)
    (hDp : ∀ i, i ∈ D.lpos ↔ b.IsPos i) (hDb : P.HasBasedRootDatum D.P b)
    (O : RepresentationSheaf X η) :
    IsTExactUpTo (halfTwistedTStructure hG L) (fun T => ∀ V : RepresentationSheaf X η,
      killedAt L ht D b b.height ((satakeAt η a x V).obj T)) (satakeAt η a x O) := by
  have key (V : RepresentationSheaf X η) (E : OffPoint (hopfGroup k H) (pointCover ht))
      (_ : Algebra.Smooth k E.algebra) (c : RegluedRoot L E (toOrbit D b b.height 0 E.algebra)
        (loopSection k H _ (D.orbitLoop b b.height 0 E.algebra)))
      (_ : Algebra.Smooth k ((squareRootGerbe L).p.obj c.point)) :
      IsTExactUpTo (halfTwistedTStructure hG L) (fun T => IsZero
        ((c.coefficient (D.orbitCharacter b b.height 0 E.algebra)).obj ((satakeAt η a x V).obj T)))
          (satakeAt η a x O) := by
    revert c
    rw [← D.orbitPoint_zero b]
    intro c _
    obtain ⟨O', ⟨i'⟩⟩ := exists_satakeAt_comp_iso hG (hS := hS) hη ha x O V
    obtain ⟨Q, _, c', _, hV, hO', h₁⟩ := exists_orbitRoot_isTExact hG ht hGd hdual hη (hS := hS)
      ha R hDr hDl hDt hDp hDb V O' c
    obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_halfTwisted L)
      (hD := isStableCategory_halfTwisted L) (preservesSmallColimits_actionAtPoint x V.1 hG ha)
    obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_halfTwisted L)
      (hD := isStableCategory_halfTwisted L) (preservesSmallColimits_actionAtPoint x O.1 hG ha)
    have h := RegluedRoot.isTExactUpTo (c := c') (W := satakeAt η a x V) (V := satakeAt η a x O) hV
      (hO'.of_iso (Functor.isoWhiskerRight i' _))
    exact ⟨fun T n hT => h₁ _ (h.truncGT T n hT), fun T n hT => h₁ _ (h.truncLT T n hT)⟩
  exact ⟨fun T n hT V E hE c hc => (key V E hE c hc).truncGT T n hT,
    fun T n hT V E hE c hc => (key V E hE c hc).truncLT T n hT⟩

end SatakeTheory.MainEquivalence

end
