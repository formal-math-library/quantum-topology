import Canon.Lemmas.InfinityCat.Generation.ColimitGenerated
import Canon.Lemmas.SatakeTheory.Existence.Proofs.StrataTwist
import Canon.Bridge.Proofs.InfinityCat.SelfModule.Presentable
import Canon.Lemmas.FurtherNotions.SelfModule.ActionFunctors

/-!
# Maps to the half-twisted sheaves

Half-twisted sheaves are closed under transport, so they form a coCartesian fibration over the
operators.  A map to the sheaves on the local Hecke spaces with half-twisted values that keeps
transports and colimits is a map to them that preserves values and colimits.

## Main results

* `SatakeTheory.isPushforwardClosed_isHalfTwisted`
* `SatakeTheory.exists_map_automorphicFamily`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry Simplicial MonoidalCategory InfinityCat ClassicalLanglands
  LanglandsStatement SSet LanglandsSpectral LanglandsTheory DerivedGeometry

namespace SatakeTheory

/-- A map into a full subfamily preserves small colimits on a fibre if its composite with the
inclusion does. -/
theorem preservesSmallColimits_fibreMap_of_comp_ι {A B S : SSet.{u}} {p : A ⟶ S} {q : B ⟶ S}
    [InnerFibration p] [hq : InnerFibration q] {P : Set (B _⦋0⦌)}
    {Φ : A ⟶ (InfinityCat.fullSubcomplex B P : SSet.{u})}
    (h : Φ ≫ (InfinityCat.fullSubcomplex B P).ι ≫ q = p) (s : S _⦋0⦌)
    (hΦ : SSet.PreservesSmallColimits.{w} (fibreMap (Φ ≫ (InfinityCat.fullSubcomplex B P).ι)
      ((Category.assoc _ _ _).trans h) s)) :
    SSet.PreservesSmallColimits.{w} (fibreMap Φ h s) := by
  have := quasicategory_fibre p s
  have := quasicategory_fibre q s
  have : InnerFibration ((InfinityCat.fullSubcomplex B P).ι ≫ q) :=
    ⟨innerFibrations.comp_mem _ _ (innerFibration_fullSubcomplex_ι P).mem hq.mem⟩
  have := quasicategory_fibre ((InfinityCat.fullSubcomplex B P).ι ≫ q) s
  obtain ⟨θ, hθ, hθ'⟩ := exists_isIso_fibre_fullSubfamily q P s
  have e : (fibreMap Φ h s ≫ θ) ≫ (InfinityCat.fullSubcomplex _ _).ι =
      fibreMap (Φ ≫ (InfinityCat.fullSubcomplex B P).ι) ((Category.assoc _ _ _).trans h) s := by
    refine (cancel_mono (fibre q s).ι).1 ?_
    rw [Category.assoc, Category.assoc, hθ']
    rfl
  exact FurtherNotions.preservesSmallColimits_of_comp_isEquivalence (isEquivalence_of_isIso_map θ)
    (Generation.preservesSmallColimits_of_comp_ι _ _ (e ▸ hΦ))

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H)

include hH

/-- Ends of coCartesian edges out of half-twisted sheaves are half-twisted. -/
theorem isPushforwardClosed_isHalfTwisted :
    IsPushforwardClosed (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X)) {x | IsHalfTwisted x} := fun e he hx =>
  isHalfTwisted_end_of_isUniversalLocalEdge (leftFibrations_chains (X := X) hH).1 e
    (isUniversalLocalEdge_of_isCoCartesianEdge hH he) hx

/-- **A map to the sheaves on the local Hecke spaces with half-twisted values** that keeps
transports and colimits is one to the half-twisted sheaves that preserves values and colimits. -/
theorem exists_map_automorphicFamily {L : SSet.{u + 1}}
    {p : L ⟶ nerve FactorisationOperad.{u + 1}} (hp : IsCoCartesianFibration p)
    {Φ : L ⟶ localHeckeSheaves k H X}
    (hΦ : Φ ≫ sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X) = p)
    (hk : ∀ {Y Z : FactorisationOperad.{u + 1}} (f : Y ⟶ Z), KeepsTransports p (sheafFamily.proj
      (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X)) Φ f)
    (hc : ∀ s, SSet.PreservesSmallColimits.{u} (fibreMap Φ hΦ s))
    (ht : ∀ x, IsHalfTwisted (Φ.app _ x)) :
    ∃ S : L ⟶ (automorphicFamily k H X : SSet.{u + 1}), S ≫ (automorphicFamily k H X).ι = Φ ∧
      PreservesValuesAndColimits p (automorphicFamily.proj k H X) S := by
  have hA := isCoCartesianFibration_localHeckeSheaves (X := X) hH
  have := hA.1
  have := hp.1
  refine ⟨Subcomplex.lift Φ (range_le_fullSubcomplex _ ht), rfl, hΦ, fun e he => ?_, fun s =>
    preservesSmallColimits_fibreMap_of_comp_ι hΦ s (hc s)⟩
  let e' : Edge (L.δ 1 e) (L.δ 0 e) := Edge.mk e rfl rfl
  exact (isCoCartesianEdge_iff_isLocallyCoCartesianEdge (isCoCartesianFibration_fullSubfamily hA
    (isPushforwardClosed_isHalfTwisted hH)) _).1 (isCoCartesianEdge_fullSubcomplex_ι_comp _ _ _
      (hk (arrowBelow p e') e (mk₁_arrowBelow p e').symm
        ((isCoCartesianEdge_iff_isLocallyCoCartesianEdge hp e).2 he)))

end SatakeTheory
