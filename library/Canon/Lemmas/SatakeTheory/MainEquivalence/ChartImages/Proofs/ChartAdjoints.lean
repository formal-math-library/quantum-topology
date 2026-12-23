import Canon.Lemmas.InfinityCat.CommaAdjoint
import Canon.Lemmas.InfinityCat.PresentableLimits.OverObjects
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.SchemePresentable
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.GerbeBunPresentable
import Canon.Lemmas.SatakeTheory.MainEquivalence.ChartImages.Proofs.ChartFunctors

/-!
# Restriction of half-twisted crystals to charts is exact and has a right adjoint

The restriction of half-twisted crystals to the scheme of a point of the gerbe of square roots comes
from a functor of infinity-categories that preserves small colimits, so it is exact.  If the algebra
of the point is of finite type, crystals on the scheme have direct images.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.4.

## Main results

* `SatakeTheory.MainEquivalence.exists_isTriangulated_onChart`: restriction is exact.
* `SatakeTheory.MainEquivalence.isLeftAdjoint_onChart`: direct images from charts.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsStatement
open InfinityCat SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Frame
open SatakeTheory.CoarseFunctor.Joint
open DerivedGeometry.ClassicalPrestack (pointSpec)
open DerivedGeometry.Prestack (isStableCategory_qcoh)

namespace SatakeTheory.MainEquivalence

/-- The functor beneath the restriction to a point preserves small colimits. -/
theorem preservesSmallColimits_halfTwisted_pointRestriction {k : Type u} [Field k] [CharZero k]
    {V : ClassicalPrestack k} (L : StackLine V) (w : (squareRootGerbe L).obj) :
    SSet.PreservesSmallColimits.{u} ((halfTwisted L).ι ≫ pointRestriction (squareRootGerbe L) w) :=
  PresentableObj.preservesSmallColimits_comp (preservesSmallColimits_halfTwisted_ι L)
    (Prestack.preservesSmallColimits_underlyingPullback_field _)

/-- **Restriction to a chart is exact.** -/
theorem exists_isTriangulated_onChart {k : Type u} [Field k] [CharZero k] {V : ClassicalPrestack k}
    (L : StackLine V) (w : (squareRootGerbe L).obj) :
    ∃ _ : (onChart L w).CommShift ℤ, (onChart L w).IsTriangulated := by
  have h := StableHomotopy.exists_isTriangulated_map.{u} (hC := isStableCategory_halfTwisted L)
    (hD := isStableCategory_qcoh (schemeDeRham (pointSpec w)))
    (preservesSmallColimits_halfTwisted_pointRestriction L w)
  rwa [StableHomotopy.map_comp (hD := isStableCategory_qcoh (squareRootGerbe L).deRham)] at h

/-- **Direct images** of crystals from charts. -/
theorem isLeftAdjoint_onChart {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
    [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
    (hH : HopfAlgebra.IsReductive k H) {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom] (L : StackLine (bunStack X (hopfGroup k H)))
    (w : (squareRootGerbe L).obj) [Algebra.FiniteType k ((squareRootGerbe L).p.obj w)] :
    (onChart L w).IsLeftAdjoint := by
  have := quasicategory_dgAlgebra k
  have := locallyOfFiniteType_algSpec ((squareRootGerbe L).p.obj w)
  have := isSeparated_algSpec ((squareRootGerbe L).p.obj w)
  have hF := preservesSmallColimits_halfTwisted_pointRestriction L w
  have hD := isStableCategory_qcoh (schemeDeRham (pointSpec w))
  have : SSet.Quasicategory (Prestack.QCoh (schemePrestack (pointSpec w)).deRham : SSet.{u + 1}) :=
    hD.quasicategory
  obtain ⟨_, hC⟩ := exists_isPresentable_halfTwisted L
    (isPresentablySymmetricMonoidal_qcoh_gerbeBun hH X L).1
  obtain ⟨G, ⟨adj⟩⟩ := exists_adjunction_of_overObjects (C := ⟨halfTwisted L, inferInstance⟩)
    (D := ⟨_, hD.quasicategory⟩) (ObjectProperty.homMk
      ((halfTwisted L).ι ≫ pointRestriction (squareRootGerbe L) w))
    (exists_isStronglyFinal_overObjects hC
      (RankOne.hasSmallFillers_qcoh_deRham_schemePrestack (pointSpec w)) _
      ((preservesSmallColimits_iff _).1 hF))
  have h : (StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_qcoh
      (schemeDeRham (pointSpec w))) ((halfTwisted L).ι ≫
        pointRestriction (squareRootGerbe L) w)).IsLeftAdjoint :=
    ⟨_, ⟨adj.homotopyCategoryAdjunction⟩⟩
  rwa [StableHomotopy.map_comp (hD := isStableCategory_qcoh (squareRootGerbe L).deRham)] at h

end SatakeTheory.MainEquivalence

end
