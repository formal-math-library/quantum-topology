import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.GerbeBunPresentable
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Exterior.Proofs.Generation
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Exterior.Proofs.SchemeCover
import Canon.Lemmas.SatakeTheory.Tori.Fibres.StackTuples

/-!
# Generators of half-twisted crystals on bundles with a tuple of points

For every line on the stack of bundles of a connected reductive group on a curve, the exterior
products of half-twisted crystals on bundles with crystals on the tuples of points generate the
half-twisted crystals on bundles with a tuple of points.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.5.4.

## Main result

* `SatakeTheory.CoarseFunctor.generatesUnderColimits_twistedExteriorCrystals`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement SSet
open DerivedGeometry (quasicategory_dgAlgebra)

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- **Exterior products generate the half-twisted crystals on bundles with a tuple of points.** -/
theorem generatesUnderColimits_twistedExteriorCrystals (hG : HopfAlgebra.IsReductive k (A := H))
    (L : StackLine (bunStack X (hopfGroup k H))) (ι : Type u) [Finite ι] [Nonempty ι] :
    GeneratesUnderColimits (fun K : SSet.{u + 1} => ∀ n, Small.{u} (K.obj n))
      (Tori.twistedExteriorCrystals L (pointsStack X ι)) := by
  have := quasicategory_dgAlgebra k
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  have := isIso_stackTuples X ι
  obtain ⟨Y, q, hq⟩ := exists_isPerfectCover_tuplesDeRham X ι
  obtain ⟨_, hL⟩ := exists_isPresentable_halfTwisted L
    (isPresentablySymmetricMonoidal_qcoh_gerbeBun hG X L).1
  obtain ⟨_, hT⟩ := exists_isPresentable_halfTwistedProd hG L ι
  exact (hq.comp_isIso
    (inv (stackTuples X ι))).generatesUnderColimits_twistedExteriorCrystals L hL hT

end SatakeTheory.CoarseFunctor

end
