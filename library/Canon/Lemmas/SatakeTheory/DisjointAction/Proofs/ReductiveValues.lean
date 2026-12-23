import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.ReductiveFamily
import Canon.Lemmas.SatakeTheory.DisjointAction.Proofs.Colours
import Canon.Lemmas.SatakeTheory.DisjointAction.Proofs.Pushes

/-!
# Universal values of the Hecke action of a reductive group

For a connected reductive group the coCartesian edges of the automorphic family with the sources of
a Satake functor as colours have universal values at their outputs.

## Main results

* `SatakeTheory.isUniversalGlobalEdge_fst_of_reductive`
-/

universe u

open CategoryTheory Limits Simplicial AlgebraicGeometry DerivedGeometry InfinityCat
open ClassicalLanglands LanglandsStatement LanglandsTheory LanglandsTheory.Hecke

noncomputable section

namespace SatakeTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H) {L : StackLine (bunStack X (hopfGroup k H))}
  (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)

include hH in
/-- **The transports of the Hecke action of a reductive group have universal values**: a
coCartesian edge of the automorphic family with the sources of `S` as colours has a coCartesian
edge of the automorphic family beneath it, with universal values at its outputs. -/
theorem isUniversalGlobalEdge_fst_of_reductive {BG : Prestack k}
    {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
      (automorphicFamily.proj k H X) S)
    {e : (pullback (globalAutomorphicFamily.keepColours χ hχ) S) _⦋1⦌}
    (he : IsCoCartesianEdge (pullback.fst (globalAutomorphicFamily.keepColours χ hχ) S ≫
      globalAutomorphicFamily.proj χ hχ) e) :
    IsCoCartesianEdge (globalAutomorphicFamily.proj χ hχ)
        ((pullback.fst (globalAutomorphicFamily.keepColours χ hχ) S).app _ e) ∧
      IsUniversalGlobalEdge χ hχ
        ((pullback.fst (globalAutomorphicFamily.keepColours χ hχ) S).app _ e).1 :=
  have hG := (leftFibrations_chains hH).2 L χ hχ
  isUniversalGlobalEdge_fst_of_isCoCartesianEdge χ hχ hS (leftFibrations_chains hH).1 hG
    (isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ)
    (isUniversallyLeftAdjointable_push_of_reductive hH χ hχ hG) he

end SatakeTheory

end
