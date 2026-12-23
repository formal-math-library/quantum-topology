import Canon.Lemmas.SatakeTheory.HiggsCovectors.Proofs.HalfTwistedTStructure
import Canon.Lemmas.SatakeTheory.MainEquivalence.Proofs.BoundedAbove

/-!
# Degrees of maps of compact half-twisted crystals

A compact half-twisted crystal lies in degrees at most some `n`, and it has no maps to half-twisted
crystals in low degrees.  So the maps of two of them have bounded degrees.

## Main results

* `SatakeTheory.MainEquivalence.exists_subsingleton_hom_shift`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsTheory
  InfinityCat DerivedGeometry Triangulated SatakeTheory.CoarseFunctor
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)

namespace SatakeTheory.MainEquivalence

/-- **Maps of compact half-twisted crystals have bounded degrees.** -/
theorem exists_subsingleton_hom_shift {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom] (hG : HopfAlgebra.IsReductive k H)
    {L : StackLine (bunStack X (hopfGroup k H))} (hL : IsDetLine L)
    {F F' : StableHomotopy (isStableCategory_halfTwisted L)} (hF : factorsFiniteSums.{u} _ F)
    (hF' : factorsFiniteSums.{u} _ F') :
    ∃ b : ℤ, ∀ j > b, Subsingleton (F ⟶ F'⟦j⟧) := by
  let (R : Type u) [CommRing R] [Algebra k R] : HasDerivedCategory.{u}
      (ModuleCat.{u} (differentialOperators k R)) :=
    (DerivedCategory.nonempty_hasDerivedCategory _).some
  obtain ⟨s, hs⟩ := exists_tStructure_halfTwisted hG L
  obtain ⟨m, hm⟩ := exists_le_of_compact hG hs hL hF'
  obtain ⟨n, hn⟩ : ∃ n : ℤ, ∀ Z, s.le (-n) Z → ∀ f : F ⟶ Z, f = 0 :=
    exists_forall_eq_zero_of_charts (K := fun n : ℤ => s.le (-n)) hG hL
      (fun i j => ⟨max i j, le_inf (s.le_monotone (neg_le_neg (le_max_left i j)))
        (s.le_monotone (neg_le_neg (le_max_right i j)))⟩)
      (fun j n => ⟨j - n, fun Z hZ => s.le_shift (-(j - n)) n (-j) (by lia) Z hZ⟩)
      (fun w _ hw M hM => by
        obtain ⟨n, hn⟩ := exists_forall_pointCohomology_eq_zero hM
        exact ⟨-n, fun Z hZ => hn _ fun m hm =>
          (hs _ Z).1.1 hZ w hw m (by lia)⟩) hF
  refine ⟨n + m, fun j hj => ⟨fun f g => ?_⟩⟩
  have h : s.le (-n) (F'⟦j⟧) :=
    s.le_monotone (by lia : m - j ≤ -n) _ (s.le_shift m j (m - j) (by lia) _ hm)
  exact (hn _ h f).trans (hn _ h g).symm

end SatakeTheory.MainEquivalence

end
