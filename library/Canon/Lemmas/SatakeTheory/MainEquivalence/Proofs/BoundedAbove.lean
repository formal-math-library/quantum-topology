/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeTheory.HiggsCovectors.Proofs.NilpotentCrystals
import Canon.Lemmas.SatakeTheory.MainEquivalence.ChartImages.Proofs.FiniteSupport

/-!
# Compact half-twisted crystals are bounded above

Compact crystals on a smooth chart have no maps to crystals in high degrees, so a compact
half-twisted crystal has none either: it lies in degrees at most some `n`.

## Main results

* `SatakeTheory.MainEquivalence.exists_le_of_compact`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Limits ClassicalLanglands LanglandsStatement DerivedGeometry
  SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint Triangulated
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- Compact crystals on a chart have no maps to crystals in high degrees. -/
theorem exists_forall_pointCohomology_eq_zero_of_lt {V : ClassicalPrestack k} {w : V.obj}
    [Algebra.Smooth k (V.p.obj w)] {M : PointCrystals w} (hM : factorsFiniteSums.{u} _ M) :
    ∃ n : ℤ, ∀ Z : PointCrystals w, (∀ m < n, IsZero ((pointCohomology w m).obj Z)) →
      ∀ f : M ⟶ Z, f = 0 := by
  obtain ⟨n, hn⟩ := exists_forall_isGE_hom_eq_zero_derivedCategory (factorsFiniteSums_toComplex hM)
  refine ⟨n, fun Z hZ f => (toComplex w).map_injective ?_⟩
  have := hn _ ((DerivedCategory.isGE_iff ((toComplex w).obj Z) n).2 hZ)
  exact (this _).trans (this _).symm

variable [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- **Compact half-twisted crystals are bounded above.** -/
theorem exists_le_of_compact (hG : HopfAlgebra.IsReductive k H)
    {L : StackLine (bunStack X (hopfGroup k H))} {s : TStructure (HoHalfTwisted L)}
    (hs : IsChartTStructure s) (hL : IsDetLine L) {F : HoHalfTwisted L}
    (hF : factorsFiniteSums.{u} _ F) : ∃ n, s.le n F := by
  obtain ⟨n, hn⟩ : ∃ n, ∀ Z, s.ge n Z → ∀ f : F ⟶ Z, f = 0 :=
    exists_forall_eq_zero_of_charts hG hL
      (fun i j => ⟨max i j, le_inf (s.ge_antitone (le_max_left i j))
        (s.ge_antitone (le_max_right i j))⟩)
      (fun j n => ⟨j + n, fun Z hZ => s.ge_shift (j + n) n j (by lia) Z hZ⟩)
      (fun w _ hw M hM => by
        obtain ⟨n, hn⟩ := exists_forall_pointCohomology_eq_zero_of_lt hM
        exact ⟨n, fun Z hZ => hn _ fun m hm => (hs n Z).2.1 hZ w hw m hm⟩) hF
  exact ⟨n - 1, ((s.isLE_iff_orthogonal (n - 1) n (by lia) F).2 fun Y f hY => hn Y hY.ge f).le⟩

end SatakeTheory.MainEquivalence

end
