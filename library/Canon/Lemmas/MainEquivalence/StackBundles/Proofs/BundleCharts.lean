import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.BunHomology
import Canon.MainEquivalence.SmoothCharts

/-!
# Smooth charts of the stack of bundles

The gerbe of square roots of a line on the stack of bundles of a connected reductive group on a
curve has smooth charts.

## Main results

* `SatakeTheory.MainEquivalence.hasSmoothCharts_squareRootGerbe`.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsStatement

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {C : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve C.hom]

/-- **The gerbe of square roots of a line on the stack of bundles** has smooth charts. -/
theorem hasSmoothCharts_squareRootGerbe (hG : HopfAlgebra.IsReductive k H)
    (L : StackLine (bunStack C ((Spec (.of H)).asOver (Spec (.of k))))) :
    (squareRootGerbe L).HasSmoothCharts := by
  obtain ⟨Λ, t, h, ht⟩ := CoarseFunctor.Vanishing.exists_coordinateAtlas hG L
  refine ⟨Λ, t, fun i => (h i).2.1, fun x _ p => ?_, fun i x _ => ?_⟩
  · obtain ⟨b, m, hm, hp, l, hl⟩ := ht x p
    exact ⟨l, b, m, hl, hm, hp⟩
  · have := (h i).2.1
    obtain ⟨c, n, m, hc, hm, -⟩ := exists_smooth_coproduct_squareRootGerbe_bunStack L (h i).1 x
    exact ⟨c, m, n, hm, fun f g => by simpa only [and_comm] using hc g f⟩

end SatakeTheory.MainEquivalence
