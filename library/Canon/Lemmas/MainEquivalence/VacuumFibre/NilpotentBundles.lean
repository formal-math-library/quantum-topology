import Canon.Lemmas.AffineGroup.Torsor.LiftTrivialisation
import Canon.Lemmas.MainEquivalence.Connected.CurveSection
import Canon.Lemmas.MainEquivalence.Connected.NilpotentSpan
import Canon.Lemmas.FurtherProofs.BundleQuotient.SectionCount

/-!
# Nilpotent deformations of bundles under semisimple groups

A bundle under a connected semisimple group on a curve is trivial on the affine charts.  So its
vertical derivations over the overlap are sums of locally nilpotent ones.

## Main results

* `MainEquivalence.verticalDerivations_le_span_nilpotent`
-/

noncomputable section

universe u

open HopfAlgebra TensorProduct
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)
open SatakeTheory.CoarseFunctor

namespace MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [LieAlgebra.IsKilling k (PointDerivation k H)] {ι Λ Y : Type*} [AddCommGroup Λ]
  [Module.Finite ℤ Λ] [AddCommGroup Y]

/-- **Vertical derivations over the overlap are sums of locally nilpotent ones** for bundles under
semisimple groups. -/
theorem verticalDerivations_le_span_nilpotent (D : CellDatum k H ι Λ Y) {n : ℕ} (hn : n ≠ 0)
    (hD : ∀ y, n • y ∈ Submodule.span ℤ (Set.range D.P.coroot)) {C : TwoChartCurve k}
    (T : TwoChartTorsor H C k) :
    verticalDerivations T.P ≤ Submodule.span k (nilpotentDerivations T.P) := by
  have := isDedekindDomain_self_tensor k C.A₀
  have := C.finiteType₀
  have : Algebra.FiniteType k (k ⊗[k] C.A₀) :=
    .equiv inferInstance (Algebra.TensorProduct.lid k C.A₀).symm
  obtain ⟨s⟩ := D.exists_section_of_charZero (T := T.P₀) hn hD
  obtain ⟨φ, -⟩ := T.P₀.exists_hom_unit_of_section s
  exact verticalDerivations_le_span (T.ι₀.mapTrivialisation φ)

end MainEquivalence
