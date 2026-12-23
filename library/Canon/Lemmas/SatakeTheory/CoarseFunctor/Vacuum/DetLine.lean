import Canon.Lemmas.LanglandsTheory.DetRatio.DetCohomologyLine

/-!
# The determinant line exists

The sections of `P ↦ D(g_P)` form a line on the stack of bundles.  The determinant line divides it
by a constant line from the ground field, which has a generator, so it is the determinant line.

## Main results

* `SatakeTheory.CoarseFunctor.isDetLine_detCohomologyLine`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsTheory
open LanglandsTheory.DetRatioTransfer

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [IsAlgClosed k] (H : Type u) [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] (C : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve C.hom]

/-- The line of the sections of `P ↦ D(g_P)` is the determinant line. -/
theorem isDetLine_detCohomologyLine : IsDetLine (detCohomologyLine H C) := by
  have : Subsingleton ↥(Spec (CommRingCat.of k)) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  have : Nonempty ↥(Spec (CommRingCat.of k)) := inferInstanceAs (Nonempty (PrimeSpectrum k))
  obtain ⟨μ, hμ, hμs, hμn⟩ := exists_tensorConst_generator
    (isLineBundle_detCohomology_adjoint H C)
    (Scheme.Modules.isLocallyFreeOfRank_one_dual (isLocallyFreeOfRank_trivialDet_adjoint H C))
  exact ⟨fun a => μ (bunFamily a), fun a => hμ _, fun a r x => hμs _ _ x,
    fun φ x => hμn (bunFamilyMap φ) x⟩

end SatakeTheory.CoarseFunctor

end
