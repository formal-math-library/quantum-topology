import Canon.Lemmas.LanglandsSpectral.LS.Nilp.InducedBundles
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.ReductionFamilies

/-!
# Induced local systems

## Main results

* `SatakeTheory.MainEquivalence.exists_reduction`
-/

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsSpectral

namespace SatakeTheory.MainEquivalence

/-- **A local system of the smaller group** induces one of the larger group. -/
theorem exists_reduction {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom] {H H' : Type u} [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] [CommRing H'] [HopfAlgebra k H'] (π : H →ₐc[k] H')
    (A : LocalSystemPoint X ((Spec (.of H')).asOver (Spec (.of k)))) :
    ∃ a : Reduction π X, a.small = A :=
  let ⟨P, c, w, hw⟩ := exists_inducedBundle π A.toBunPoint.torsor A.connection
  ⟨⟨⟨⟨A.toBunPoint.algebra, P⟩, c⟩, A.toBunPoint.torsor, A.connection, w, hw⟩, rfl⟩

end SatakeTheory.MainEquivalence
