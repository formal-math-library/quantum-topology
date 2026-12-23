import Canon.Lemmas.MainEquivalence.Deformations.Proofs.SheafFunctor
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.CurveIntegrals

/-!
# Labels for a group as labels for a subgroup

A pair of representations of a group gives a pair of representations of a subgroup.  For a family
`σ` of local systems of the subgroup the second one has values at a point of the curve.

## Main definitions

* `SatakeTheory.MainEquivalence.labelFunctor`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {H H' : Type u}
  [CommRing H] [HopfAlgebra k H] [CommRing H'] [HopfAlgebra k H'] (φ : H →ₐc[k] H')
  {B' S : Prestack k} {η' : classifyingPoints k H' ⟶ B'.obj} {G' : _} (hG' : IsRealisation η' G')
  (x : point k ⟶ schemeDeRham X) (σ : S ⟶ localSystems X B')

/-- **Labels for a group, as labels for a subgroup.** -/
abbrev labelFunctor : FDComod.{u, u} k H × FDComod.{u, u} k H ⥤ FDComod.{u, u} k H' ×
    (hG'.sheaves ⋙ colourPullback (σ ≫ evaluationAt x B')).essImage.FullSubcategory :=
  (restrictRep φ).prod
    (restrictRep φ ⋙ (hG'.sheaves ⋙ colourPullback (σ ≫ evaluationAt x B')).toEssImage)

end SatakeTheory.MainEquivalence

end
