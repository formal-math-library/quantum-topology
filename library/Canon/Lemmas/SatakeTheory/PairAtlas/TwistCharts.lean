import Canon.Lemmas.SatakeTheory.PairAtlas.PointedCover
import Canon.Lemmas.SatakeTheory.TorusTorsors.CharacterPairs

/-!
# Two charts for a pair and its twist

A torus bundle with maps of the simple roots is twisted at a point of the curve. Both torus bundles
have transitions on the same two charts, and these differ by a power of a coordinate at the point.

## Main definitions

* `SatakeTheory.TwistCharts`: the charts.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement HopfAlgebra BunUnipotent
open AlgebraicGeometry.SplitTorus AlgebraicGeometry.SchemeTorsor

namespace SatakeTheory

variable {k : Type u} [Field k] [IsAlgClosed k] {H Λ : Type u} [CommRing H] [HopfAlgebra k H]
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : Pinning k H Λ}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- Charts at the point `x` for a pair `w` and its twist `w'` by `-l` at `x`: the transitions differ
by the power `l` of the coordinate, and the maps agree on the first chart. -/
structure TwistCharts (w w' : CharacterPair P X) (x : testScheme (.of k k) ⟶ X) (l : Λ →+ ℤ)
    extends PointedCover x where
  /-- The charts of the torus bundle of `w`. -/
  charts : TwoCharts Λ X w.torsor toPointedCover.R₀ toPointedCover.R₁ toPointedCover.R
    toPointedCover.a₀ toPointedCover.a₁
  /-- The charts of the torus bundle of `w'`. -/
  charts' : TwoCharts Λ X w'.torsor toPointedCover.R₀ toPointedCover.R₁ toPointedCover.R
    toPointedCover.a₀ toPointedCover.a₁
  chart₀_eq : charts.chart₀ = chartι isAffineOpen₀
  chart₁_eq : charts.chart₁ = chartι isAffineOpen₁
  chart₀_eq' : charts'.chart₀ = chartι isAffineOpen₀
  chart₁_eq' : charts'.chart₁ = chartι isAffineOpen₁
  point_eq : charts'.point = charts.point * toPointedCover.power l
  map_eq (α : P.simpleRoots)
    (q : Γ(w.torsor.associatedBundle (FDComod.character k α.1), U₀))
    (q' : Γ(w'.torsor.associatedBundle (FDComod.character k α.1), U₀)) (h h') :
    valueAt charts.sect₀ h (lineFunction q) = valueAt charts'.sect₀ h' (lineFunction q') →
      ((w.map α).app U₀ q : Γ(Scheme.canonicalBundle X.hom, U₀)) = (w'.map α).app U₀ q'

end SatakeTheory
