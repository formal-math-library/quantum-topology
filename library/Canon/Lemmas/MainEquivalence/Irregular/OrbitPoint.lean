import Canon.Lemmas.ClassicalLanglands.Convolution.Orbit.Translation
import Canon.Lemmas.ClassicalLanglands.Schubert.SplitLoop.Iwahori
import Canon.MainEquivalence.OrbitLoop

/-!
# Points of the Whittaker orbits and Iwahori subgroups

The universal point of the orbit of `t ^ ν` on the affine Grassmannian, and the arcs over an algebra
with values in an Iwahori subgroup.

If `ν` is dominant, the Iwahori subgroup of the opposite Borel subgroup acts on the orbit of `t ^ ν`
under the arcs in `N` that are `1` at `t = 0`.  This is the orbit for `m = -1`.

## Main definitions

* `HopfAlgebra.CellDatum.orbitPoint`: the universal point.
* `HopfAlgebra.CellDatum.IsIwahoriArc`: arcs in an Iwahori subgroup.
-/

noncomputable section

universe u

open AlgebraicGeometry (ArcGroup LoopGroup constantLoop)

namespace HopfAlgebra.CellDatum

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι : Type u}
  {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y) (b : D.P.Base)

/-- **The universal point of the orbit** of `t ^ ν`: `orbitLoop` times `t ^ ν`. -/
def orbitPoint (m : ι → ℤ) (ν : Y) (S : Type u) [CommRing S] [Algebra k S] :
    LoopGroup k H (MvPolynomial (D.OrbitIndex b m ν) S) :=
  D.orbitLoop b m ν S * constantLoop k H (.of k _) (D.tpow (.ofAdd ν))

/-- The values of an arc over an algebra lie in the Iwahori subgroup. -/
def IsIwahoriArc {S : Type u} [CommRing S] [Algebra k S] (c : ArcGroup k H S) : Prop :=
  ∀ ψ : S →ₐ[k] k, pointsMap k H (LaurentSeries.mapCoeffAlgHom ψ) (ArcGroup.toLoopGroup k H S c) ∈
    D.iwahori b

end HopfAlgebra.CellDatum

end
