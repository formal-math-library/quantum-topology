import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.JacobianTransport.CloseUnits

/-!
# The underlying point of a point close to the unit

A point that is `1` modulo a nilpotent ideal keeps its underlying map when it is seen as a point
close to `1`.  The two are compared through the inclusion of submonoids of any monoid, so that
the comparison never unfolds the composition of schemes.

## Main results

* `LanglandsSpectral.coe_inclusionClose`, `LanglandsSpectral.coe_pullClose`
-/

universe u

open CategoryTheory AlgebraicGeometry SatakeTheory.RankOne.AlgebraicGeometry DeRhamCrystal
open scoped MonObj

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral

variable {k : Type u} [CommRing k] {A : Over (Spec (CommRingCat.of k))} [GrpObj A]
  {T : Type u} [CommRing T] [Algebra k T] {I : Ideal T} (hI : IsNilpotent I)

/-- The inclusion into the points close to `1` keeps the point. -/
theorem coe_inclusionClose (x : congruenceUnit A I) : (inclusionClose hI x).1 = x.1 :=
  Submonoid.coe_inclusion _ x

/-- An included point is `1` modulo the ideal. -/
theorem coe_inclusionClose_mem (x : congruenceUnit A I) :
    (inclusionClose hI x).1 ∈ congruenceUnit A I :=
  (coe_inclusionClose hI x).symm ▸ x.2

/-- The image of a point close to `1` is the image of its point. -/
theorem coe_pullClose {T' : Type u} [CommRing T'] [Algebra k T'] (φ : T →ₐ[k] T')
    (t : closeUnit A T) : (pullClose φ t).1 = algHomEquivSpec φ ≫ t.1 :=
  rfl

end SatakeTheory.RankOne.LanglandsSpectral

end
