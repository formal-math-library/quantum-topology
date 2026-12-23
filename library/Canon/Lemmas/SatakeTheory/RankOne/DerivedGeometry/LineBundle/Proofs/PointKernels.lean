import Canon.Lemmas.IntegralTransform.GeneratorUnits
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.LineBundle.Proofs.PointwiseUnits

/-!
# Non-invertible endomorphisms of line bundles at rational points

With presentable sheaves the value at a dg point has a right adjoint, the pushforward from the
point.  An endomorphism of a line bundle which is not invertible vanishes at some rational point,
so it kills the unit of that adjunction at the bundle, which is not zero.  This is how the
skyscrapers tell the units in the comparison of comonads for the Fourier transform in rank one.
-/

universe w u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet MonoidalCategory InfinityCat
  InfinityCat.Operators InfinityFoundations

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.PerfectStacks

open _root_.DerivedGeometry
open _root_.DerivedGeometry.Prestack

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k]

/-- The modules over a dg algebra with non-trivial functions have a non-zero unit. -/
theorem not_isZero_unitObject {S : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    [Nontrivial S.1.zeroHomology] : ¬IsZero (hoObj (unitObject S)) := fun h =>
  zero_ne_one ((bijective_scalarEnd_unitObject (R := S)).1 (h.eq_of_src _ _))

end SatakeTheory.RankOne.DerivedGeometry.PerfectStacks

end
