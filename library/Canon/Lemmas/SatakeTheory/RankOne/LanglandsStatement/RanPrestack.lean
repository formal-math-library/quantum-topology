import Canon.DerivedGeometry.DeRham
import Canon.Lemmas.DerivedGeometry.MappingPrestack.MappingFibrationLeft
import Canon.Lemmas.InfinityCat.ElementsOver
import Canon.Lemmas.InfinityCat.Filtered.LeftKan
import Mathlib.AlgebraicGeometry.Group.Affine

/-!
# A prestack spread over the powers of a curve

For a scheme `X` over `k`, a prestack `W` and a set of labels `ι`, the prestack `W_{X^ι}` has as
points over an animated algebra `A` a point `x` of `(X^ι)_dR` over `A` and a map to `W` from the de
Rham stack, relative to `A`, of the formal neighbourhood of `x` in `X`.  A map from `T` to that
relative de Rham stack is a map `A → B` to the algebra `B` of `T` and a point of `X` over
`(π₀ B)_red` that lies in the graphs of the image of `x`; so the prestack is a mapping object of
discrete left fibrations over `(X^ι)_dR`, and it is strictly functorial in `ι`.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits DerivedGeometry InfinityCat

noncomputable section

namespace SatakeTheory.RankOne.LanglandsStatement

variable {k : Type u} [CommRing k]

/-- The points of a prestack form a quasicategory. -/
instance quasicategory_points (Y : Prestack k) : SSet.Quasicategory Y.points :=
  have := animatedAlgebras.quasicategory k
  have := SSet.leftFibrations.innerFibration Y.property
  SSet.quasicategory_of_innerFibration Y.proj

end SatakeTheory.RankOne.LanglandsStatement

end
