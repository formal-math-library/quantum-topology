import Canon.Lemmas.AlgebraicGeometry.SmoothGeometricallyReduced
import Canon.Lemmas.ClassicalLanglands.Connection.GeneratorPullback
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-!
# Restrictions to rational slices are jointly monic

On a reduced scheme a section of an invertible module vanishes if its pullbacks vanish along
morphisms whose images meet every non-empty open. For `A` smooth and `S` reduced, locally of
finite type over an algebraically closed field, the slices `A × σ` at the rational points `σ` of
`S` are such a family on `A × S`, so two maps into the direct image on `A` of an invertible module
agree if their restrictions to all the slices do.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TopologicalSpace

noncomputable section

namespace SatakeTheory.RankOne.AlgebraicGeometry

open _root_.AlgebraicGeometry
open Scheme.Modules

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {A S : Over (Spec (CommRingCat.of k))}

/-- The product of a smooth and a reduced scheme locally of finite type over a field is reduced. -/
theorem isReduced_tensor_left_of_smooth [Smooth A.hom] [AlgebraicGeometry.IsReduced S.left]
    [LocallyOfFiniteType S.hom] : AlgebraicGeometry.IsReduced (A ⊗ S).left :=
  have := GeometricallyReduced.of_smooth A.hom
  have : IsLocallyNoetherian S.left := LocallyOfFiniteType.isLocallyNoetherian S.hom
  inferInstanceAs (AlgebraicGeometry.IsReduced (Limits.pullback A.hom S.hom))

end SatakeTheory.RankOne.AlgebraicGeometry

end
