import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohExact
import Canon.Lemmas.DerivedGeometry.PointCohomology.Evaluation
import Canon.Lemmas.InfinityCat.Stable.Additive.Preadditive
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.DeRham.Finiteness
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.DGModule.GroundDualHomotopy

/-!
# The value at the point of a left adjoint of pullback

Let `L` be left adjoint to a functor `G` from D-modules on the point to a quasicategory with
additive homotopy category, and `one` an object. A map from `L one` into a shift of the field is at
once a functional on the
homology of `L one` and a map from `one` into the image of the shift. So if the latter maps are
`Ext(O, O)` on a smooth proper scheme of dimension `d`, linearly up to an automorphism of the
field, and these spaces are symmetric about `d`, then `L one` has in degree `i` the de Rham
cohomology in degree
`i + 2d`.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite InfinityCat
open AlgebraicGeometry (Smooth SmoothOfRelativeDimension IsProper Scheme)

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.Prestack

open _root_.DerivedGeometry _root_.DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k]

/-- The functor on homotopy categories of evaluation at the ground ring. -/
abbrev hoEvaluation (k : Type u) [Field k] [CharZero k] :
    hoFunctor.obj (QCoh (deRham (point k)) : SSet.{u + 1}) ⥤
      hoFunctor.obj (moduleCategory (GroundModules.ground k)) :=
  (hoFunctor.map (underlyingEvaluation (deRham (point k)) (groundDeRhamPoint k))).toFunctor

/-- The multiplication by a scalar on an object of the homotopy category of modules. -/
abbrev hoScalar (c : k) (Q : hoFunctor.obj (moduleCategory (GroundModules.ground k))) : Q ⟶ Q :=
  scalarEnd (R := GroundModules.ground k) (algebraMap k _ c) Q

/-- A D-module on the point with value the field shifted by `n`. -/
abbrev IsShiftedField (n : ℤ) (u : hoFunctor.obj (QCoh (deRham (point k)) : SSet.{u + 1})) :
    Prop :=
  Nonempty ((hoEvaluation k).obj u ≅ hoObj (moduleObject (GroundModules.ground k)
    ((SemifreeModule.unit (groundAlgebra k).obj).shift n)))

attribute [local instance] ClassicalLanglands.hasExt_differentialOperatorSheaf

end SatakeTheory.RankOne.DerivedGeometry.Prestack

end
