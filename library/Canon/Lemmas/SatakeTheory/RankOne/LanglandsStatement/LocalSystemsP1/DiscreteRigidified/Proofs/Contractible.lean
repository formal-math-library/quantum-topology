import Canon.Lemmas.DerivedGeometry.AnimatedDG.GroundInitial
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.TorsorSlice
import Canon.Lemmas.InfinityCat.FibreClasses
import Canon.Lemmas.InfinityCat.FibreRetraction
import Canon.Lemmas.InfinityCat.NerveSectionsFibre
import Canon.Lemmas.InfinityCat.RigidifiedFibreContractible
import Canon.Lemmas.InfinityCat.VertexRestriction
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystemsP1.DiscreteRigidified.Proofs.FinitePointsLocality
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystemsP1.DiscreteRigidified.Sections
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystemsP1.DiscreteSections.TorsorValues

/-!
# Rigidified local systems on the projective line over an ordinary algebra

Over an ordinary algebra the maps out of the de Rham prestack of the projective line into the
classifying stack are sections of torsors over the points of finite type and the rational point
one.  Those with trivial value at one form a contractible groupoid, so local systems with a
trivialisation at one form a point over every ordinary algebra.
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open AlgebraicGeometry DerivedGeometry DerivedGeometry.ClassicalPrestack
  SatakeTheory.RankOne.DerivedGeometry.ClassicalPrestack InfinityCat
open InfinityCat.mappingFibration HomotopicalAlgebra SSet.modelCategoryQuillen
open SatakeTheory.RankOne.LanglandsStatement.PointedPoints
open InfinityCat.LeftLocalization (sliceEnd)
open SSet (leftFibrations)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsStatement.ProjectiveLine

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Ψ : CommAlgCat.{u} k ⥤ CommAlgCat.{u} k} (R : CommAlgCat.{u} k)

/-- The indices restrict at the rational point to the algebra itself. -/
theorem ratIndex_values {X : Over (Spec (CommRingCat.of k))}
    (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) :
    SSet.const (X := Δ[0]) (nerveEquiv.symm (ratIndex Ψ p)) ≫ nerveMap (values Ψ p R) =
      SSet.const (nerveEquiv.symm R) :=
  (SSet.const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl))

variable (H) in
/-- The trivial torsor over `R` as a point over `R`. -/
abbrev trivialVertex :
    Δ[0] ⟶ pullback (torsors k H).pointsProjection (SSet.const (X := Δ[0]) (nerveEquiv.symm R)) :=
  pullback.lift (SSet.const (nerveEquiv.symm (trivialPoint H R))) (𝟙 _)
    ((SSet.const_comp _ _).trans ((congrArg SSet.const (ComposableArrows.ext₀ rfl)).trans
      (Category.id_comp _).symm))

end SatakeTheory.RankOne.LanglandsStatement.ProjectiveLine

end
