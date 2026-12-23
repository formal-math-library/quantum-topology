import Canon.Lemmas.DerivedGeometry.EtaleLift.AnimatedLift
import Canon.Lemmas.DerivedGeometry.Postnikov.Proofs.CorepresentedLifts
import Canon.Lemmas.InfinityCat.LinearAdjoint.MateComparison
import Canon.Lemmas.InfinityCat.LinearRelativeAdjoint
import Canon.Lemmas.LanglandsSpectral.ICN.PointsOverStageZero
import Canon.Lemmas.RingTheory.SmoothReduced
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.ICN.Proofs.DiscreteEdges

/-!
# A smooth chart reaches a point when it reaches its classical truncation

Let `W` be a Postnikov local left fibration over animated algebras with connected deformations
along split extensions and `x` a point over a smooth algebra.  A point over a semifree algebra
receives an edge from `x` as soon as the discrete point under it does: the map of algebras lifts,
as the algebra is smooth, and the lifted point is the given one by uniqueness.
-/

universe u

open CategoryTheory Limits Simplicial Opposite InfinityCat CommDGAlgCat
open DerivedGeometry DerivedGeometry.Prestack
open SSet (leftFibrations hoObj edgeClass)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral

section

variable {k : Type u} [CommRing k] [Algebra ℚ k]

omit [Algebra ℚ k] in
/-- The stage zero of a connective algebra is in degree zero. -/
theorem postnikov_zero_discrete {A : CommDGAlgCat.{u} k} (hA : ∀ i < 0, A.obj.deg i = ⊥) :
    ∀ i ≠ 0, (postnikov hA 0).obj.deg i = ⊥ := fun i hi =>
  (Submodule.eq_bot_iff _).2 fun x hx => by
    rcases lt_or_gt_of_ne hi with h | h
    · exact eq_zero_of_connective (postnikov_connective hA 0) h hx
    · exact eq_zero_of_lt_deg hA (by simpa using h) hx

end

attribute [local instance] DivisionRing.toRatAlgebra

end SatakeTheory.RankOne.LanglandsSpectral

end
