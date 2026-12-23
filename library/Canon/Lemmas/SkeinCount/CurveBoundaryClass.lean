/-
The boundary of the class of a curve.
-/
import Canon.Lemmas.FurtherNotions.SkeinCountTests.CurveClass
import Canon.Lemmas.FurtherProofs.SkeinCount.BoundaryCycle
import Canon.Lemmas.SkeinCount.BoundaryTurn

/-!
# The boundary of the class of a curve

## Main results

* `SkeinsOnBranes.NodalMap.HasClass.boundaryClass_eq_sum_loops`: the boundary of the class of a
  curve is the sum of the classes of its boundary loops.
-/

open AlgebraicTopology FurtherNotions.SkeinCountTests
open scoped Manifold ContDiff

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {σ : P → SymplecticForm 𝓘(ℝ, E) X} {B : BraneFamily σ IM M}

/-- **The boundary of the class of a curve** with boundary on `L_s` is the sum of the classes of
its boundary loops, with the curve on their left, in `H₁` of the Lagrangians. -/
theorem NodalMap.HasClass.boundaryClass_eq_sum_loops {u : NodalMap E X} {s : P}
    {A : B.RelativeClass} (hA : u.HasClass B s A) {n : ℕ} {γ : Fin n → ℝ → u.carrier}
    (hγ : IsBoundaryLoops γ) :
    ∃ c : Fin n → C(Circle, track B.map),
      (∀ k θ, (c k (Circle.exp (2 * Real.pi * θ)) : X × P) = (u.toFun (γ k θ), s)) ∧
        B.boundaryClass A = ∑ k, cycleClass ℤ (singularChainComplexB ℤ (track B.map)) 1
          ((singularChainLinearEquivFinsupp ℤ (track B.map) 1).symm (loopChain (c k))) :=
  (hasClass_iff_hasClass_track.1 hA).boundary_eq_sum
    (fun k => ⟨(hγ.1 k).1, fun θ => ((hγ.1 k).2 θ).1⟩) (fun k θ => ((hγ.1 k).2 θ).2) hγ.2

end SkeinsOnBranes
