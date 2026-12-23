/-
The bounded operator of solutions of a uniquely solvable moving equation.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.MovingIndex
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# The operator of solutions

If `v' + A(t) v + B(t) v = f` has exactly one bounded solution for every bounded `f` then, as the
pairs of right hand sides and solutions form a closed space, the solution depends on the right
hand side by a bounded operator.

## Main results

* `FarTopology.InstantonClosed.Cylinder.exists_movingSolutionOperator`: the operator.
-/

open Set Filter Topology
open scoped RealInnerProductSpace BoundedContinuousFunction

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

variable {S H : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] {i : S →ₗ[ℝ] H} {A : ℝ → S →ₗ[ℝ] H}

/-- **The operator of solutions** of a uniquely solvable equation is bounded. -/
theorem exists_movingSolutionOperator (hA : ∀ φ, Continuous fun t => A t φ)
    (B : ℝ →ᵇ (H →L[ℝ] H)) (h : ∀ f : ℝ →ᵇ H, ∃! v : ℝ →ᵇ H, IsWeakPath i A B f v) :
    ∃ R : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H), ∀ f v : ℝ →ᵇ H, IsWeakPath i A B f v ↔ v = R f := by
  choose g hg huniq using h
  set L : (ℝ →ᵇ H) →ₗ[ℝ] (ℝ →ᵇ H) :=
    { toFun := g
      map_add' := fun f f' => (huniq _ _ ((hg f).add (hg f'))).symm
      map_smul' := fun c f => (huniq _ _ ((hg f).smul c)).symm }
  refine ⟨ContinuousLinearMap.ofSeqClosedGraph (g := L) fun u x y hu hy => ?_,
    fun f v => ⟨huniq f v, fun hv => hv ▸ hg f⟩⟩
  exact huniq x y (mem_weakGraph.1 ((isClosed_weakGraph hA B).mem_of_tendsto
    (hu.prodMk_nhds hy) (Eventually.of_forall fun n => hg (u n))))

end FarTopology.InstantonClosed.Cylinder

end
