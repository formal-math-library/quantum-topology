/-
The singular chain of a loop.
-/
import Canon.Lemmas.AlgebraicTopology.LocalHomologyChain
import Canon.Lemmas.SingularHomology.LoopSimplex

/-!
# The singular chain of a loop

* `AlgebraicTopology.loopChain`: one simplex, the loop run once.
* `AlgebraicTopology.singularChainBoundary_loopChain`: it is a cycle.
-/

open Simplicial Opposite

noncomputable section

namespace AlgebraicTopology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The singular 1-chain of a closed curve: one simplex, the curve run once from `c 1`. -/
def loopChain (c : C(Circle, X)) : singularChain X 1 :=
  Finsupp.single (Hurewicz.mapSimplex 1 (c.comp Circle.loopSimplex)) 1

/-- The push-forward of the chain of a curve is the chain of the image curve. -/
theorem lmapDomain_loopChain (f : C(X, Y)) (c : C(Circle, X)) :
    Finsupp.lmapDomain ℤ ℤ ((TopCat.toSSet.map (TopCat.ofHom f)).app (op ⦋1⦌)) (loopChain c) =
      loopChain (f.comp c) := by
  rw [loopChain, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  rfl

/-- The chain of a curve, in Mathlib's complex. -/
theorem symm_loopChain (c : C(Circle, X)) :
    (singularChainLinearEquivFinsupp ℤ X 1).symm (loopChain c) =
      singularChainComplexB.ofSimplex ℤ 1 (c.comp Circle.loopSimplex) := by
  rw [loopChain, LinearEquiv.symm_apply_eq]
  exact (singularChainLinearEquivFinsupp_singularSimplexChain ℤ _).symm

/-- The chain of a curve is a cycle. -/
theorem singularChainBoundary_loopChain (c : C(Circle, X)) :
    singularChainBoundary X 1 (loopChain c) = 0 := by
  have hc := isCycle_ofSimplex_one ℤ (c.comp Circle.loopSimplex) (by
    simp [Circle.loopSimplex_vertex_zero, Circle.loopSimplex_vertex_one])
  rw [isCycle_succ_iff, ← symm_loopChain,
    ← singularChainLinearEquivFinsupp_symm_singularChainBoundary] at hc
  exact (LinearEquiv.map_eq_zero_iff _).1 hc

end AlgebraicTopology
