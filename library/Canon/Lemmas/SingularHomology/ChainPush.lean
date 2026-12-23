/-
The push-forwards of integral chains and of chains of maps correspond.
-/
import Canon.Lemmas.Bordism.Lagrangian
import Canon.Lemmas.SingularHomology.SmallChainMap

/-!
# Push-forwards of the two kinds of chains

The integral singular chains are the chains of continuous maps from the simplex, and the
identification respects the maps of chains that a continuous map induces.

## Main results

* `AlgebraicTopology.chainEquiv_singularChainPush`
-/

open SingularSubdivision Finsupp

namespace AlgebraicTopology

/-- The push-forwards of the two kinds of chains correspond. -/
theorem chainEquiv_singularChainPush {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {n : ℕ} (q : C(X, Y)) (c : singularChain X n) :
    chainEquiv (TopCat.of Y) n (singularChainPush n q c) =
      push q n (chainEquiv (TopCat.of X) n c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | single σ m =>
    rw [← smul_single_one σ m]
    simp only [map_smul]
    congr 1
    rw [singularChainPush_single, chainEquiv_single, chainEquiv_single, push_single]
    rfl

end AlgebraicTopology
