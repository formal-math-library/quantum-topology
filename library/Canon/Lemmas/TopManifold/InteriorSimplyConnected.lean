/-
A compact manifold in which interior loops die is simply connected.
-/
import Canon.Lemmas.TopManifold.CollarInterior
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Simple connectivity from the interior

A compact manifold with boundary is pushed into its interior along a collar, so each loop is
conjugate to a loop of the interior by the track of its base point.

## Main results

* `TopManifold.simplyConnectedSpace_of_loops_compl_boundary`
-/

open Set Topology
open scoped unitInterval

namespace TopManifold

variable {n : ℕ} [NeZero n] {X : Type*} [TopologicalSpace X]

/-- A compact path-connected manifold in which every loop off the boundary is null-homotopic is
simply connected. -/
theorem simplyConnectedSpace_of_loops_compl_boundary [CompactSpace X] [PathConnectedSpace X]
    (hX : IsTopologicalManifold n X)
    (h : ∀ (x : X) (p : Path x x), (∀ t, p t ∉ boundary n X) → p.Homotopic (Path.refl x)) :
    SimplyConnectedSpace X := by
  obtain ⟨G, hG0, hG1, -⟩ := exists_push_off_boundary hX
  let g : C(X, X) := ⟨fun x => G (x, 1), by fun_prop⟩
  let H : (ContinuousMap.id X).Homotopy g :=
    { toFun := fun p => G (p.2, p.1)
      continuous_toFun := by fun_prop
      map_zero_left := hG0
      map_one_left := fun x => rfl }
  rw [simply_connected_iff_loops_nullhomotopic]
  refine ⟨inferInstance, fun x p => Path.Homotopic.Quotient.eq.1 ?_⟩
  have hnull : Path.Homotopic.Quotient.mk (p.map g.continuous) =
      Path.Homotopic.Quotient.mk (Path.refl (g x)) :=
    Path.Homotopic.Quotient.eq.2 (h _ _ fun t => hG1 (p t))
  have key : Path.Homotopic.Quotient.mk ((p.map (ContinuousMap.id X).continuous).trans
      (H.evalAt x)) = Path.Homotopic.Quotient.mk ((H.evalAt x).trans (p.map g.continuous)) :=
    Path.Homotopic.Quotient.eq.2 (Path.Homotopic.map_trans_evalAt H p)
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans, hnull] at key
  have key' := congrArg (fun q => q.trans (Path.Homotopic.Quotient.mk (H.evalAt x)).symm) key
  simpa [Path.Homotopic.Quotient.trans_assoc] using key'

end TopManifold
