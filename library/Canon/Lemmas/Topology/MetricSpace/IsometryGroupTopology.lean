/-
The compact-open topology makes the isometries of a proper metric space a topological group.
-/
import Canon.Topology.MetricSpace.IsometryTopology
import Mathlib.Topology.Algebra.Group.Defs
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# The isometry group of a proper metric space

For the compact-open topology evaluations are continuous, and on isometries joint continuity of
`(g, y) ↦ g⁻¹ y` follows from `d(g⁻¹ y, g₀⁻¹ y₀) = d(y, g (g₀⁻¹ y₀))`. So over a proper space the
isometries form a second countable topological group.

## Main results

* `IsometryEquiv.continuous_eval_compactOpen`
* `IsometryEquiv.isTopologicalGroup_compactOpen`
* `IsometryEquiv.secondCountableTopology_compactOpen`
-/

noncomputable section

namespace IsometryEquiv

variable (X : Type*) [PseudoMetricSpace X]

/-- Evaluation at a point is continuous for the compact-open topology. -/
theorem continuous_eval_compactOpen (x : X) :
    @Continuous (X ≃ᵢ X) X (compactOpenTopology X X) _ fun g => g x := by
  let _ : TopologicalSpace (X ≃ᵢ X) := compactOpenTopology X X
  have hι : Continuous fun g : X ≃ᵢ X => (⟨g, g.continuous⟩ : C(X, X)) := continuous_induced_dom
  exact (continuous_eval_const (F := C(X, X)) x).comp hι

/-- The isometries of a proper space are a topological group for the compact-open topology. -/
theorem isTopologicalGroup_compactOpen [ProperSpace X] :
    @IsTopologicalGroup (X ≃ᵢ X) (compactOpenTopology X X) _ := by
  let _ : TopologicalSpace (X ≃ᵢ X) := compactOpenTopology X X
  have hι : Continuous fun g : X ≃ᵢ X => (⟨g, g.continuous⟩ : C(X, X)) := continuous_induced_dom
  have hmul : ContinuousMul (X ≃ᵢ X) :=
    ⟨continuous_induced_rng.2
      (ContinuousMap.continuous_comp'.comp ((hι.comp continuous_snd).prodMk
        (hι.comp continuous_fst)))⟩
  have hinv : ContinuousInv (X ≃ᵢ X) := by
    refine ⟨continuous_induced_rng.2 (ContinuousMap.continuous_of_continuous_uncurry _ ?_)⟩
    refine continuous_iff_continuousAt.2 fun ⟨g₀, y₀⟩ => ?_
    rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
    have hkey : ∀ p : (X ≃ᵢ X) × X,
        dist (p.1⁻¹ p.2) (g₀⁻¹ y₀) = dist p.2 (p.1 (g₀⁻¹ y₀)) := fun p => by
      rw [← p.1.dist_eq, IsometryEquiv.apply_inv_self]
    have hc : Continuous fun p : (X ≃ᵢ X) × X => dist p.2 (p.1 (g₀⁻¹ y₀)) :=
      continuous_snd.dist ((continuous_eval_compactOpen X (g₀⁻¹ y₀)).comp continuous_fst)
    exact (hc.tendsto' (g₀, y₀) 0 (by simp)).congr fun p => (hkey p).symm
  exact { hmul, hinv with }

/-- Over a proper space the compact-open topology on the isometries is second countable. -/
theorem secondCountableTopology_compactOpen [ProperSpace X] :
    @SecondCountableTopology (X ≃ᵢ X) (compactOpenTopology X X) :=
  TopologicalSpace.secondCountableTopology_induced _ _ _

end IsometryEquiv

end
