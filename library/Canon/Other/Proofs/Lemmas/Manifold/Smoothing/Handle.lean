import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Straightening of handles in dimension three

A `k`-handle in space is straightened when an open embedding of space in itself that is a local
diffeomorphism at the end of the handle can be changed inside a compact set to one that is a local
diffeomorphism along the core.

## Main definitions

* `Canon.Smoothing.regularSet`: the points at which a map is a local diffeomorphism.
* `Canon.Smoothing.HandleStraightens k`: every `k`-handle can be straightened.

## Main results

* `Canon.Smoothing.isOpen_regularSet`
* `Canon.Smoothing.mem_regularSet_of_eqOn`
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon.Smoothing

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The core `ℝᵏ × 0` of an open `k`-handle in space. -/
def handleCore (k : ℕ) : Set E3 := {x | ∀ i : Fin 3, k ≤ i → x i = 0}

/-- The end of an open `k`-handle: one of the first `k` coordinates has absolute value at least
one. It is empty for a `0`-handle. -/
def handleEnd (k : ℕ) : Set E3 := {x | ∃ i : Fin 3, (i : ℕ) < k ∧ 1 ≤ |x i|}

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [TopologicalSpace N]
  [ChartedSpace E3 N]

/-- The points at which a map of three-manifolds is a local diffeomorphism. -/
def regularSet (f : M → N) : Set M := {y | IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f y}

/-- Every open embedding of space in itself that is a local diffeomorphism at the end of the
`k`-handle agrees outside a compact set with an open embedding of the same range that is a local
diffeomorphism along the core. -/
def HandleStraightens (k : ℕ) : Prop :=
  ∀ h : E3 → E3, IsOpenEmbedding h → handleEnd k ⊆ regularSet h →
    ∃ h' : E3 → E3, IsOpenEmbedding h' ∧ range h' = range h ∧
      (∃ K : Set E3, IsCompact K ∧ EqOn h' h Kᶜ) ∧ handleCore k ⊆ regularSet h'

/-- The points at which a map is a local diffeomorphism form an open set. -/
theorem isOpen_regularSet (f : M → N) : IsOpen (regularSet f) := by
  refine isOpen_iff_mem_nhds.2 fun y hy => ?_
  obtain ⟨Φ, hy, he⟩ := hy
  exact mem_of_superset (Φ.open_source.mem_nhds hy) fun z hz => ⟨Φ, hz, he⟩

/-- Changing a map off a closed set keeps its regular points outside that set. -/
theorem mem_regularSet_of_eqOn {f g : M → N} {C : Set M} (hC : IsClosed C) (h : EqOn g f Cᶜ)
    {y : M} (hy : y ∈ regularSet f) (hyC : y ∉ C) : y ∈ regularSet g :=
  IsLocalDiffeomorphAt.congr_of_eventuallyEq hy
    (eventually_of_mem (hC.isOpen_compl.mem_nhds hyC) h)

end Canon.Smoothing

end
