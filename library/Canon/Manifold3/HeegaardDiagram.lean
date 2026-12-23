/-
Heegaard diagrams: attaching circles for the two handlebodies of a Heegaard splitting.
-/
import Canon.Manifold3.Heegaard
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Maps.Basic

/-!
# Heegaard diagrams

Let `(H₁, H₂)` be a Heegaard splitting of genus `g` of a space `M`, with Heegaard surface
`H₁ ∩ H₂`. A Heegaard diagram on it consists of `g` lower circles and `g` upper circles on the
surface: the lower circles are attaching circles for the lower handlebody `H₁`, the upper circles
for the upper handlebody `H₂`.

The circles are parametrised by Mathlib's `Circle`. So each one comes with an orientation and
with a base point, the image of `1`. Clients that want unoriented circles use the ranges.

## Main definitions

* `Manifold3.IsHeegaardDiagram g H₁ H₂ α β`: the curves `α i` and `β j` form a Heegaard diagram
  on the Heegaard splitting `(H₁, H₂)` of genus `g`.
-/

open Set Topology

namespace Manifold3

/-- The closed curves `α 0, …, α (g - 1)` (the lower circles) and `β 0, …, β (g - 1)` (the upper
circles) form a *Heegaard diagram* on the Heegaard splitting `(H₁, H₂)` of genus `g` of `M`.

This means: `(H₁, H₂)` is a Heegaard splitting of genus `g`; every `α i` and every `β j` is a
simple closed curve on the Heegaard surface `H₁ ∩ H₂`; the lower circles are pairwise disjoint
and so are the upper circles; every lower circle is the boundary of a disc embedded in `H₁` that
meets the Heegaard surface only along its boundary, and every upper circle bounds such a disc in
`H₂`; and the Heegaard surface stays connected when the lower circles are removed, and when the
upper circles are removed. For `g` disjoint circles on a closed surface of genus `g`, a connected
complement is equivalent to the linear independence of their classes in the first homology of
the surface, the form in which this condition on attaching circles is usually stated.

A lower circle may meet an upper circle in any way; nothing is required of their crossings.

See more: ozsvath-szabo-holomorphic-disks p.5
Convention: the circles are parametrised, so oriented and based at the image of 1; the linear independence of g disjoint circles in the first homology of the surface is stated as connectedness of their complement; the Heegaard surface carries no orientation here. -/
structure IsHeegaardDiagram {M : Type*} [TopologicalSpace M] [T2Space M] (g : ℕ)
    (H₁ H₂ : Set M) (α β : Fin g → Circle → M) : Prop where
  /-- The two pieces form a Heegaard splitting of genus `g`. -/
  isHeegaardSplitting : IsHeegaardSplitting g H₁ H₂
  /-- Every lower circle is a simple closed curve. -/
  lower_isEmbedding : ∀ i, IsEmbedding (α i)
  /-- Every upper circle is a simple closed curve. -/
  upper_isEmbedding : ∀ j, IsEmbedding (β j)
  /-- The lower circles lie on the Heegaard surface. -/
  lower_subset : ∀ i, range (α i) ⊆ H₁ ∩ H₂
  /-- The upper circles lie on the Heegaard surface. -/
  upper_subset : ∀ j, range (β j) ⊆ H₁ ∩ H₂
  /-- Distinct lower circles are disjoint. -/
  lower_disjoint : Pairwise fun i i' => Disjoint (range (α i)) (range (α i'))
  /-- Distinct upper circles are disjoint. -/
  upper_disjoint : Pairwise fun j j' => Disjoint (range (β j)) (range (β j'))
  /-- Every lower circle bounds a disc embedded in the lower handlebody, which meets the
  Heegaard surface exactly along its boundary circle. -/
  lower_bounds : ∀ i, ∃ F : Metric.closedBall (0 : ℂ) 1 → M, IsEmbedding F ∧ range F ⊆ H₁ ∧
    (∀ z : Metric.closedBall (0 : ℂ) 1, F z ∈ H₂ ↔ ‖(z : ℂ)‖ = 1) ∧
    ∀ (z : Metric.closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = α i u
  /-- Every upper circle bounds a disc embedded in the upper handlebody, which meets the
  Heegaard surface exactly along its boundary circle. -/
  upper_bounds : ∀ j, ∃ F : Metric.closedBall (0 : ℂ) 1 → M, IsEmbedding F ∧ range F ⊆ H₂ ∧
    (∀ z : Metric.closedBall (0 : ℂ) 1, F z ∈ H₁ ↔ ‖(z : ℂ)‖ = 1) ∧
    ∀ (z : Metric.closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = β j u
  /-- The Heegaard surface minus the lower circles is connected. -/
  lower_connected : IsConnected ((H₁ ∩ H₂) \ ⋃ i, range (α i))
  /-- The Heegaard surface minus the upper circles is connected. -/
  upper_connected : IsConnected ((H₁ ∩ H₂) \ ⋃ j, range (β j))

end Manifold3
