/-
A single point of the plane as a graph.
-/
import Canon.Topology.ManifoldGraph.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Topology.MetricSpace.Thickening

/-!
# One vertex in the plane

The graph in the complex plane with one vertex and neither an edge nor a loop, and the passage
from the metric neighbourhoods of a set to those of a graph that occupies it.
-/

open Set Metric TopologicalSpace
open scoped Manifold ContDiff

namespace ManifoldGraph

/-- The graph in the plane with the single vertex `c`. -/
def vertexGraph (c : ℂ) : ManifoldGraph 𝓘(ℝ, ℂ) ℂ where
  V := {c}
  finite_V := finite_singleton c
  nE := 0
  nC := 0
  edge i := i.elim0
  loop j := j.elim0
  contMDiffOn_edge i := i.elim0
  mfderivWithin_edge_ne_zero i := i.elim0
  contMDiff_loop j := j.elim0
  mfderiv_loop_ne_zero j := j.elim0
  periodic_loop j := j.elim0
  edge_end_mem i := i.elim0
  cell_notMem c' := c'.elim (fun i => i.elim0) fun j => j.elim0
  cell_inj c' := c'.elim (fun i => i.elim0) fun j => j.elim0
  valence_ne_two v _ := by
    have : IsEmpty {p : Fin 0 × Bool // (p.1.elim0 : ℝ → ℂ) (if p.2 then 1 else 0) = v} :=
      ⟨fun p => p.1.1.elim0⟩
    rw [Nat.card_of_isEmpty]
    norm_num
  valence_ext v _ hv := by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hv
    exact hv.elim

/-- The graph with one vertex occupies that point alone. -/
theorem support_vertexGraph (c : ℂ) : (vertexGraph c).support = {c} := by
  ext z
  simp [vertexGraph, support]

/-- Diffeomorphic neighbourhoods of a set are diffeomorphic neighbourhoods of a graph in the plane
that occupies this set. -/
theorem nonempty_diffeomorph_thickening_iff {Γ : ManifoldGraph 𝓘(ℝ, ℂ) ℂ} {S : Set ℂ}
    (hS : Γ.support = S) (ε ε' : ℝ) :
    Nonempty ((⟨thickening ε Γ.support, isOpen_thickening⟩ : Opens ℂ) ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯
        (⟨thickening ε' Γ.support, isOpen_thickening⟩ : Opens ℂ)) ↔
      Nonempty ((⟨thickening ε S, isOpen_thickening⟩ : Opens ℂ) ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯
        (⟨thickening ε' S, isOpen_thickening⟩ : Opens ℂ)) := by
  subst hS
  exact Iff.rfl

end ManifoldGraph
