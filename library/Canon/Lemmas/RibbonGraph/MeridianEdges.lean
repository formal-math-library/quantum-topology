/-
Meridians and the other edges of a ribbon graph.
-/
import Canon.Lemmas.RibbonGraph.MeridianDisc
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Contractible

/-!
# Meridians and the other edges

A meridian of an edge bounds a disc that misses every other edge, so it is homotopic to a
constant curve in the complement of each of the other edges.

* `RibbonGraphB.InManifold.Drawing.nullhomotopic_of_isMeridian`: the statement for the edges of
  a drawing.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Manifold Topology

universe v u

noncomputable section

namespace RibbonGraphB.InManifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- **A meridian does not link the other edges.**  A meridian of one edge of the graph of a
drawing is homotopic to a constant curve in the complement of any other edge: the disc that it
bounds meets the graph only in a point of its own edge. -/
theorem Drawing.nullhomotopic_of_isMeridian (P : Drawing C o)
    {ρ σ : Fin P.diagram.graph.ribbons} (hρσ : ρ ≠ σ) {μ : C(Circle, ↥(P.graph.support)ᶜ)}
    (h : P.graph.IsMeridian (P.edge σ) μ) :
    ((⟨Set.inclusion (compl_subset_compl.2 (P.isEdge ρ).subset_support),
      continuous_inclusion (compl_subset_compl.2 (P.isEdge ρ).subset_support)⟩ :
        C(↥(P.graph.support)ᶜ, ↥(P.edge ρ)ᶜ)).comp μ).Nullhomotopic := by
  obtain ⟨N, β, -, hdisc, hβ, -, -, hmeet, ⟨_, a, ν, -, hx, -, -⟩, hμ⟩ := h
  have hmem : ∀ w : Metric.closedBall (0 : ℂ) 1,
      β ((w : ℂ).re, (w : ℂ).im, 0) ∈ (P.edge ρ)ᶜ := by
    intro w hw
    obtain hw0 := hmeet w w.2 ((P.isEdge ρ).subset_support hw)
    rw [hw0] at hw
    exact hρσ (P.eq_of_mem_edge hw hx)
  have hc : Continuous fun w : Metric.closedBall (0 : ℂ) 1 =>
      β ((w : ℂ).re, (w : ℂ).im, 0) :=
    hβ.continuousOn.comp_continuous (by fun_prop) fun w => hdisc w w.2
  have : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  have key := ((id_nullhomotopic (Metric.closedBall (0 : ℂ) 1)).comp_right
      (⟨fun w => ⟨_, hmem w⟩, hc.subtype_mk _⟩ :
        C(Metric.closedBall (0 : ℂ) 1, ↥(P.edge ρ)ᶜ))).comp_left
    (⟨fun z => ⟨(z : ℂ), mem_closedBall_zero_iff.2 (Circle.norm_coe z).le⟩, by fun_prop⟩ :
      C(Circle, Metric.closedBall (0 : ℂ) 1))
  convert key using 1
  ext z
  exact hμ z

end RibbonGraphB.InManifold
