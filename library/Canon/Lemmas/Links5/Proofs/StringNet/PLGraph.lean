/-
Piecewise-linear stretches and vertices of topological graphs.
-/
import Canon.Lemmas.Links5.Proofs.StringNet.TopGraph

/-!
# Where a topological graph is piecewise linear

The edges of a topological graph have parameters that need not be piecewise linear when their images
are. An edge is piecewise linear on an interval when it is so after a change of the parameter, and a
vertex is piecewise linear when the graph is a star in a piecewise-linear disc around it.

## Main definitions

* `Links5.StringNet.IsPLBetween`, `Links5.StringNet.IsPLNear`: paths that are piecewise linear on an
  interval, and near a time, up to their parameters.
* `Links5.StringNet.HasPLStar`: vertices with a piecewise-linear star.
* `Links5.StringNet.IsPLIn`: graphs that are piecewise linear in a part of the surface, with their
  parameters.
-/

open CategoryTheory MonoidalCategory Set Topology
open scoped Manifold

namespace Links5.StringNet

open BordismPresentation.StringNet (SurfaceOrientation IsEmbeddedDisc IsPLPath GraphData unitSquare)

universe s v u

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]

/-- The path `γ` is piecewise linear on `[a, b]`, up to its parameter. -/
def IsPLBetween (γ : ℝ → S) (a b : ℝ) : Prop :=
  ∃ φ : ℝ → ℝ, φ 0 = a ∧ φ 1 = b ∧ StrictMonoOn φ (Icc 0 1) ∧ ContinuousOn φ (Icc 0 1) ∧
    IsPLPath (γ ∘ φ)

/-- The path `γ` is piecewise linear near the time `t`, up to its parameter. -/
def IsPLNear (γ : ℝ → S) (t : ℝ) : Prop :=
  ∃ a b, a < b ∧ Icc a b ∈ 𝓝[Icc 0 1] t ∧ Icc a b ⊆ Icc 0 1 ∧ IsPLBetween γ a b

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Around the vertex `v` there is a piecewise-linear disc in which the graph is that vertex, its
half-edges counterclockwise in their order. -/
def HasPLStar (σ : SurfaceOrientation S) (U : Set S) (D : GraphData C S) (v : Fin D.numVertices) :
    Prop :=
  ∃ h, IsEmbeddedDisc σ U h ∧ D.IsStar h unitSquare v ⟨1 / 2, 1 / 2⟩
    ((List.range (D.halfEdges v).length).map fun i =>
      ⟨(i + 1 : ℝ) / ((D.halfEdges v).length + 1), 0⟩)

/-- In the set `O` the graph is piecewise linear: the vertices there have piecewise-linear stars,
and the stretches of the edges there are piecewise linear with their parameters. -/
structure IsPLIn (σ : SurfaceOrientation S) (U O : Set S) (D : GraphData C S) : Prop where
  /-- The vertices. -/
  star : ∀ v, D.vertex v ∈ O → HasPLStar σ U D v
  /-- The stretches of the edges. -/
  edge : ∀ e a b, Icc a b ⊆ Icc (0 : ℝ) 1 → MapsTo (D.edge e) (Icc a b) O →
    PL.IsPLMap 𝓘(ℝ, ℂ) ((Icc a b).domRestrict (D.edge e))

theorem IsPLIn.mono {σ : SurfaceOrientation S} {U O O' : Set S} {D : GraphData C S}
    (h : IsPLIn σ U O D) (hO : O' ⊆ O) : IsPLIn σ U O' D :=
  ⟨fun v hv => h.star v (hO hv), fun e a b hab hm => h.edge e a b hab fun _ ht => hO (hm ht)⟩

end Links5.StringNet
