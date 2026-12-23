/-
Models of the vertices of an action on a tree, and codes of pieces built from them.
-/
import Canon.Lemmas.LowDimensionalTopology.GraphSystems.Renumbering
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.StandardGraph
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.SplitRefuter

/-!
# Models of vertices

A model of a vertex of an action on a graph is a listed presentation of the stabiliser with a
marked vertex, some of whose ends are glued: they are the stabilisers of edges at the vertex, one
for each orbit.  Models at all vertices are standard when the vertices with their glued ends are,
the small ones have one end, to a rigid vertex, and the fibres of neighbours have no common
power.  A code of a piece is modelled on them when its group is the acting group and each of its
vertices is a renumbered model.

## Main definitions

* `LowDimensionalTopology.Refuter.VertexModel`, with its fibre `LowDimensionalTopology.Refuter.VertexModel.fibreVal`.
* `LowDimensionalTopology.Refuter.HasStandardModels`, `LowDimensionalTopology.Refuter.IsModelledCode`.
-/

open LowDimensionalTopology.GraphSystems LowDimensionalTopology.Splitting MulAction

noncomputable section

namespace LowDimensionalTopology.Refuter

variable {O : Type} [Group O] {X : Type} [MulAction O X]

/-- **A model of a vertex**: a presentation of its stabiliser with marked ends, the glued ones
at representatives of the edges at the vertex. -/
structure VertexModel (T : SimpleGraph X) (χ : O →* Multiplicative (ZMod 2)) (x : X) where
  /-- The presentation. -/
  presentation : Presentation
  /-- It presents the stabiliser. -/
  equiv : listedGroup presentation ≃* stabilizer O x
  /-- The marked vertex. -/
  vertex : MarkedVertex (listedGroup presentation)
  /-- The numbers of the glued ends. -/
  glued : List ℕ
  /-- The neighbour of a glued end. -/
  edge : ℕ → X
  /-- The glued ends are ends. -/
  glued_subset : ∀ e ∈ glued, e ∈ vertex.ends
  /-- The ends are listed once. -/
  nodup : vertex.ends.Nodup
  /-- The parity is that of the acting group. -/
  parity_eq : ∀ g, vertex.parity g = χ (equiv g : O)
  /-- All ends, glued or not, are injective. -/
  injective : ∀ e ∈ vertex.ends, (vertex.mark e).Injective
  /-- A glued end has a neighbour. -/
  adj : ∀ e ∈ glued, T.Adj x (edge e)
  /-- The group of a glued end is the stabiliser of its edge. -/
  range_iff : ∀ e ∈ glued, ∀ g, g ∈ (vertex.mark e).range ↔ (equiv g : O) • edge e = edge e
  /-- Different glued ends are at different orbits. -/
  orbit_inj : ∀ e ∈ glued, ∀ e' ∈ glued, ∀ g, (equiv g : O) • edge e = edge e' → e = e'
  /-- Every edge at the vertex is in the orbit of a glued end. -/
  orbit_cover : ∀ y, T.Adj x y → ∃ e ∈ glued, ∃ g, (equiv g : O) • edge e = y
  /-- A fibre lies in the translations of every end. -/
  fibre_coord : vertex.fibre ≠ 1 → ∀ e ∈ vertex.ends,
    ∃ p, coordVal (vertex.mark e) p = vertex.fibre

variable {T : SimpleGraph X} {χ : O →* Multiplicative (ZMod 2)}

/-- The fibre of a model in the acting group. -/
def VertexModel.fibreVal {x : X} (M : VertexModel T χ x) : O :=
  (M.equiv M.vertex.fibre : O)

variable (M : ∀ x, VertexModel T χ x) (small klein : Set X)

/-- **The conditions on the models at all vertices.** -/
structure HasStandardModels : Prop where
  /-- The vertices with their glued ends are standard. -/
  standard : ∀ x,
    IsStandardVertex { (M x).vertex with ends := (M x).glued } (x ∈ small)
  /-- Small vertices go to small ones. -/
  smul_mem : ∀ (g : O), ∀ x ∈ small, g • x ∈ small
  /-- A small vertex has one end, glued to a rigid vertex. -/
  small_end : ∀ x ∈ small, ∃ e, (M x).vertex.ends = [e] ∧ e ∈ (M x).glued ∧
    (M x).edge e ∉ small
  /-- Outside elements of a small vertex of Klein type negate the first coordinate. -/
  klein_conj : ∀ x ∈ small, x ∈ klein → ∀ e ∈ (M x).vertex.ends,
    ∀ g, g ∉ ((M x).vertex.mark e).range → ∀ a b,
      g * coordVal ((M x).vertex.mark e) (a, b) * g⁻¹ = coordVal ((M x).vertex.mark e) (-a, b)
  /-- The fibres of adjacent rigid vertices differ. -/
  fibre_ne : ∀ x y (g : O), x ∉ small → y ∉ small → T.Adj x (g • y) →
    NoCommonPower (M x).fibreVal (g * (M y).fibreVal * g⁻¹)
  /-- A small vertex beside a rigid one with a fibre has a toral end, is of Klein type and moves
  the fibre to one without a common power. -/
  fibre_ne_small : ∀ x s (g : O), x ∉ small → s ∈ small → T.Adj x (g • s) →
    (M x).fibreVal ≠ 1 → s ∈ klein ∧
      (∀ e ∈ (M s).glued, ((M s).vertex.mark e).isLeft = true) ∧
      ∀ k : O, k • g • s = g • s → k • x ≠ x →
        NoCommonPower (M x).fibreVal (k * (M x).fibreVal * k⁻¹)

/-- **A code of a piece modelled on the vertices.** -/
structure IsModelledCode (c : PieceCode)
    (χc : listedGroup c.1.toGraphCode.presentation →* Multiplicative (ZMod 2))
    (m : ∀ e : ℕ × ℕ, MarkedEnd (listedGroup (c.1.toGraphCode.vertex e.1)))
    (Ψ : listedGroup c.1.toGraphCode.presentation ≃* O)
    (pos : Fin c.1.toGraphCode.numVertices → X) : Prop where
  /-- The code passes its test. -/
  isStandard : c.isStandard = true
  /-- The parity is that of the bits. -/
  isCodeParity : IsCodeParity c χc
  /-- The words are injective marks. -/
  hasMarks : c.1.HasMarks m
  /-- The data of the kinds are true. -/
  hasKindData : ∀ v, c.HasKindData m v
  /-- The vertices with their glued ends are standard. -/
  gluedVertex : ∀ v, IsStandardVertex (c.gluedVertex χc m v) (c.isSmall v = true)
  /-- The isomorphism keeps the parity. -/
  parity_eq : ∀ g, χ (Ψ g) = χc g
  /-- Different vertices are in different orbits. -/
  pos_inj : ∀ v w (g : O), g • pos v = pos w → v = w
  /-- Every orbit has a vertex. -/
  pos_cover : ∀ x, ∃ v, ∃ g : O, g • pos v = x
  /-- The small vertices. -/
  isSmall_iff : ∀ v : Fin c.1.toGraphCode.numVertices, c.isSmall v = true ↔ pos v ∈ small
  /-- The small vertices of Klein type. -/
  klein_iff : ∀ v : Fin c.1.toGraphCode.numVertices,
    (c.kind v).2.2 = some true ↔ pos v ∈ small ∧ pos v ∈ klein
  /-- No fibre is listed at a vertex whose model has none. -/
  fibre_none : ∀ v : Fin c.1.toGraphCode.numVertices,
    (M (pos v)).vertex.fibre = 1 → (c.kind v).2.1 = none
  /-- The presentation of a vertex is that of its model. -/
  vertex_eq : ∀ v : Fin c.1.toGraphCode.numVertices,
    c.1.toGraphCode.vertex v = (M (pos v)).presentation
  /-- A vertex is a renumbered model, carried into the acting group by a conjugation. -/
  exists_renumbering : ∀ v : Fin c.1.toGraphCode.numVertices,
    ∃ (ψ : listedGroup (c.1.toGraphCode.vertex v) ≃* listedGroup (M (pos v)).presentation)
      (σ τ : ℕ → ℕ) (k : O), (∀ w, ψ (listedVal _ w) = listedVal _ w) ∧
      (c.markedVertex χc m v).IsRenumbering (M (pos v)).vertex ψ σ τ ∧
      (∀ e ∈ (c.markedVertex χc m v).ends, e ∈ c.1.gluedEnds ↔ σ e ∈ (M (pos v)).glued) ∧
      ∀ a, Ψ (c.1.toGraphCode.incl v a) = k * ((M (pos v)).equiv (ψ a) : O) * k⁻¹

end LowDimensionalTopology.Refuter
