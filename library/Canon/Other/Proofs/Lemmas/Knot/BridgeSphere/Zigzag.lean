import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.Leaf

/-!
# Zigzags

When every leaf of a position is punctured, the saddles form a path that alternates between joins
below and splits above. Each saddle has a colour, the side of the sphere towards which the height
rises. If a join and a split on one edge have the same colour, the split can be lowered past the
join, which gives a leaf without puncture; otherwise the near side of each leaf holds nothing of
the sphere.

## Main definitions

* `Canon.BridgeSphere.IsJoin`, `Canon.BridgeSphere.IsEdge`, `Canon.BridgeSphere.RisesOutward`.
* `Canon.BridgeSphere.IsZigzag`, `Canon.BridgeSphere.IsCleanInside`.
-/

noncomputable section

open scoped Topology
open Set Filter Function

namespace Canon.BridgeSphere

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Two components of the part of the unit sphere above the critical point `σ` reach it. A split
is a join of the negative of the function. -/
def IsJoin (g : E → ℝ) (σ : E) : Prop :=
  σ ∈ sphereCritical g ∧ ∃ y₁ y₂,
    y₂ ∉ connectedComponentIn {x | ‖x‖ = 1 ∧ g σ < g x} y₁ ∧
    σ ∈ closure (connectedComponentIn {x | ‖x‖ = 1 ∧ g σ < g x} y₁) ∧
    σ ∈ closure (connectedComponentIn {x | ‖x‖ = 1 ∧ g σ < g x} y₂)

/-- `A` is an edge from the saddle `σ` up to the saddle `τ`: a component of the part of the unit
sphere between their levels that holds no critical point and reaches both. -/
structure IsEdge (g : E → ℝ) (σ τ : E) (A : Set E) : Prop where
  lower : IsJoin g σ ∨ IsJoin (fun x => -g x) σ
  upper : IsJoin g τ ∨ IsJoin (fun x => -g x) τ
  component : ∃ y ∈ A, A = connectedComponentIn {x | ‖x‖ = 1 ∧ g σ < g x ∧ g x < g τ} y
  critical : sphereCritical g ∩ A = ∅
  mem_lower : σ ∈ closure A
  mem_upper : τ ∈ closure A

/-- At `x` the height of a position rises towards the outside of the unit sphere. -/
def RisesOutward (φ : AmbientIsotopy) (x : E) : Prop := 0 < fderiv ℝ (radialHeight φ) x x

/-- Every leaf is punctured, every edge goes from a join up to a split, meets no puncture and ends
below a cap without puncture, and the edges link all saddles. -/
structure IsZigzag (M : Knot) (φ : AmbientIsotopy) : Prop where
  punctured : ∀ down σ m D, IsLeaf (directedHeight down φ) σ m D → ∃ t, M.curve t ∈ closure D
  join : ∀ σ τ A, IsEdge (radialHeight φ) σ τ A → IsJoin (radialHeight φ) σ
  split : ∀ σ τ A, IsEdge (radialHeight φ) σ τ A → IsJoin (fun x => -radialHeight φ x) τ
  free : ∀ σ τ A, IsEdge (radialHeight φ) σ τ A → ∀ t, M.curve t ∉ closure A
  cap : ∀ σ τ A, IsEdge (radialHeight φ) σ τ A → ∃ m D,
    D = connectedComponentIn {x | ‖x‖ = 1 ∧ radialHeight φ τ < radialHeight φ x} m ∧
    sphereCritical (radialHeight φ) ∩ D = {m} ∧ τ ∈ closure D ∧ ∀ t, M.curve t ∉ closure D
  linked : ∀ σ τ, IsJoin (radialHeight φ) σ ∨ IsJoin (fun x => -radialHeight φ x) σ →
    IsJoin (radialHeight φ) τ ∨ IsJoin (fun x => -radialHeight φ x) τ →
    Relation.EqvGen (fun a b => ∃ A, IsEdge (radialHeight φ) a b A) σ τ

/-- The near side of the leaf holds no point of the placed sphere. -/
def IsCleanInside (down : Bool) (φ : AmbientIsotopy) (σ : E) (D : Set E) : Prop :=
  ∀ x, ‖x‖ = 1 → φ.toFun 1 x ∉ nearSide down φ σ D

end Canon.BridgeSphere
