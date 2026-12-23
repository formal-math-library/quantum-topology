/-
Smoothings of a nodal surface.
-/
import Canon.Geometry.SkeinCount.Curve

/-!
# Smoothings of a nodal surface

A node `xy = 0` is smoothed to the surface `xy = t`, an annulus whose core shrinks to the node as
`t` tends to zero.  On the boundary of the surface there is half of it: a strip over a hyperbolic
node, for which the half-planes `Re x ≥ 0` and `Re y ≥ 0` are kept, and half an annulus, on one
side of the core, over an elliptic node.  So a smoothing of a nodal surface has a map to it which is
a homeomorphism off the nodes and under which the core of a neck lies over each node.

## Main definitions

* `SkeinsOnBranes.NodalMap.Domain`: the nodal surface of a nodal map.
* `SkeinsOnBranes.NodalMap.IsSmoothing`: its smoothings.
-/

open Set Topology
open scoped Manifold

noncomputable section

namespace SkeinsOnBranes.NodalMap

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] (u : NodalMap E X)

/-- The **nodal surface**: the normalised domain with the two points over each node identified. -/
def Domain : Type :=
  Quot fun p q : u.carrier => s(p, q) ∈ u.nodes

instance : TopologicalSpace u.Domain :=
  inferInstanceAs (TopologicalSpace (Quot _))

/-- The map from the normalised domain to the nodal surface. -/
def toDomain (p : u.carrier) : u.Domain :=
  Quot.mk _ p

/-- The points over the nodes. -/
def overNodes : Set u.carrier :=
  {p | ∃ n ∈ u.nodes, p ∈ n}

/-- The **neck over a node**, in polar coordinates: an annulus `S¹ × ℝ` over an interior node, its
half `Re ζ ≥ 0` over a hyperbolic boundary node and its half `t ≥ 0` over an elliptic one. -/
def neck (n : Sym2 u.carrier) : Set (Circle × ℝ) :=
  {ζ : Circle | (∃ p ∈ n, p ∈ (𝓡∂ 2).boundary u.carrier) → 0 ≤ (ζ : ℂ).re} ×ˢ
    {t | n.IsDiag → 0 ≤ t}

/-- The core of the neck over a node. -/
def core (n : Sym2 u.carrier) : Set (u.neck n) :=
  {x | x.1.2 = 0}

/-- The space `T` with the map `c` to the nodal surface is **a smoothing** of it: off the nodes `c`
is a homeomorphism, and the points over a node are the core of a neck, which meets no other core. -/
structure IsSmoothing {T : Type} [TopologicalSpace T] (c : T → u.Domain) : Prop where
  continuous : Continuous c
  isHomeomorph : IsHomeomorph ((u.toDomain '' u.overNodes)ᶜ.restrictPreimage c)
  exists_neck : ∀ n ∈ u.nodes, ∃ ν : u.neck n → T, IsOpenEmbedding ν ∧
    c ⁻¹' (u.toDomain '' {p | p ∈ n}) = ν '' u.core n ∧
    ∀ x, c (ν x) ∈ u.toDomain '' u.overNodes → x ∈ u.core n

end SkeinsOnBranes.NodalMap
