import Canon.Other.Proofs.Manifold.Orientation
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Logic.Relation

/-!
# Graph claspers

A graph clasper in an oriented three-manifold consists of constituents, namely nodes, leaves and
disk-leaves, and of edges joining them. It is recorded by charts of a regular neighbourhood: a
ball around each node, disk-leaf and edge, a solid torus around each leaf. Each chart carries a
fixed model, and neighbouring charts agree exactly on the short pieces of band that they share.

In the models everything is made from one curve, the hairpin: it lies in the horizontal plane,
turns round at `a = -3/2` and continues as the two straight lines `b = ±1`. Three turned hairpins
form Borromean rings at a node, two form a clasp in the middle of an edge, and one goes round the
hole of a leaf or the disc of a disk-leaf. These are the components of the associated framed link.

## Main definitions

* `Canon.GraphClasper`: graph claspers;
* `Canon.GraphClasper.IsFor`, `Canon.GraphClasper.IsSimpleFor`: claspers for a link;
* `Canon.GraphClasper.IsConnected`, `IsTree`, `IsAdmissible`, `IsStrict`, `IsAllowable`;
* `Canon.GraphClasper.treeDegree`, `Canon.GraphClasper.aDegree`.
-/

noncomputable section

open Set Topology Module
open scoped Manifold ContDiff

namespace Canon

namespace Clasper

/-- The square of the height of the hairpin over the point `a` of its axis: `a + 3/2` up to
`a = -1`, then rising to the value `1`, which it has from `a = -1/2` on. -/
def hairpinProfile (a : ℝ) : ℝ :=
  (1 - Real.smoothTransition (2 * a + 2)) * (a + 3 / 2) + Real.smoothTransition (2 * a + 2)

/-- The hairpin, cut off at `a = 6`. -/
def hairpin : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 0 ≤ 6 ∧ p 1 ^ 2 = hairpinProfile (p 0) ∧ p 2 = 0}

/-- The box around the hairpin and its disc. -/
def slab : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 0 ∈ Icc (-3 : ℝ) 6 ∧ p 1 ∈ Icc (-2 : ℝ) 2 ∧ p 2 ∈ Icc (-2 : ℝ) 2}

/-- The piece of the hairpin's plane in the box, away from the axis: it frames the hairpin. -/
def framingPlane : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p ∈ slab ∧ p 2 = 0 ∧ 1 / 4 ≤ p 0 ^ 2 + p 1 ^ 2}

/-- The end piece of the box, which an edge shares with a constituent. -/
def joint : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 0 ∈ Icc (4 : ℝ) 6 ∧ p 1 ∈ Icc (-2 : ℝ) 2 ∧ p 2 ∈ Icc (-2 : ℝ) 2}

/-- The cyclic change of coordinates that takes the first axis to the axis `j`. -/
def nodeTurn (j : Fin 3) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i => p (i - j)

/-- The two rotations that place hairpins at the ends of an edge: one opens towards negative `x`
in the horizontal plane, the other towards positive `x` in the vertical plane `y = 0`. -/
def edgeTurn : Bool → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)
  | false, p => !₂[-p 0, p 1, -p 2]
  | true, p => !₂[p 0, -p 2, p 1]

/-- The change of coordinates on a joint, from the constituent's to the edge's: it reverses the
band in one of the two ways that keep its plane and the orientation of space. -/
def joinMap (s : Bool) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[10 - p 0, cond s (p 1) (-p 1), cond s (-p 2) (p 2)]

/-- The three kinds of constituents of a graph clasper: nodes, leaves and disk-leaves.

-/
inductive Constituent
  /-- A node: a disc with three ends. -/
  | node
  /-- A leaf: an annulus with one end. -/
  | leaf
  /-- A disk-leaf: a disc with one end, which the link may cross. -/
  | diskLeaf
  deriving DecidableEq

namespace Constituent

/-- The number of ends of a constituent. -/
def numEnds : Constituent → ℕ
  | node => 3
  | leaf => 1
  | diskLeaf => 1

/-- A constituent has at most three ends. -/
theorem numEnds_le (k : Constituent) : k.numEnds ≤ 3 := by cases k <;> simp [numEnds]

/-- The coordinates at an end of a constituent. -/
def turn (k : Constituent) (j : Fin k.numEnds) :
    EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
  nodeTurn (Fin.castLE k.numEnds_le j)

/-- The domain of a chart of a constituent: space, less the vertical axis for a leaf. -/
def domain : Constituent → Set (EuclideanSpace ℝ (Fin 3))
  | leaf => {p | p 0 ≠ 0 ∨ p 1 ≠ 0}
  | _ => univ

/-- The regular neighbourhood of a constituent in its chart: three boxes crossed at the origin
for a node, one box for a disk-leaf, one box less a vertical cylinder for a leaf. -/
def region : Constituent → Set (EuclideanSpace ℝ (Fin 3))
  | node => ⋃ j : Fin 3, nodeTurn j '' slab
  | leaf => slab ∩ {p | 1 / 4 ≤ p 0 ^ 2 + p 1 ^ 2}
  | _ => slab

end Constituent

/-- The regular neighbourhood of an edge in its chart. -/
def edgeRegion : Set (EuclideanSpace ℝ (Fin 3)) := ⋃ b, edgeTurn b '' slab

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J 1 M]

/-- A smooth open embedding of an open subset of space that carries the standard frame to
positive frames. -/
def IsPositiveEmbeddingOn (o : ManifoldOrientation J M) (U : Set (EuclideanSpace ℝ (Fin 3)))
    (e : EuclideanSpace ℝ (Fin 3) → M) : Prop :=
  IsOpenEmbedding (U.domRestrict e) ∧ ContMDiffOn (𝓡 3) J ∞ e U ∧
    ∃ h : finrank ℝ E = 3, ∀ p ∈ U, IsPositiveFrame (o.orient (e p))
      fun i => differential (𝓡 3) J e p (EuclideanSpace.single (Fin.cast h i) (1 : ℝ))

end Clasper

open Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J 1 M]

/-- A graph clasper in an oriented three-manifold, that is, one for the empty link: finitely many
nodes, leaves and disk-leaves, joined by edges, so that a node has three ends and a leaf or
disk-leaf one.


-/
structure GraphClasper (o : ManifoldOrientation J M) where
  /-- The number of constituents. -/
  numConstituents : ℕ
  /-- The number of edges. -/
  numEdges : ℕ
  /-- The kind of each constituent. -/
  kind : Fin numConstituents → Constituent
  /-- Each end of a constituent is one of the two ends of exactly one edge. -/
  endEquiv : (Σ v, Fin (kind v).numEnds) ≃ Fin numEdges × Bool
  /-- The chart around a constituent. -/
  constituentChart : Fin numConstituents → EuclideanSpace ℝ (Fin 3) → M
  /-- The chart around an edge. -/
  edgeChart : Fin numEdges → EuclideanSpace ℝ (Fin 3) → M
  constituentChart_isPositiveEmbeddingOn : ∀ v,
    IsPositiveEmbeddingOn o (kind v).domain (constituentChart v)
  edgeChart_isPositiveEmbeddingOn : ∀ e, IsPositiveEmbeddingOn o univ (edgeChart e)
  constituents_disjoint : Pairwise fun v w =>
    Disjoint (constituentChart v '' (kind v).region) (constituentChart w '' (kind w).region)
  edges_disjoint : Pairwise fun e f =>
    Disjoint (edgeChart e '' edgeRegion) (edgeChart f '' edgeRegion)
  joined : ∀ x : Σ v, Fin (kind v).numEnds, ∃ s, ∀ p ∈ joint,
    constituentChart x.1 ((kind x.1).turn x.2 p) =
      edgeChart (endEquiv x).1 (edgeTurn (endEquiv x).2 (joinMap s p))
  inter_subset : ∀ v e, constituentChart v '' (kind v).region ∩ edgeChart e '' edgeRegion ⊆
    ⋃ (j : Fin (kind v).numEnds) (_ : (endEquiv ⟨v, j⟩).1 = e),
      constituentChart v '' ((kind v).turn j '' joint)

namespace GraphClasper

variable {o : ManifoldOrientation J M} (G : GraphClasper o)

/-- The regular neighbourhood `N_G` of a graph clasper: the regions of its constituents and
edges.

-/
def region : Set M :=
  (⋃ v, G.constituentChart v '' (G.kind v).region) ∪ ⋃ e, G.edgeChart e '' edgeRegion

/-- A piece of the model at the constituent end and at the edge end that make up the half of an
edge indexed by `i`. -/
def halfEdgeImage (i : Fin G.numEdges × Bool) (S : Set (EuclideanSpace ℝ (Fin 3))) : Set M :=
  G.constituentChart (G.endEquiv.symm i).1 ''
      ((G.kind (G.endEquiv.symm i).1).turn (G.endEquiv.symm i).2 '' S) ∪
    G.edgeChart i.1 '' (edgeTurn i.2 '' S)

/-- The disk-leaf `v` meets the set `γ` transversally in the finitely many points `P` of its
disc. -/
def DiskLeafMeets (γ : Set M) (v : Fin G.numConstituents) (P : Finset (ℝ × ℝ)) : Prop :=
  (∀ a ∈ P, a.1 ∈ Ioo (-1 / 2 : ℝ) 4 ∧ a.2 ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) ∧
    ∀ p ∈ slab, G.constituentChart v p ∈ γ ↔ (p 0, p 1) ∈ P

/-- The clasper is a clasper for the link `γ`: the link misses the edges, nodes and leaves and
crosses each disk-leaf transversally in finitely many points.

-/
def IsFor (γ : Set M) : Prop :=
  (∀ e, Disjoint (G.edgeChart e '' edgeRegion) γ) ∧ ∀ v,
    (G.kind v = .diskLeaf → ∃ P, G.DiskLeafMeets γ v P) ∧
      (G.kind v ≠ .diskLeaf → Disjoint (G.constituentChart v '' (G.kind v).region) γ)

/-- A clasper is simple for the link `γ` when every disk-leaf crosses it in exactly one point.
-/
def IsSimpleFor (γ : Set M) : Prop :=
  G.IsFor γ ∧ ∀ v, G.kind v = .diskLeaf → ∃ P, G.DiskLeafMeets γ v P ∧ P.card = 1

/-- Two constituents are adjacent when some edge has an end at each of them. -/
def Adjacent (v w : Fin G.numConstituents) : Prop :=
  ∃ (i : Fin (G.kind v).numEnds) (j : Fin (G.kind w).numEnds),
    (G.endEquiv ⟨v, i⟩).1 = (G.endEquiv ⟨w, j⟩).1

/-- Two constituents lie in one component when a chain of edges joins them. -/
def InSameComponent : Fin G.numConstituents → Fin G.numConstituents → Prop :=
  Relation.ReflTransGen G.Adjacent

/-- A connected graph clasper: it has a constituent, and any two lie in one component.
-/
def IsConnected : Prop :=
  0 < G.numConstituents ∧ ∀ v w, G.InSameComponent v w

/-- A tree clasper: connected, with one edge fewer than constituents, so that nodes and edges
form a tree.
-/
def IsTree : Prop := G.IsConnected ∧ G.numEdges + 1 = G.numConstituents

/-- An admissible graph clasper: every component has a disk-leaf.
-/
def IsAdmissible : Prop := ∀ v, ∃ w, G.InSameComponent v w ∧ G.kind w = .diskLeaf

/-- A strict graph clasper: admissible and without leaves.
-/
def IsStrict : Prop := G.IsAdmissible ∧ ∀ v, G.kind v ≠ .leaf

/-- An allowable graph clasper, one for the empty link none of whose components is a basic
clasper: it has no disk-leaf, and every component has a node.

-/
def IsAllowable : Prop :=
  (∀ v, G.kind v ≠ .diskLeaf) ∧ ∀ v, ∃ w, G.InSameComponent v w ∧ G.kind w = .node

/-- The number of nodes, which is the degree of an allowable connected graph clasper.
-/
def numNodes : ℕ := Nat.card {v // G.kind v = .node}

/-- The degree of a strict tree clasper, the number of its nodes plus one, and of a strict forest
clasper, the least degree of its component trees.

-/
def treeDegree : ℕ :=
  (⨅ v, Nat.card {w // G.InSameComponent v w ∧ G.kind w = .node}) + 1

/-- On a connected clasper the degree counts all the nodes. -/
theorem treeDegree_eq (h : G.IsConnected) : G.treeDegree = G.numNodes + 1 := by
  have : Nonempty (Fin G.numConstituents) := ⟨⟨0, h.1⟩⟩
  have e : ∀ v, Nat.card {w // G.InSameComponent v w ∧ G.kind w = .node} = G.numNodes := fun v =>
    Nat.card_congr (Equiv.subtypeEquivRight fun w => and_iff_right (h.2 v w))
  rw [treeDegree, iInf_congr e, ciInf_const]

/-- The A-degree: for each component the number of its nodes and disk-leaves, and the least of
these numbers over the components.

-/
def aDegree : ℕ :=
  ⨅ v, Nat.card {w // G.InSameComponent v w ∧ G.kind w ≠ .leaf}

end GraphClasper

end Canon
