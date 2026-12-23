/-
Closed components of a preimage and maps by walks relative to a first one.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.SplitMap
import Canon.Lemmas.NormalSurfaces.Knottedness.SubPattern

/-!
# Insides of closed components

A map by walks of a complex of cells with a split map of a surface is taken relative to a first
map when short tracks conjugate one into the other, without moving the boundary.  Some closed
components of the surface bound simply connected insides: a set of nodes of the split graph that
is closed under its steps, and in which, with the surface around it, every closed walk is null in
the complex.  These are the data from which the closed components are dropped.

## Main definitions

* `PatternedComplex.IsTriangular`: complexes of triangles.
* `PatternedComplex.Pattern.IsDropped`: the points at a set of nodes.
* `PatternedComplex.Pattern.InsideStep`, `PatternedComplex.Pattern.IsInside`.
* `PatternedComplex.Pattern.IsRelativeSplitMap`: a split map relative to a first map by walks.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open LowDimensionalTopology.Tower StateCircles

/-- The regions are the triangles of a simplicial complex: every three vertices of a cell span one
of them, and the darts with the same two ends are joined round their edge. -/
structure IsTriangular (C : PatternedComplex) : Prop where
  next_next_next : ∀ d, C.next (C.next (C.next d)) = d
  next_ne : ∀ d, C.next d ≠ d
  loopless : ∀ d, C.vertexOf d ≠ C.vertexOf (C.flip d)
  /-- Every edge of a cell has a dart. -/
  exists_dart : ∀ a b, C.CellFill a a b → a ≠ b →
    ∃ d, C.vertexOf d = a ∧ C.vertexOf (C.flip d) = b
  /-- Every three vertices of a cell span a region, in one of the two orders. -/
  exists_region : ∀ a b c, C.CellFill a b c → a ≠ b → b ≠ c → a ≠ c →
    ∃ d, C.vertexOf (C.next d) = b ∧
      ((C.vertexOf d = a ∧ C.vertexOf (C.next (C.next d)) = c) ∨
        (C.vertexOf d = c ∧ C.vertexOf (C.next (C.next d)) = a))
  /-- The darts from one vertex to another are joined round their edge. -/
  linked : ∀ d e, C.vertexOf d = C.vertexOf e → C.vertexOf (C.flip d) = C.vertexOf (C.flip e) →
    Relation.EqvGen (fun x y => C.kind x = .glued ∧ y = C.flip (C.glue x)) d e

end NormalSurfaces.Knottedness.PatternedComplex

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open LowDimensionalTopology.Tower StateCircles

variable {C : PatternedComplex} (P : C.Pattern)

/-- A point with a side in a set of nodes. -/
def IsDropped (In : P.SplitNode → Prop) (p : Point P.count) : Prop :=
  ∃ b, In (.inl (p, b))

/-- A step in a set of nodes, along the surface at it, or through that surface. -/
def InsideStep (s : Point P.count → Bool) (In : P.SplitNode → Prop) (u v : P.SplitNode) : Prop :=
  (P.SplitStep s u v ∧ In u) ∨
    (∃ p q b, P.SurfaceStep p q ∧ P.IsDropped In p ∧ u = .inl (p, b) ∧ v = .inl (q, b)) ∨
      ∃ p b, P.IsDropped In p ∧ u = .inl (p, b) ∧ v = .inl (p, !b)

/-- The set `In` is the union of the insides of some closed components. -/
structure IsInside (s : Point P.count → Bool) (In : P.SplitNode → Prop) : Prop where
  /-- The set is a union of classes of the split graph. -/
  step_iff : ∀ u v, P.SplitStep s u v → (In u ↔ In v)
  /-- The boundary is outside. -/
  vertex_lake : ∀ d, C.kind d ≠ .glued → ¬ In (.inr (C.vertexOf d))
  /-- The points on the boundary are kept. -/
  point_lake : ∀ p : Point P.count, C.kind p.1 ≠ .glued → ¬ P.IsDropped In p
  /-- An inside has a frontier. -/
  exists_exposed : ∀ u, In u → ∃ p b, P.IsDropped In p ∧ ¬ In (.inl (p, b)) ∧
    Relation.ReflTransGen (P.InsideStep s In) u (.inl (p, b))
  /-- The frontier of an inside is connected. -/
  connected : ∀ p q b c, P.IsDropped In p → P.IsDropped In q → ¬ In (.inl (p, b)) →
    ¬ In (.inl (q, c)) → Relation.ReflTransGen (P.InsideStep s In) (.inl (p, b)) (.inl (q, c)) →
      Relation.ReflTransGen P.SurfaceStep p q
  /-- An inside is simply connected in the complex. -/
  null : ∀ (u : P.SplitNode) (l : List P.SplitNode), (u :: l).IsChain (P.InsideStep s In) →
    (u :: l).getLast? = some u →
    ∃ n, MovesWithin C.CellFill n ((u :: l).map P.nodeVertex) [P.nodeVertex u]

variable {V : Type*}

/-- A split map over `f`, `π`, a map by walks within `B` that the tracks `θ` conjugate into the
first map `f₀`, `π₀`; on the boundary it is the first map. -/
structure IsRelativeSplitMap (F : V → V → V → Prop) (X : V → V → Prop) (pos : V → V → Prop)
    (f₀ : C.Vertex → V) (π₀ : C.Vertex → C.Vertex → List V) (B : ℕ)
    (f : C.Vertex → V) (π : C.Vertex → C.Vertex → List V) (θ : C.Vertex → List V)
    (s : Point P.count → Bool) (r : Point P.count → V × V) (τ : Point P.count → List V) : Prop
    extends IsSplitMap F X pos f π B s r τ where
  walkMap : IsWalkMap C.CellFill F B B f π
  reverse : ∀ a b, π b a = (π a b).reverse
  track_base : ∀ a, IsTrack F B (θ a) (f a) (f₀ a)
  /-- The tracks conjugate the map into the first one. -/
  homotopic : ∀ a b, C.CellFill a a b →
    ∃ n, MovesWithin F n (π a b) (θ a ++ (π₀ a b ++ (θ b).reverse))
  boundary : ∀ d, C.kind d ≠ .glued → θ (C.vertexOf d) = [f₀ (C.vertexOf d)] ∧
    π (C.vertexOf d) (C.vertexOf (C.flip d)) = π₀ (C.vertexOf d) (C.vertexOf (C.flip d))

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
