/-
Two-coloured patterns on the boundary of a three-manifold and the cover they give.
-/
import Canon.TopManifold.Boundary
import Canon.Lemmas.GroupTheory.CoxeterExtension.Basic
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Two-coloured boundary patterns and colour covers

Discs of two colours on the boundary of a three-manifold meet, one of each colour, in arcs.  Near
every point the manifold looks like an octant with the discs of the two colours on its first two
sides, and what the discs leave of the boundary are squares and whole components.  Four copies
of the manifold glued along the discs, a copy for each pair of signs, make a manifold whose
boundary comes from the squares and the whole components only.

## Main definitions

* `Manifold3.ColourPattern`: the pattern;
* `Manifold3.ColourPattern.Cover`: the four copies glued;
* `Manifold3.ColourPattern.LiftedFace`, `Manifold3.ColourPattern.faceGraph`: the discs over a map
  to the manifold and their graph of adjacency.

This file contains auxiliary definitions only.
-/

noncomputable section

open Set Topology TopManifold
open scoped unitInterval

namespace Manifold3

/-- Discs of two colours on the boundary of a three-manifold, meeting in arcs. -/
structure ColourPattern (N : Type) [TopologicalSpace N] where
  /-- The discs. -/
  Face : Type
  /-- There are finitely many. -/
  finite_face : Finite Face
  /-- Their colours: `true` for the shaded ones. -/
  colour : Face → Bool
  /-- The point set of a disc. -/
  face : Face → Set N
  /-- It is a disc. -/
  exists_disc : ∀ f, ∃ e : Metric.closedBall (0 : ℂ) 1 → N, IsEmbedding e ∧ range e = face f
  /-- It lies in the boundary. -/
  face_subset : ∀ f, face f ⊆ boundary 3 N
  /-- Discs of one colour are disjoint. -/
  disjoint_face : ∀ f g, f ≠ g → colour f = colour g → Disjoint (face f) (face g)
  /-- Two discs that meet have one arc in common. -/
  inter_arc : ∀ f g, colour f ≠ colour g → (face f ∩ face g).Nonempty →
    ∃ α : I → N, IsEmbedding α ∧ range α = face f ∩ face g
  /-- A shaded disc meets three plain ones. -/
  ncard_shaded : ∀ f, colour f = true →
    {g | colour g = false ∧ (face f ∩ face g).Nonempty}.ncard = 3
  /-- Two plain discs meet at most two shaded discs in common. -/
  ncard_plain : ∀ g g', g ≠ g' → colour g = false → colour g' = false →
    {f | colour f = true ∧ (face f ∩ face g).Nonempty ∧ (face f ∩ face g').Nonempty}.ncard ≤ 2
  /-- Two shaded discs meet at most two plain discs in common. -/
  ncard_shaded_pair : ∀ f f', f ≠ f' → colour f = true → colour f' = true →
    {g | colour g = false ∧ (face f ∩ face g).Nonempty ∧ (face f' ∩ face g).Nonempty}.ncard ≤ 2
  /-- Near every point the space is an octant with the colours on two of its sides. -/
  exists_octantChart : ∀ x : N, ∃ φ : OpenPartialHomeomorph N (EuclideanQuadrant 3),
    x ∈ φ.source ∧ ∀ y ∈ φ.source,
      ((∃ f, colour f = true ∧ y ∈ face f) ↔ (φ y).1 0 = 0) ∧
      ((∃ f, colour f = false ∧ y ∈ face f) ↔ (φ y).1 1 = 0)
  /-- A component of the boundary that the discs do not miss is covered by discs and squares,
  the squares with the shaded discs on two opposite sides and the plain ones on the other two. -/
  exists_square : ∀ x ∈ boundary 3 N, (∀ f, x ∉ face f) →
    (∀ f, Disjoint (connectedComponentIn (boundary 3 N) x) (face f)) ∨
    ∃ q : I × I → N, IsEmbedding q ∧ range q ⊆ boundary 3 N ∧ x ∈ range q ∧
      ∀ s, ((∃ f, colour f = true ∧ q s ∈ face f) ↔ s.1 = 0 ∨ s.1 = 1) ∧
        ((∃ f, colour f = false ∧ q s ∈ face f) ↔ s.2 = 0 ∨ s.2 = 1)
  /-- Two shaded discs and two plain ones that each meet both of them bound a square. -/
  exists_square_of_quad : ∀ f f' g g', f ≠ f' → g ≠ g' →
    colour f = true → colour f' = true → colour g = false → colour g' = false →
    (face f ∩ face g).Nonempty → (face f ∩ face g').Nonempty →
    (face f' ∩ face g).Nonempty → (face f' ∩ face g').Nonempty →
    ∃ q : I × I → N, IsEmbedding q ∧ range q ⊆ boundary 3 N ∧
      (∀ s, ((∃ u, colour u = true ∧ q s ∈ face u) ↔ s.1 = 0 ∨ s.1 = 1) ∧
        ((∃ u, colour u = false ∧ q s ∈ face u) ↔ s.2 = 0 ∨ s.2 = 1)) ∧
      (∀ t, q (0, t) ∈ face f) ∧ (∀ t, q (1, t) ∈ face f') ∧
      (∀ t, q (t, 0) ∈ face g) ∧ ∀ t, q (t, 1) ∈ face g'

namespace ColourPattern

variable {N : Type} [TopologicalSpace N] (P : ColourPattern N)

/-- The union of the discs of one colour. -/
def colourSet (b : Bool) : Set N := ⋃ f ∈ {f | P.colour f = b}, P.face f

/-- Two copies of a point are identified when they differ only in colours of discs through it. -/
def glueSetoid : Setoid (N × (Bool → Bool)) where
  r p q := p.1 = q.1 ∧ ∀ b, p.1 ∉ P.colourSet b → p.2 b = q.2 b
  iseqv :=
    { refl := fun _ => ⟨rfl, fun _ _ => rfl⟩
      symm := fun h => ⟨h.1.symm, fun b hb => (h.2 b (h.1 ▸ hb)).symm⟩
      trans := fun h h' => ⟨h.1.trans h'.1,
        fun b hb => (h.2 b hb).trans (h'.2 b (h.1 ▸ hb))⟩ }

/-- The colour cover: four copies of the manifold glued along the discs. -/
def Cover : Type := Quotient P.glueSetoid

/-- The topology of the colour cover is that of the quotient. -/
instance : TopologicalSpace P.Cover :=
  inferInstanceAs (TopologicalSpace (Quotient P.glueSetoid))

/-- A copy of a point in the colour cover. -/
def Cover.mk (x : N) (c : Bool → Bool) : P.Cover := Quotient.mk P.glueSetoid (x, c)

/-- A disc over a map to the manifold: a disc and a component of its preimage. -/
def LiftedFace {W : Type} [TopologicalSpace W] (p : W → N) : Type :=
  {u : P.Face × Set W // ∃ w, p w ∈ P.face u.1 ∧ u.2 = connectedComponentIn (p ⁻¹' P.face u.1) w}

/-- The colour of a lifted disc. -/
def LiftedFace.colour {W : Type} [TopologicalSpace W] {p : W → N} (u : P.LiftedFace p) : Bool :=
  P.colour u.1.1

/-- Lifted discs are adjacent when they have different colours and meet. -/
def faceGraph {W : Type} [TopologicalSpace W] (p : W → N) : SimpleGraph (P.LiftedFace p) where
  Adj u v := P.colour u.1.1 ≠ P.colour v.1.1 ∧ (u.1.2 ∩ v.1.2).Nonempty
  symm := ⟨fun u v h => ⟨h.1.symm, inter_comm u.1.2 v.1.2 ▸ h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

end ColourPattern

/-- A graph of faces like that over a two-coloured pattern: bipartite, kept by a group acting
freely on the vertices, three plain neighbours at a shaded one, and at most two shaded ones next
to two plain ones. -/
structure IsMedialGraph (G : Type) [Group G] {F : Type} [MulAction G F] (D : SimpleGraph F)
    (κ : F → Bool) : Prop where
  /-- The group keeps adjacency. -/
  invariant : CoxeterExtension.IsInvariant G D
  /-- The group keeps the colours. -/
  colour_smul : ∀ (g : G) (u : F), κ (g • u) = κ u
  /-- Adjacent vertices have different colours. -/
  colour_ne : ∀ u v, D.Adj u v → κ u ≠ κ v
  /-- Only the identity fixes a vertex. -/
  eq_one_of_smul_eq : ∀ (g : G) (u : F), g • u = u → g = 1
  /-- A shaded vertex has three neighbours. -/
  ncard_neighbours : ∀ v, κ v = true → {a | D.Adj v a}.ncard = 3
  /-- Two plain vertices have at most two neighbours in common. -/
  ncard_common : ∀ a c, a ≠ c → κ a = false → κ c = false →
    {v | D.Adj v a ∧ D.Adj v c}.encard ≤ 2

end Manifold3

end
