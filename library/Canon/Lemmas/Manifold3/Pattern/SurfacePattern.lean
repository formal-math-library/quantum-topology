/-
Patterns of faces whose cells make a surface.
-/
import Canon.Lemmas.GroupTheory.CoxeterExtension.Basic
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Set.Card
import Mathlib.Data.Sign.Defs
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Patterns on surfaces

The faces of a right-angled pattern on a surface have an adjacency graph whose triangles are the
vertices of the pattern and whose induced squares are its ideal vertices: every edge lies in two of
these cells and the cells at a face are connected about it, in a circle or, at a face with infinite
stabiliser, in a line.  The Euler characteristic of the pattern counts the orbits of cells, each
weighted by the inverse of the order of its stabiliser, an infinite one weighing nothing.

## Main definitions

* `Manifold3.Pattern.IsSquare`, `Manifold3.Pattern.IsIsolated`: an induced square, one that shares
  no side with another.
* `Manifold3.Pattern.IsOrientation`: a sign of the triangles that orients the surface, by
  `Manifold3.Pattern.IsCornerSign`.
* `Manifold3.Pattern.IsSurfacePattern`: the conditions.
* `Manifold3.Pattern.patternEuler`: the Euler characteristic.

This file contains auxiliary definitions only.
-/

noncomputable section

namespace Manifold3.Pattern

/-- An induced square of a graph. -/
def IsSquare {F : Type} (D : SimpleGraph F) (a b c d : F) : Prop :=
  D.Adj a b ∧ D.Adj b c ∧ D.Adj c d ∧ D.Adj d a ∧ a ≠ c ∧ b ≠ d ∧ ¬ D.Adj a c ∧ ¬ D.Adj b d

/-- A square each of whose sides lies in a triangle: no other ideal vertex shares a side. -/
def IsIsolated {F : Type} (D : SimpleGraph F) (a b c d : F) : Prop :=
  IsSquare D a b c d ∧ (∃ w, D.Adj a w ∧ D.Adj b w) ∧ (∃ w, D.Adj b w ∧ D.Adj c w) ∧
    (∃ w, D.Adj c w ∧ D.Adj d w) ∧ ∃ w, D.Adj d w ∧ D.Adj a w

/-- A corner of a cell: `a` and `b` are neighbours of `u` in one triangle or induced square. -/
def IsCorner {F : Type} (D : SimpleGraph F) (u a b : F) : Prop :=
  D.Adj u a ∧ D.Adj u b ∧ (D.Adj a b ∨ ∃ c, IsSquare D a u b c)

/-- A sign of the corners that orients the surface and continues the sign of the triangles: the
two readings of a corner are opposite, the corners of one cell agree, and the two cells at an edge
are oriented alike. -/
def IsCornerSign {F : Type} (D : SimpleGraph F) (σ τ : F → F → F → SignType) : Prop :=
  (∀ u a b, IsCorner D u a b → τ u a b ≠ 0 ∧ τ u b a = -τ u a b) ∧
    (∀ u a b b', IsCorner D u a b → IsCorner D u a b' → b ≠ b' → τ u a b' = -τ u a b) ∧
    (∀ u a b, D.Adj u a → D.Adj a b → D.Adj b u → τ u a b = σ u a b ∧ τ a b u = τ u a b) ∧
    ∀ a b c d, IsSquare D a b c d → τ b c a = τ a b d

/-- The sign of the triangles is an orientation of the surface of the pattern: it extends to all
corners of cells. -/
def IsOrientation {F : Type} (D : SimpleGraph F) (σ : F → F → F → SignType) : Prop :=
  ∃ τ : F → F → F → SignType, IsCornerSign D σ τ

/-- The triangles and induced squares of the faces make a surface on which the group acts with
finitely many orbits and finitely many colours. -/
structure IsSurfacePattern (G : Type) [Group G] {F : Type} [MulAction G F] (D : SimpleGraph F) :
    Prop where
  /-- The group preserves adjacency. -/
  invariant : CoxeterExtension.IsInvariant G D
  /-- Finitely many faces up to the group. -/
  finite_faces : ∃ E : Finset F, ∀ u, ∃ g : G, g • u ∈ E
  /-- Finitely many pairs of adjacent faces up to the group. -/
  finite_adj : ∃ E : Finset (F × F), ∀ u v, D.Adj u v → ∃ g : G, (g • u, g • v) ∈ E
  /-- An invariant colouring with finitely many colours. -/
  exists_colouring : ∃ (n : ℕ) (c : F → Fin n),
    (∀ u v, D.Adj u v → c u ≠ c v) ∧ ∀ (g : G) u, c (g • u) = c u
  /-- No four faces are pairwise adjacent. -/
  cliqueFree : D.CliqueFree 4
  /-- An edge lies in two cells; so no other triangle and no other induced square is there. -/
  two_cells : ∀ u v, D.Adj u v →
    {w | D.Adj u w ∧ D.Adj v w}.encard + {e : F × F | IsSquare D u v e.1 e.2}.encard = 2
  /-- Opposite faces at an ideal vertex have no common neighbour but the other two. -/
  eq_or_eq_of_adj : ∀ a b c d, IsSquare D a b c d → ∀ w, D.Adj a w → D.Adj c w → w = b ∨ w = d
  /-- The cells at a face are connected about it. -/
  link_connected : ∀ u a b, D.Adj u a → D.Adj u b → Relation.ReflTransGen (fun a b =>
    D.Adj u a ∧ D.Adj u b ∧ (D.Adj a b ∨ ∃ c, IsSquare D a u b c)) a b

/-- The number of orbits in a set, each weighted by the inverse order of its stabiliser. -/
def orbitWeight (G : Type) [Group G] {α : Type} [MulAction G α] (s : Set α) : ℚ :=
  ∑ᶠ o : MulAction.orbitRel.Quotient G α,
    s.indicator (fun a => ((Nat.card (MulAction.stabilizer G a) : ℚ))⁻¹) o.out

/-- The Euler characteristic of the surface of a pattern: faces less edges plus cells, an edge,
a triangle and a square being counted once in two, six and eight orders. -/
def patternEuler (G : Type) [Group G] {F : Type} [MulAction G F] (D : SimpleGraph F) : ℚ :=
  orbitWeight G (Set.univ : Set F) - orbitWeight G {e : F × F | D.Adj e.1 e.2} / 2 +
    orbitWeight G {t : F × F × F | D.Adj t.1 t.2.1 ∧ D.Adj t.2.1 t.2.2 ∧ D.Adj t.2.2 t.1} / 6 +
    orbitWeight G {t : F × F × F × F | IsSquare D t.1 t.2.1 t.2.2.1 t.2.2.2} / 8

end Manifold3.Pattern

end
