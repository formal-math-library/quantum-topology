/-
The question of a signed coloured homeomorphism of listed pieces.
-/
import Canon.Lemmas.LowDimensionalTopology.ListedGroup.Pairing
import Canon.Manifold3.Incompressible
import Canon.Manifold3.TopologicalHaken
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.ListedGroup.Paths
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.ListedGroup.Sides
import Canon.Topology.PathTransport

/-!
# The piece problem

A piece is a listed Haken manifold with injective boundary and without a sphere in its boundary,
with signs on its tetrahedra whose chain lives on the sides, each side once, and a colour for each
label, alike on each side.  A homeomorphism of two pieces keeps the colours when the sides through
a boundary point and through its image have one colour.  It has a sign when it multiplies the cup
pairing of integral path transports of the boundary by that sign.

## Main definitions

* `LowDimensionalTopology.PieceInput`, `LowDimensionalTopology.IsPiece`.
* `LowDimensionalTopology.KeepsColours`, `LowDimensionalTopology.HasSign`, `LowDimensionalTopology.SignedHomeo`.

This file contains auxiliary definitions only.
-/

open LowDimensionalTopology.ListedGroup
open Manifold3 (tetrahedraSpace IsTetrahedronList IsTopologicalHaken)
open NormalSurfaces (tetraList)

noncomputable section

namespace LowDimensionalTopology

/-- A list, signs of its tetrahedra, and the colours of the labels. -/
abbrev PieceInput : Type := (ℕ × List (List ℕ)) × List Bool × List ℕ

namespace PieceInput

variable (x : PieceInput)

/-- The space of a piece. -/
abbrev space : Set (Fin (x.1.1 + 1) → ℝ) := tetrahedraSpace x.1

/-- The list of the sides of a piece, with the same bound on the labels. -/
abbrev sides : ℕ × List (List ℕ) := (x.1.1, sideList x.1)

/-- The colour of a side, read at its first label. -/
def colourOf (u : List ℕ) : ℕ := x.2.2.getD (u.getD 0 0) 0

open Classical in
/-- The value of an integral path transport of the boundary on a pair of labels. -/
def edgeValue (τ : PathTransport (tetrahedraSpace x.sides) (Multiplicative ℤ)) (a b : ℕ) : ℤ :=
  if h : SameMember x.sides a b then (τ.toFun (stepPath h)).toAdd else 0

/-- The cup pairing of two integral path transports of the boundary. -/
def sidePairing (σ τ : PathTransport (tetrahedraSpace x.sides) (Multiplicative ℤ)) : ℤ :=
  pairing (tetraList x.1) x.2.1 (sideList x.1) (x.edgeValue σ) (x.edgeValue τ)

end PieceInput

/-- **The inputs of the piece problem.** -/
structure IsPiece (x : PieceInput) : Prop where
  /-- The members are tetrahedra. -/
  isTetrahedronList : IsTetrahedronList x.1
  /-- The space is a Haken manifold. -/
  isHaken : IsTopologicalHaken x.space
  /-- Its boundary is injective on fundamental groups. -/
  pi1Injective : Manifold3.IsPi1Injective (TopManifold.boundary 3 x.space)
  /-- No boundary component is a sphere. -/
  noSphere : ∀ a : TopManifold.boundary 3 x.space,
    IsEmpty (connectedComponent a ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  /-- The chain of the signed tetrahedra lives on the sides. -/
  bounds : boundsTest (tetraList x.1) x.2.1 (sideList x.1) = true
  /-- It takes every side once. -/
  side_coeff : ∀ u ∈ sideList x.1, faceCoeff (signedFaces (tetraList x.1) x.2.1) u = 1 ∨
    faceCoeff (signedFaces (tetraList x.1) x.2.1) u = -1
  /-- The three labels of a side have one colour. -/
  colour_side : ∀ u ∈ sideList x.1, ∀ a ∈ u, x.2.2.getD a 0 = x.colourOf u

variable (x y : PieceInput)

/-- A homeomorphism keeps the colours of the boundary. -/
def KeepsColours (h : x.space ≃ₜ y.space) : Prop :=
  ∀ p : x.space, ∀ u ∈ sideList x.1, ∀ u' ∈ sideList y.1,
    (p : Fin (x.1.1 + 1) → ℝ) ∈ tetrahedraSpace (x.1.1, [u]) →
    (h p : Fin (y.1.1 + 1) → ℝ) ∈ tetrahedraSpace (y.1.1, [u']) →
      x.colourOf u = y.colourOf u'

/-- A homeomorphism multiplies the pairing of the boundary by the sign: integral transports of
the two boundaries that correspond under it have pairings in that ratio. -/
def HasSign (h : x.space ≃ₜ y.space) (e : Bool) : Prop :=
  ∀ (g : C(tetrahedraSpace x.sides, tetrahedraSpace y.sides)),
    (∀ p : tetrahedraSpace x.sides, ∀ q : x.space, (q : Fin (x.1.1 + 1) → ℝ) = p →
      (h q : Fin (y.1.1 + 1) → ℝ) = g p) →
    ∀ (σ τ : PathTransport (tetrahedraSpace x.sides) (Multiplicative ℤ))
      (σ' τ' : PathTransport (tetrahedraSpace y.sides) (Multiplicative ℤ)),
      (∀ {a b} (γ : Path a b), σ.toFun γ = σ'.toFun (γ.map g.continuous)) →
      (∀ {a b} (γ : Path a b), τ.toFun γ = τ'.toFun (γ.map g.continuous)) →
        x.sidePairing σ τ = signOf e * y.sidePairing σ' τ'

/-- **The piece problem**: a homeomorphism that keeps the colours and has the sign. -/
def SignedHomeo (e : Bool) : Prop :=
  ∃ h : x.space ≃ₜ y.space, KeepsColours x y h ∧ HasSign x y h e

end LowDimensionalTopology
