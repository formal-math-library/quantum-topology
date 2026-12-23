/-
Sides of the pieces of given coordinates.
-/
import Canon.Lemmas.NormalSurface.Gluing.CellStructure
import Mathlib.Data.ZMod.Basic

/-!
# Coorientations of the cells

A side of a piece is a value `ν p : ZMod 2`.  It is read at the corners that the piece cuts off:
as `ν p` where `NormalSurface.pieceLayer` counts the pieces of the type upwards, and as the other
value where it counts them downwards, that is, for a square at the corners off the side of the
corner `0`.  Coordinates are coorientable when some choice of sides reads the same at the common
arc of every two adjacent pieces.

## Main definitions

* `NormalSurface.layerReversal`: where the numbering of the pieces of a type is reversed.
* `TetrahedralGluing.IsCoorientable`.

This file contains lemmas and auxiliary definitions only.
-/

namespace NormalSurface

/-- One at the corners where the pieces of the type `k` are numbered downwards, else zero. -/
def layerReversal (k : Fin 10) (b : Fin 4) : ZMod 2 :=
  if k.val ≠ b.val ∧ k.val < 7 ∧ ¬(b.val = 0 ∨ b.val = k.val - 3) then 1 else 0

end NormalSurface

namespace TetrahedralGluing

open NormalSurface

variable {τ : Type} (g : TetrahedralGluing τ)

/-- The pieces have sides that agree across the arcs. -/
def IsCoorientable (x : τ × Fin 10 → ℕ) : Prop :=
  ∃ ν : τ × Fin 10 × ℕ → ZMod 2, ∀ p q : τ × Fin 10 × ℕ, ∀ a b i, a ≠ b → IsPieceArc x p a b i →
    q.1 = (g.partner (p.1, a)).1 →
    IsPieceArc x q (g.partner (p.1, a)).2 (g.vertexMap (p.1, a) b) i →
      ν p + layerReversal p.2.1 b = ν q + layerReversal q.2.1 (g.vertexMap (p.1, a) b)

end TetrahedralGluing
