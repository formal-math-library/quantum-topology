/-
Small models of flag surfaces, with the sides of twisted products over them.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.BaseFlags
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.ConvexFan
import Canon.Lemmas.LowDimensionalTopology.Tower.PiecesOn

/-!
# Small models of flag surfaces

A flag surface is the complex of the triangles vertex, edge, face of its flags, on weights on its
cells.  A model is a piecewise affine bijection onto the weights on the triangles of another
complex, linear on the special cells.  Over it a twisted product has sides: closed regions of a flag over a triangle of the model cover both complexes,
for each a bit says whether the upper side of the flag is the upper side of the triangle, and for
a triangle and a vertex another whether the upper side of the triangle is the upper end over the
vertex.

## Main definitions

* `LowDimensionalTopology.Tower.Bundle.FlagSurface.flagCells`, `specialFaces`.
* `LowDimensionalTopology.Tower.Bundle.BaseModel`.
-/

open Set

noncomputable section

namespace LowDimensionalTopology.Tower.Bundle

namespace FlagSurface

variable {Φ : Type} (B : FlagSurface Φ)

/-- All cells, by their kinds. -/
abbrev CellPoint : Type :=
  Σ k : Fin 3, B.Cell k

/-- The cells of a flag. -/
def flagCells [DecidableEq B.CellPoint] (φ : Φ) : Finset B.CellPoint :=
  {⟨0, B.cellOf 0 φ⟩, ⟨1, B.cellOf 1 φ⟩, ⟨2, B.cellOf 2 φ⟩}

/-- The vertices and the edges whose ends are all special. -/
def specialFaces [DecidableEq B.CellPoint] (special : B.CellPoint → Prop) :
    Set (Finset B.CellPoint) :=
  {s | ∃ φ, s ⊆ B.flagCells φ ∧ ∀ p ∈ s, special p}

end FlagSurface

variable {Φ : Type} {B : FlagSurface Φ} [Fintype B.CellPoint] [DecidableEq B.CellPoint] {n : ℕ}

/-- A model with `s` triangles and `K` pieces of a flag surface, with the sides of the product of
the labels, the cells of `special` being vertices of it. -/
structure BaseModel (L : ProductLabels B n) (special : B.CellPoint → Prop) (s K : ℕ) where
  /-- The vertices. -/
  Vertex : Type
  /-- The vertices are finitely many. -/
  [fintypeVertex : Fintype Vertex]
  /-- Equality of vertices can be decided. -/
  [decidableEqVertex : DecidableEq Vertex]
  /-- The triangles. -/
  tri : Finset (Finset Vertex)
  card_tri : tri.card ≤ s
  card_mem : ∀ μ ∈ tri, μ.card = 3
  /-- The map. -/
  map : (B.CellPoint → ℝ) → Vertex → ℝ
  /-- Its inverse. -/
  inv : (Vertex → ℝ) → B.CellPoint → ℝ
  bijOn : BijOn map (trianglesSpace (range B.flagCells)) (trianglesSpace ↑tri)
  invOn : InvOn inv map (trianglesSpace (range B.flagCells)) (trianglesSpace ↑tri)
  continuousOn_map : ContinuousOn map (trianglesSpace (range B.flagCells))
  continuousOn_inv : ContinuousOn inv (trianglesSpace ↑tri)
  pieces_map : HasPiecesOn K map (trianglesSpace (range B.flagCells))
  pieces_inv : HasPiecesOn K inv (trianglesSpace ↑tri)
  /-- The vertices of the special cells. -/
  place : B.CellPoint → Vertex
  map_special : ∀ σ ∈ B.specialFaces special, ∀ x ∈ weightsOn σ,
    map x = fun w => ∑ p ∈ σ, if place p = w then x p else 0
  place_injOn : InjOn place {p | special p}
  /-- Special vertex cells with one label are one if their places lie in triangles that meet. -/
  eq_of_lab : ∀ μ ∈ tri, ∀ μ' ∈ tri, ∀ φ ψ l l', L.lab φ 0 l = L.lab ψ 0 l' →
    special ⟨0, B.cellOf 0 φ⟩ → special ⟨0, B.cellOf 0 ψ⟩ →
      place ⟨0, B.cellOf 0 φ⟩ ∈ μ → place ⟨0, B.cellOf 0 ψ⟩ ∈ μ' → (μ ∩ μ').Nonempty →
        B.cellOf 0 φ = B.cellOf 0 ψ
  /-- Whether the upper side of the flag is the lower side of the triangle. -/
  side : Φ → Finset Vertex → Bool
  /-- Whether the upper side of the triangle is the lower end over the vertex. -/
  endBit : Finset Vertex → Vertex → Bool
  /-- The part of a flag over a triangle on which the side is defined. -/
  reg : Φ → Finset Vertex → Set (B.CellPoint → ℝ)
  isClosed_reg : ∀ φ μ, IsClosed (reg φ μ)
  reg_subset : ∀ φ μ, ∀ x ∈ reg φ μ, x ∈ weightsOn (B.flagCells φ) ∧ map x ∈ weightsOn μ
  /-- The parts cover the surface. -/
  exists_reg : ∀ x ∈ trianglesSpace (range B.flagCells), ∃ φ, ∃ μ ∈ tri, x ∈ reg φ μ
  /-- They cover each triangle. -/
  exists_reg_inv : ∀ μ ∈ tri, ∀ y ∈ weightsOn μ, ∃ φ, inv y ∈ reg φ μ
  /-- At a common point the sides agree. -/
  coherent : ∀ φ φ', ∀ μ ∈ tri, ∀ μ' ∈ tri, ∀ x ∈ reg φ μ, x ∈ reg φ' μ' →
    ∀ k, x ⟨k, B.cellOf k φ⟩ ≠ 0 → ∀ w, map x w ≠ 0 → ∀ b : Bool,
      L.lab φ' k (flipLevel (xor (xor (side φ μ) (endBit μ w))
        (xor (side φ' μ') (endBit μ' w))) (some b)) = L.lab φ k (some b)

end LowDimensionalTopology.Tower.Bundle
