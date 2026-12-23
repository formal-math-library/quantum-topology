import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Basic
import Mathlib.Algebra.Order.Group.Synonym
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fin.VecNotation

/-!
# Kuhn complexes of sets of grid cells

A cell of the grid is named by its least corner. The Kuhn triangulation cuts it into six
tetrahedra, one for each order of the axes: the corners met when the coordinates are raised one
after another in that order. Neighbouring cells agree on their common square, so a finite set of
cells gives a complex of tetrahedra.

## Main definitions

* `Canon.GridPoint`: integer triples in lexicographic order, with `GridPoint.coord`.
* `Canon.GridPoint.kuhnTet`: the tetrahedron of a cell and an order of the axes.
* `Canon.GridPoint.squareRim`: the four sides of a square of the grid.
* `Canon.GridPoint.kuhnComplex`: the complex of a finite set of cells.
-/

namespace Canon

open Finset

/-- A point of the integer grid, the points being ordered lexicographically. -/
abbrev GridPoint := ℤ ×ₗ ℤ ×ₗ ℤ

namespace GridPoint

/-- The three coordinates of a grid point. -/
def coord (a : GridPoint) : Fin 3 → ℤ :=
  ![(ofLex a).1, (ofLex (ofLex a).2).1, (ofLex (ofLex a).2).2]

/-- The grid point with given coordinates. -/
def ofCoord (f : Fin 3 → ℤ) : GridPoint := toLex (f 0, toLex (f 1, f 2))

/-- A point is built back from its coordinates. -/
@[simp]
theorem ofCoord_coord (a : GridPoint) : ofCoord (coord a) = a := rfl

/-- The coordinates of a point that is built from them. -/
@[simp]
theorem coord_ofCoord (f : Fin 3 → ℤ) : coord (ofCoord f) = f := by
  funext i; fin_cases i <;> rfl

/-- A point is known by its coordinates. -/
theorem coord_injective : Function.Injective coord :=
  Function.LeftInverse.injective ofCoord_coord

/-- Two points with equal coordinates are equal. -/
@[ext]
theorem ext {a b : GridPoint} (h : ∀ i, coord a i = coord b i) : a = b :=
  coord_injective (funext h)

/-- Coordinates add. -/
@[simp]
theorem coord_add (a b : GridPoint) : coord (a + b) = coord a + coord b := by
  funext i; fin_cases i <;> rfl

/-- The corner of the cell at `c` whose coordinates are raised by one on the axes in `S`. -/
def corner (c : GridPoint) (S : Finset (Fin 3)) : GridPoint :=
  c + ofCoord fun i => if i ∈ S then 1 else 0

/-- The coordinates of a corner. -/
@[simp]
theorem coord_corner (c : GridPoint) (S : Finset (Fin 3)) (i : Fin 3) :
    coord (corner c S) i = coord c i + if i ∈ S then 1 else 0 := by
  simp [corner]

/-- Different sets of raised axes give different corners. -/
theorem corner_injective (c : GridPoint) : Function.Injective (corner c) := fun S T h => by
  ext i
  have := congrArg (coord · i) h
  simp only [coord_corner] at this
  split_ifs at this <;> simp_all

/-- The empty set gives the least corner. -/
@[simp]
theorem corner_empty (c : GridPoint) : corner c ∅ = c := by ext i; simp

/-- The axes among the first `k` in the order `σ`. -/
def leadingAxes (σ : Equiv.Perm (Fin 3)) (k : Fin 4) : Finset (Fin 3) :=
  univ.filter fun i => (σ.symm i : ℕ) < k

/-- Leading axes are as many as asked for. -/
theorem card_leadingAxes (σ : Equiv.Perm (Fin 3)) (k : Fin 4) : (leadingAxes σ k).card = k := by
  revert σ k
  decide

/-- Different numbers of leading axes give different sets. -/
theorem leadingAxes_injective (σ : Equiv.Perm (Fin 3)) : Function.Injective (leadingAxes σ) :=
  fun k l h => Fin.ext (by rw [← card_leadingAxes σ k, ← card_leadingAxes σ l, h])

/-- The tetrahedron of the Kuhn triangulation in the cell at `c` for the order `σ` of the axes. -/
def kuhnTet (c : GridPoint) (σ : Equiv.Perm (Fin 3)) : Finset GridPoint :=
  univ.image fun k => corner c (leadingAxes σ k)

/-- A Kuhn tetrahedron has four vertices. -/
theorem card_kuhnTet (c : GridPoint) (σ : Equiv.Perm (Fin 3)) : (kuhnTet c σ).card = 4 := by
  rw [kuhnTet, card_image_of_injective _ fun k l h => leadingAxes_injective σ
    (corner_injective c h),
    card_univ, Fintype.card_fin]

/-- The sides of the square that is the upper face of the cell at `c` across the axis `i`. -/
def squareRim (c : GridPoint) (i : Fin 3) : Finset (Finset GridPoint) :=
  ({i}ᶜ : Finset (Fin 3)).biUnion fun j =>
    (({j}ᶜ : Finset (Fin 3)).powerset.filter (i ∈ ·)).image fun S =>
      {corner c S, corner c (insert j S)}

/-- The complex of the Kuhn tetrahedra of a set of cells. -/
def kuhnComplex (Q : Finset GridPoint) : TetraComplex GridPoint where
  tets := Q.biUnion fun c => univ.image (kuhnTet c)
  card_of_mem s hs := by
    obtain ⟨c, -, hs⟩ := mem_biUnion.1 hs
    obtain ⟨σ, -, rfl⟩ := mem_image.1 hs
    exact card_kuhnTet c σ

/-- The tetrahedra of the complex of a set of cells. -/
theorem mem_kuhnComplex {Q : Finset GridPoint} {s : Finset GridPoint} :
    s ∈ (kuhnComplex Q).tets ↔ ∃ c ∈ Q, ∃ σ, kuhnTet c σ = s := by
  simp [kuhnComplex]

end GridPoint

end Canon
