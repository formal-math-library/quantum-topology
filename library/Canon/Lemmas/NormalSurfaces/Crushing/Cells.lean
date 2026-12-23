/-
The central cells of a flat normal surface.
-/
import Canon.Lemmas.NormalSurfaces.Crushing.FlatLevels

/-!
# The central cells

Flat coordinates leave in a tetrahedron without squares one central region, bounded by the planes
at height `η` above the outermost triangles and kept at distance `ε` from the edges, and in one
with squares two such regions, prisms between the two faces at either side.  Each is cut out by
affine forms, one for each of its sides.  The places at which a strip along an edge meets an arc
in a face are the rim points.

## Main definitions

* `NormalSurfaces.CoreSide`, `NormalSurfaces.coreForm`, `NormalSurfaces.centralCore`.
* `NormalSurfaces.PrismSide`, `NormalSurfaces.prismForm`, `NormalSurfaces.centralPrism`.
* `NormalSurfaces.centralRegion`: the union of the cells in the space.
* `NormalSurfaces.crushedForm`, `NormalSurfaces.crushedCore`: the cells after crushing.
* `NormalSurfaces.rimVertex`: the corners of the hexagons in the faces.

This file contains lemmas and auxiliary definitions only.
-/

open NormalSurface TetrahedralGluing

namespace NormalSurfaces

variable {τ : Type} (x : τ × Fin 10 → ℕ) (η ε : ℝ) (t : τ)

/-- The sides of a central region without squares: in the four faces, at the four corners, and
along the edges, an edge being named by the two coordinates that vanish on it. -/
abbrev CoreSide : Type := Fin 4 ⊕ Fin 4 ⊕ {P : Finset (Fin 4) // P.card = 2}

/-- The forms that are nonnegative on a central region without squares. -/
def coreForm : CoreSide → (Fin 4 → ℝ) → ℝ
  | .inl a, y => y a
  | .inr (.inl a), y => cornerLevel x t a y - triangles x t a - η
  | .inr (.inr P), y => ∑ i ∈ P.1, y i - ε

/-- The central region of a tetrahedron without squares. -/
def centralCore : Set (stdSimplex ℝ (Fin 4)) :=
  {y | ∀ i, 0 ≤ coreForm x η ε t i (y : Fin 4 → ℝ)}

/-- The sides of a prism read from one of its faces: the two faces, and for each corner of the
first face the side at that corner and the side along the edge opposite it. -/
abbrev PrismSide : Type := Bool ⊕ Fin 4 ⊕ Fin 4

/-- The forms that are nonnegative on the prism at the face `c` between squares of the type `k`;
the two labels `c` stand for no side. -/
def prismForm (k : Fin 3) (c : Fin 4) : PrismSide → (Fin 4 → ℝ) → ℝ
  | .inl e, y => if e then y (squareMate k c) else y c
  | .inr (.inl b), y =>
    if b = c then 1 else if b = squareMate k c then
      if IsNearSide k c then squareLevel x t k y - squares x t k - η
      else 1 - η - squareLevel x t k y
    else cornerLevel x t b y - triangles x t b - η
  | .inr (.inr b), y =>
    if b = c then 1 else if b = squareMate k c then y c + y (squareMate k c) - ε else y b - ε

/-- The prism at the face `c` of a tetrahedron with squares of the type `k`. -/
def centralPrism (k : Fin 3) (c : Fin 4) : Set (stdSimplex ℝ (Fin 4)) :=
  {y | ∀ i, 0 ≤ prismForm x η ε t k c i (y : Fin 4 → ℝ)}

/-- The central regions of one tetrahedron. -/
def centralCells (q : τ → Option (Fin 3)) : Set (stdSimplex ℝ (Fin 4)) :=
  (q t).elim (centralCore x η ε t) fun k => ⋃ c, centralPrism x η ε t k c

/-- The union of the central regions in the glued space. -/
def centralRegion (g : TetrahedralGluing τ) (q : τ → Option (Fin 3)) : Set g.space :=
  ⋃ t, (fun y => Quot.mk g.Glued ⟨t, y⟩) '' centralCells x η ε t q

/-- The forms that are nonnegative on the core of a crushed tetrahedron. -/
noncomputable def crushedForm : CoreSide → (Fin 4 → ℝ) → ℝ
  | .inl a, y => y a
  | .inr (.inl a), y => 3 / 4 - y a
  | .inr (.inr P), y => ∑ i ∈ P.1, y i - 1 / 16

/-- The core of a crushed tetrahedron: its corners and edges are cut away. -/
def crushedCore : Set (stdSimplex ℝ (Fin 4)) :=
  {y | ∀ i, 0 ≤ crushedForm i (y : Fin 4 → ℝ)}

/-- The union of the cores of a gluing. -/
def crushedRegion {σ : Type} (g : TetrahedralGluing σ) : Set g.space :=
  ⋃ t, (fun y => Quot.mk g.Glued ⟨t, y⟩) '' crushedCore

/-- The corner of the hexagon in the face `e 0` at which the arc at `e 1` meets the strip along
the side from `e 1` to `e 3`. -/
noncomputable def rimVertex (e : Equiv.Perm (Fin 4)) : Fin 4 → ℝ :=
  let y₁ := 1 - ε - (arcSum x (t, e 0) (e 1) + η - ε * edgeGaps x t (e 1) (e 2)) /
    edgeGaps x t (e 1) (e 3)
  fun i => ![0, y₁, ε, 1 - ε - y₁] (e.symm i)

/-- The smallness of the two margins. -/
structure IsMargin : Prop where
  /-- The height is positive. -/
  eta_pos : 0 < η
  /-- The height leaves room between two corners. -/
  eta_lt : η < 1 / 2
  /-- The distance from the edges is positive. -/
  eps_pos : 0 < ε
  /-- The distance from the edges is small against the height. -/
  eps_lt : ∀ t a b, 4 * ε * (edgeGaps x t a b + 1) < η

end NormalSurfaces
