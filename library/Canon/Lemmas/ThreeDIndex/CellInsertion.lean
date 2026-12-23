/-
Triangulations constructed by inserting tetrahedra into the canonical decomposition.
-/
import Canon.Lemmas.SpineCalculus.PolygonFlips.Basic
import Canon.ThreeDIndex.Subordinate

/-!
# Insertions into the canonical decomposition

A triangulation of a cusped hyperbolic manifold is constructed from its canonical decomposition as
follows.  A regular triangulation is inserted into each cell.  Where two cells meet in a face they
induce two triangulations of it; diagonal flips are chosen that lead from one to the other, and
the pillow between the cells is filled by gluing on one tetrahedron for each flip.

Here cells, faces, tetrahedra and triangles are lifted to hyperbolic space and given by their
vertices, points at infinity, and the choices are compatible with the deck transformations.

## Main definitions

* `SpineCalculus.CellInsertion`, `IsInsertion`: the choices and the conditions on them.
* `SpineCalculus.CellInsertion.Piece`, `IsPiece`, `Glued`: the tetrahedra and their gluings.
* `SpineCalculus.CellInsertion.IsMadeOf`: a triangulation consists of these tetrahedra.
-/

noncomputable section

open Hyperbolic TuraevViro TuraevViro.GluedTetrahedra
open scoped Classical Manifold MatrixGroups OnePoint

namespace SpineCalculus

/-- What is inserted into the cells and into the pillows between them. -/
structure CellInsertion where
  /-- The simplices of a cell. -/
  simplices : Finset (OnePoint ℂ) → Finset (Finset (OnePoint ℂ))
  /-- The cell `P₋` at a face. -/
  below : Finset (OnePoint ℂ) → Finset (OnePoint ℂ)
  /-- The cell `P₊` at a face. -/
  above : Finset (OnePoint ℂ) → Finset (OnePoint ℂ)
  /-- The number of flips at a face. -/
  height : Finset (OnePoint ℂ) → ℕ
  /-- The triangulations `t₋ = L₁, …, L_k = t₊` of a face, numbered from zero. -/
  stage : Finset (OnePoint ℂ) → ℕ → Finset (Finset (OnePoint ℂ))

namespace CellInsertion

/-- A tetrahedron inserted into a cell or into a pillow. -/
inductive Piece
  /-- The simplex `s` of the cell `P`. -/
  | solid (P s : Finset (OnePoint ℂ))
  /-- The tetrahedron glued on for the flip number `j` at the face `F`. -/
  | flat (F : Finset (OnePoint ℂ)) (j : ℕ)

/-- The tetrahedron moved by a map of the points at infinity. -/
def Piece.map (f : OnePoint ℂ → OnePoint ℂ) : Piece → Piece
  | solid P s => solid (P.image f) (s.image f)
  | flat F j => flat (F.image f) j

variable {X : Type*} [TopologicalSpace X] (S : CompleteStructure X) {k : ℕ}
  (g : Fin k → SL(2, ℂ)) (I : CellInsertion)

/-- `F` is the set of vertices of a common face of two cells. -/
def IsFace (F : Finset (OnePoint ℂ)) : Prop :=
  ∃ P P' : Finset (OnePoint ℂ), S.IsCanonicalCell g P ∧ S.IsCanonicalCell g P' ∧ P ≠ P' ∧
    P ∩ P' = F ∧ 3 ≤ F.card

/-- The triangulation of the face `F` induced by that of the cell `P`. -/
def induced (P F : Finset (OnePoint ℂ)) : Finset (Finset (OnePoint ℂ)) :=
  (F.powersetCard 3).filter fun t => ∃ s ∈ I.simplices P, t ⊆ s

/-- **The conditions on the choices**: the simplices of a cell form a regular triangulation of it;
the triangulations of a face start from the one induced by the cell `P₋` and lead by diagonal flips
to the one induced by the cell `P₊`; and all choices are compatible with the deck
transformations. -/
structure IsInsertion : Prop where
  regular : ∀ P : Finset (OnePoint ℂ), S.IsCanonicalCell g P →
    Geometry.IsRegularTriangulation (kleinPoint '' (P : Set (OnePoint ℂ)))
      {R | ∃ s ∈ I.simplices P, R = kleinPoint '' (s : Set (OnePoint ℂ))}
  cells : ∀ F, IsFace S g F → S.IsCanonicalCell g (I.below F) ∧ S.IsCanonicalCell g (I.above F) ∧
    I.below F ≠ I.above F ∧ I.below F ∩ I.above F = F
  stage_zero : ∀ F, IsFace S g F → I.stage F 0 = I.induced (I.below F) F
  isFlip : ∀ F, IsFace S g F → ∀ j < I.height F,
    PolygonFlips.IsFlip (I.stage F j) (I.stage F (j + 1))
  stage_height : ∀ F, IsFace S g F → I.stage F (I.height F) = I.induced (I.above F) F
  deck_cell : ∀ A : SL(2, ℂ), moebius A ∈ S.Γ → ∀ P : Finset (OnePoint ℂ), S.IsCanonicalCell g P →
    I.simplices (P.image (moebiusAtInfinity A)) =
      (I.simplices P).image (Finset.image (moebiusAtInfinity A))
  deck_face : ∀ A : SL(2, ℂ), moebius A ∈ S.Γ → ∀ F, IsFace S g F →
    I.below (F.image (moebiusAtInfinity A)) = (I.below F).image (moebiusAtInfinity A) ∧
      I.above (F.image (moebiusAtInfinity A)) = (I.above F).image (moebiusAtInfinity A) ∧
      I.height (F.image (moebiusAtInfinity A)) = I.height F ∧
      ∀ j, I.stage (F.image (moebiusAtInfinity A)) j =
        (I.stage F j).image (Finset.image (moebiusAtInfinity A))

/-- The tetrahedra of the construction. -/
def IsPiece : Piece → Prop
  | .solid P s => S.IsCanonicalCell g P ∧ s ∈ I.simplices P
  | .flat F j => IsFace S g F ∧ j < I.height F

/-- The vertices of a tetrahedron; for a flip they are those of the two triangles it removes. -/
def vertices : Piece → Finset (OnePoint ℂ)
  | .solid _ s => s
  | .flat F j => (I.stage F j \ I.stage F (j + 1)).biUnion id

/-- `u` is the tetrahedron under the triangle `t` of the triangulation number `j` of the face `F`:
at first a simplex of the cell `P₋`; each flip puts its tetrahedron under the two triangles it
adds. -/
inductive IsUnder (F : Finset (OnePoint ℂ)) : ℕ → Finset (OnePoint ℂ) → Piece → Prop
  /-- The induced triangulation lies on the simplices of `P₋`. -/
  | base {t s : Finset (OnePoint ℂ)} : t ∈ I.stage F 0 → s ∈ I.simplices (I.below F) → t ⊆ s →
      IsUnder F 0 t (.solid (I.below F) s)
  /-- A triangle that a flip keeps lies on the same tetrahedron as before. -/
  | keep {j : ℕ} {t : Finset (OnePoint ℂ)} {u : Piece} : IsUnder F j t u → t ∈ I.stage F (j + 1) →
      IsUnder F (j + 1) t u
  /-- A triangle that a flip adds lies on the tetrahedron of the flip. -/
  | add {j : ℕ} {t : Finset (OnePoint ℂ)} : t ∈ I.stage F (j + 1) → t ∉ I.stage F j →
      IsUnder F (j + 1) t (.flat F j)

/-- The first tetrahedron is glued to the second along the triangle `t`. -/
inductive Glued : Piece → Piece → Finset (OnePoint ℂ) → Prop
  /-- Two simplices of a cell are glued along their common triangle. -/
  | inside {P s s' : Finset (OnePoint ℂ)} : S.IsCanonicalCell g P → s ∈ I.simplices P →
      s' ∈ I.simplices P → s ≠ s' → (s ∩ s').card = 3 → Glued (.solid P s) (.solid P s') (s ∩ s')
  /-- The tetrahedron of a flip is glued onto the two triangles that the flip removes. -/
  | flip {F t : Finset (OnePoint ℂ)} {j : ℕ} {u : Piece} : IsFace S g F → j < I.height F →
      I.IsUnder F j t u → t ∉ I.stage F (j + 1) → Glued u (.flat F j) t
  /-- The last triangulation of a face is glued to the simplices of the cell `P₊`. -/
  | top {F t s : Finset (OnePoint ℂ)} {u : Piece} : IsFace S g F → I.IsUnder F (I.height F) t u →
      s ∈ I.simplices (I.above F) → t ⊆ s → Glued u (.solid (I.above F) s) t

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {T : GluedTetrahedra M} {S : CompleteStructure ↥((𝓡∂ 3).interior M)}

/-- **The triangulation consists of the inserted tetrahedra**: its lifts correspond to them,
compatibly with the deck transformations, with the same ideal vertices, the simplices of the cells
positively oriented, and lifts are glued along the triangles along which the tetrahedra are. -/
structure IsMadeOf (v : T.Lift S → Fin 4 → OnePoint ℂ) (piece : T.Lift S → Piece) : Prop where
  hasIdealVertices : ∀ L : T.Lift S, L.HasIdealVertices (v L)
  bijOn : Set.BijOn piece Set.univ {u | I.IsPiece S g u}
  range_eq : ∀ L, Set.range (v L) = I.vertices (piece L)
  isPositive : ∀ L P s, piece L = .solid P s → IsPositiveTetrahedron (v L)
  glued : ∀ s s' : T.Lift S × Fin 4, IsGluedSide v s s' → ∀ t : Finset (OnePoint ℂ),
    (t : Set (OnePoint ℂ)) = sideVertices v s →
      I.Glued S g (piece s.1) (piece s'.1) t ∨ I.Glued S g (piece s'.1) (piece s.1) t
  deck : ∀ A : SL(2, ℂ), moebius A ∈ S.Γ → ∀ L L' : T.Lift S, L'.tet = L.tet →
    (∀ x, L'.map x = moebius A (L.map x)) → piece L' = (piece L).map (moebiusAtInfinity A)

end CellInsertion

end SpineCalculus

end
