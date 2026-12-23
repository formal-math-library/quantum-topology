/-
Connectedness of the glued space of ideal triangles.
-/
import Canon.Lemmas.Surface.IdealRealization.SmoothTriangulation
import Canon.Surface.IdealTriangulation.Flip
import Mathlib.Analysis.Convex.Topology

/-!
# Connectedness of glued spaces of ideal triangles

The ideal triangle is connected, and so is the glued space of a single triangle, whatever the
labelling of its sides: the triangle itself, the punctured monogon.

The glued space of two disjoint squares, each cut into two triangles, is not connected: the
index of the square is a continuous function on it.  It carries a second triangulation, with the
two squares exchanged, which has the side labels of a diagonal exchange of the first one without
being one.
-/

open Topology Set

namespace Surface

/-- The ideal triangle is connected. -/
theorem isConnected_idealTriangle : IsConnected idealTriangle :=
  ⟨⟨_, IdealRealization.centre.2⟩, convex_idealTriangle.isPreconnected⟩

/-- The ideal triangle is a connected space. -/
instance : ConnectedSpace idealTriangle :=
  isConnected_iff_connectedSpace.1 isConnected_idealTriangle

namespace IdealRealization

variable {F E : Type*} {side : F → Fin 3 → E}

/-- The glued space of a single ideal triangle is connected. -/
instance instConnectedSpaceOfUnique [Unique F] : ConnectedSpace (IdealRealization side) := by
  refine Function.Surjective.connectedSpace (f := mk side default) (fun z => ?_)
    (continuous_mk side default)
  obtain ⟨f, x, rfl⟩ := exists_rep z
  exact ⟨x, by rw [Unique.eq_default f]⟩

end IdealRealization

namespace IdealTriangulation

/-! ### Two disjoint squares -/

/-- The side labelling of two disjoint squares, each cut along a diagonal into two triangles:
the faces `0, 1` form the first square, with the diagonal `0` and the sides `1, 2, 3, 4`, and the
faces `2, 3` form the second square, with the diagonal `5` and the sides `6, 7, 8, 9`. -/
def twoSquaresSide : Fin 4 → Fin 3 → Fin 10 :=
  ![![1, 2, 0], ![0, 3, 4], ![6, 7, 5], ![5, 8, 9]]

/-- The disjoint union of two squares without their corners, each cut along a diagonal into two
triangles. -/
def twoSquares : IdealTriangulation (IdealRealization twoSquaresSide) (Fin 4) (Fin 10) :=
  ofSide twoSquaresSide (by decide) (by unfold SideLeTwo; decide)

/-- The index of the square which contains a point of the disjoint union of two squares: `0` on
the faces `0, 1` and `1` on the faces `2, 3`. -/
def twoSquaresIndex : IdealRealization twoSquaresSide → Fin 2 :=
  IdealRealization.lift (fun f _ => (![0, 0, 1, 1] : Fin 4 → Fin 2) f) (by
    have key : ∀ (f g : Fin 4) (k l : Fin 3), twoSquaresSide f k = twoSquaresSide g l →
        (![0, 0, 1, 1] : Fin 4 → Fin 2) f = (![0, 0, 1, 1] : Fin 4 → Fin 2) g := by
      decide
    rintro p q ⟨k, l, -, hs, -⟩
    exact key p.1 q.1 k l hs)

/-- The index of a point of the face `f` of the two squares. -/
@[simp]
theorem twoSquaresIndex_faceMap (f : Fin 4) (x : idealTriangle) :
    twoSquaresIndex (twoSquares.faceMap f x) = (![0, 0, 1, 1] : Fin 4 → Fin 2) f :=
  rfl

/-- The index of the square is a continuous function on the disjoint union of two squares. -/
theorem continuous_twoSquaresIndex : Continuous twoSquaresIndex :=
  IdealRealization.continuous_lift _ fun _ => continuous_const

/-- The bijection of the faces of the two squares which exchanges the two squares. -/
def twoSquaresSwapFace : Fin 4 ≃ Fin 4 where
  toFun := ![2, 3, 0, 1]
  invFun := ![2, 3, 0, 1]
  left_inv := by decide
  right_inv := by decide

/-- The bijection of the labels which carries the labels of the first square, after the exchange
of its diagonal, to the labels of the second square, and the labels of the second square to
those of the first. -/
def twoSquaresSwapLabel : Fin 10 ≃ Fin 10 where
  toFun := ![5, 9, 6, 7, 8, 0, 1, 2, 3, 4]
  invFun := ![5, 6, 7, 8, 9, 0, 2, 3, 4, 1]
  left_inv := by decide
  right_inv := by decide

/-- The two squares with the two squares exchanged: a triangulation of the same surface whose
side labels are those of the diagonal exchange of `twoSquares` at the edge `0`, but whose faces
`0, 1` are the faces `2, 3` of `twoSquares`, and whose faces `2, 3` are the faces `0, 1` of
`twoSquares`.  Its edges `0, …, 4` lie in the second square and its edges `5, …, 9` in the
first. -/
def twoSquaresSwap : IdealTriangulation (IdealRealization twoSquaresSide) (Fin 4) (Fin 10) where
  side := flipSide twoSquaresSide 0 2 1 0
  finite_faces := inferInstance
  side_surjective := by decide
  side_le_two := by decide
  toHomeomorph := IdealRealization.mapHomeomorph twoSquaresSwapFace twoSquaresSwapLabel
    (by decide)

/-- The faces of the two squares exchanged are the faces of the two squares, with the two squares
exchanged. -/
@[simp]
theorem twoSquaresSwap_faceMap (f : Fin 4) (x : idealTriangle) :
    twoSquaresSwap.faceMap f x = twoSquares.faceMap (twoSquaresSwapFace f) x :=
  rfl

/-- The bijection of the labels of the two squares which exchanges the two squares: the label
`i` of the first square and the label `i + 5` of the second one are exchanged. -/
def twoSquaresShift : Fin 10 ≃ Fin 10 where
  toFun := ![5, 6, 7, 8, 9, 0, 1, 2, 3, 4]
  invFun := ![5, 6, 7, 8, 9, 0, 1, 2, 3, 4]
  left_inv := by decide
  right_inv := by decide

end IdealTriangulation

end Surface
