/-
Turns of the colour of all strands as diagrams between rows.
-/
import Canon.Lemmas.RibbonDiagram.CouponDiagram
import Canon.Lemmas.Skein.SLnCounit.ValuesRow

/-!
# Turns between rows

A turn of the colour of all strands in either direction is drawn as one arc in the plane of the
centres, from the empty row to a pair of ends or back, with the entries of the cup and of the cap
matrix.  The drawing of an expression in elementary graphs has the entries of its value.

## Main definitions

* `Skein.SLnCounit.turnFigure`: the arc.

## Main results

* `Skein.SLnCounit.exists_turnUp`, `Skein.SLnCounit.exists_turnDown`: the two turns.
* `Skein.SLnCounit.entry_presentedVal_of_hasValue`: the entries of drawn expressions.
-/

open CategoryTheory MonoidalCategory RibbonGraphB RibbonDiagramB

noncomputable section

universe u

namespace Skein.SLnCounit

open SLnSkein

variable {R : Type u} [CommRing R] {n : ℕ} (v : Rˣ)

/-- The pair of ends of a turn, the left one of kind `k`. -/
def turnRow (k : Bool) : FreeMonoidalCategory (VectorCat R n v × Bool) :=
  (letterW v k).tensor (letterW v (!k))

/-- The arc of a turn between the pair whose left end is of kind `k` and the empty row. -/
def turnFigure (top k : Bool) : Figure (VectorCat R n v) :=
  Boundary.arcsFigure top 0 (RibbonDiagramB.point (colour v, if top then k else !k))

/-- The figure of the arc over the centre is the arc of a turn. -/
theorem figure_centreArc_eq_turnFigure (top k : Bool) (A B : Boundary (VectorCat R n v))
    (hfar : (if top then A else B).pts = ∅)
    (hnear : (if top then B else A).pts = ⋃ _ : Fin 1,
      {(((1 / 2 : ℝ), (1 / 2 : ℝ) / 2), ((1 : ℝ), (0 : ℝ) / 2), colour v,
          (if top then k else !k) == top),
        (((1 / 2 : ℝ), (1 + (1 / 2 : ℝ)) / 2), ((1 : ℝ), (0 : ℝ) / 2), colour v,
          !(if top then k else !k) == top)}) :
    (Diagram.centreArc top (if top then k else !k) (colour v) A B hfar hnear).figure =
      turnFigure v top k := by
  refine (figure_arcsDiagram top le_rfl _ _ _ _ _ _ _ _ _ _ hfar hnear).trans ?_
  simp [turnFigure, Boundary.arcsFigure, RibbonDiagramB.point]

/-- The ends of a turn. -/
theorem pts_turnRow (top k : Bool) :
    (boundary (turnRow (R := R) (n := n) v k)).pts = ⋃ _ : Fin 1,
      {(((1 / 2 : ℝ), (1 / 2 : ℝ) / 2), ((1 : ℝ), (0 : ℝ) / 2), colour v,
          (if top then k else !k) == top),
        (((1 / 2 : ℝ), (1 + (1 / 2 : ℝ)) / 2), ((1 : ℝ), (0 : ℝ) / 2), colour v,
          !(if top then k else !k) == top)} := by
  rw [Set.iUnion_const]
  ext z
  simp only [turnRow, letterW, boundary]
  rw [Boundary.mem_tensor_pts_iff]
  cases top <;> simp [RibbonDiagramB.point]

/-- **A turn with its ends on the top.** -/
theorem exists_turnUp (k : Bool) :
    ∃ E : Diagram (boundary (FreeMonoidalCategory.unit (C := VectorCat R n v × Bool)))
        (boundary (turnRow v k)),
      E.figure = turnFigure v true k ∧ ∀ c d : Fin n,
        entry (E.presentedVal (VectorCat.isRibbon_twist v) (isCentred_boundary _)
          (isCentred_boundary _)) [] [c, d] = cupMat v PUnit.unit (c, d) := by
  have hfar : (if true then boundary (FreeMonoidalCategory.unit (C := VectorCat R n v × Bool))
      else boundary (turnRow v k)).pts = ∅ := rfl
  have hnear : (if true then boundary (turnRow v k)
      else boundary (FreeMonoidalCategory.unit (C := VectorCat R n v × Bool))).pts = _ :=
    pts_turnRow v true k
  exact ⟨Diagram.centreArc true k (colour v) _ _ hfar hnear,
    figure_centreArc_eq_turnFigure v true k _ _ hfar hnear,
    entry_centreArc_cup false k _ _ _ _ hfar hnear⟩

/-- **A turn with its ends on the bottom.** -/
theorem exists_turnDown (k : Bool) :
    ∃ E : Diagram (boundary (turnRow v k))
        (boundary (FreeMonoidalCategory.unit (C := VectorCat R n v × Bool))),
      E.figure = turnFigure v false k ∧ ∀ c d : Fin n,
        entry (E.presentedVal (VectorCat.isRibbon_twist v) (isCentred_boundary _)
          (isCentred_boundary _)) [c, d] [] = capMat v (c, d) PUnit.unit := by
  have hfar : (if false then boundary (turnRow v k)
      else boundary (FreeMonoidalCategory.unit (C := VectorCat R n v × Bool))).pts = ∅ := rfl
  have hnear : (if false then boundary (FreeMonoidalCategory.unit (C := VectorCat R n v × Bool))
      else boundary (turnRow v k)).pts = _ :=
    pts_turnRow v false k
  exact ⟨Diagram.centreArc false (!k) (colour v) _ _ hfar hnear,
    figure_centreArc_eq_turnFigure v false k _ _ hfar hnear,
    entry_centreArc_cap false (!k) _ _ _ _ hfar hnear⟩

variable {v} {X Y : FreeMonoidalCategory (VectorCat R n v × Bool)}

/-- The drawing of an expression has the entries of its value. -/
theorem entry_presentedVal_of_hasValue {D : RibbonDiagramB (VectorCat R n v) X Y}
    (hD : HasValue (VectorCat.twist R n v)
      (fun hA hB E => E.presentedVal (VectorCat.isRibbon_twist v) hA hB) D)
    {E : Diagram (boundary X) (boundary Y)} (hE : E.figure = D.figure) (a b : List (Fin n)) :
    entry (E.presentedVal (VectorCat.isRibbon_twist v) (isCentred_boundary _)
      (isCentred_boundary _)) a b = entry (eval (VectorCat.twist R n v) D) a b := by
  have h : E.presentedVal (VectorCat.isRibbon_twist v) (isCentred_boundary X)
      (isCentred_boundary Y) =
      (rowEval X).hom ≫ eval (VectorCat.twist R n v) D ≫ (rowEval Y).inv := hD E hE
  rw [h, (Preserves.rowEval X).entry_comp_left,
    (Preserves.inv (Preserves.rowEval Y)).entry_comp_right]

end Skein.SLnCounit

end
