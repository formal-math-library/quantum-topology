/-
Diagrams with the kinds of their crossings changed.
-/
import Canon.Kontsevich.Combinatorial.Diagram
import Canon.Lemmas.Diagram.SlicedLookup
import Canon.Lemmas.Diagram.SlicedOrbit
import Canon.Lemmas.Diagram.SlicedOrientable

/-!
# Changing the kinds of the crossings of a diagram

A decomposed parenthesised diagram in which the strands in front at some crossings are moved
behind has the same cuts, the same directions and the same walks.

## Main definitions

* `SkeinStructure.LoopExpansion.withPos`: the diagram with prescribed kinds of crossings.
-/

open Diagram (Elementary simpleThrough simpleEnds)
open Diagram.Sliced (orientedRow orbit orbitAux next exit isOuter layer numEnds)

namespace SkeinStructure.LoopExpansion

open Kontsevich Kontsevich.Level

section Level

/-- The piece without the information which strand of a crossing passes over. -/
def forgetOver : Elementary → Elementary
  | .crossNeg => .crossPos
  | e => e

/-- The strands of a row are those of its shadow. -/
theorem simpleThrough_map_forgetOver (s : List Elementary) (x : Bool × ℕ) :
    simpleThrough (s.map forgetOver) x = simpleThrough s x := by
  induction s generalizing x with
  | nil => rfl
  | cons e s ih =>
    cases e with
    | crossNeg => simp only [List.map_cons, simpleThrough, forgetOver, ih]; rfl
    | _ => simp only [List.map_cons, simpleThrough, forgetOver, ih]

/-- The ends of a row are those of its shadow. -/
theorem simpleEnds_map_forgetOver (s : List Elementary) (b : Bool) :
    simpleEnds (s.map forgetOver) b = simpleEnds s b := by
  induction s with
  | nil => rfl
  | cons e s ih =>
    simp only [simpleEnds, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    cases e <;> rfl

/-- The directions that fit a row are those that fit its shadow. -/
theorem orientedRow_map_forgetOver (s : List Elementary) (t b : List Bool) :
    orientedRow (s.map forgetOver) t b = orientedRow s t b := by
  induction s generalizing t b with
  | nil => rfl
  | cons e s ih =>
    cases e <;> rcases t with _ | ⟨x₀, _ | ⟨x₁, t⟩⟩ <;> rcases b with _ | ⟨y₀, _ | ⟨y₁, b⟩⟩ <;>
      simp [orientedRow, forgetOver, ih]

/-- The orbits of a word are those of its shadow. -/
theorem orbit_map_forgetOver (w : List (List Elementary)) (g : ℕ × Bool × ℕ) :
    orbit (w.map (List.map forgetOver)) g = orbit w g := by
  have hexit : ∀ h, exit (w.map (List.map forgetOver)) h = exit w h := by
    intro h
    have hl : layer (w.map (List.map forgetOver)) h.1 = (layer w h.1).map forgetOver := by
      simp only [layer, List.getD_eq_getElem?_getD, List.getElem?_map]
      cases w[h.1]? <;> rfl
    simp only [exit, hl, simpleThrough_map_forgetOver]
  have hnum : numEnds (w.map (List.map forgetOver)) = numEnds w := by
    simp only [numEnds, List.map_map, Function.comp_def, simpleEnds_map_forgetOver]
  have haux : ∀ n h, orbitAux (w.map (List.map forgetOver)) g n h = orbitAux w g n h := by
    intro n
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih =>
      intro h
      simp only [orbitAux, next, hexit, isOuter, List.length_map, ih]
      rfl
  rw [orbit, hnum, haux]
  rfl

section Shape

open Kontsevich.Level.Shape

/-- The level with the kind of its crossing, if it has one, set to `b`. -/
def shapeWithPos (b : Bool) : Shape → Shape
  | .inl (_, t) => .inl (b, t)
  | .inr l => .inr l

/-- The cut above is kept. -/
theorem above_shapeWithPos (b : Bool) (l : Shape) : (shapeWithPos b l).above = l.above := by
  cases l <;> rfl

/-- The cut below is kept. -/
theorem below_shapeWithPos (b : Bool) (l : Shape) : (shapeWithPos b l).below = l.below := by
  cases l <;> rfl

/-- The shadow of the row is kept. -/
theorem map_forgetOver_row_shapeWithPos (b : Bool) (l : Shape) :
    (shapeWithPos b l).row.map forgetOver = l.row.map forgetOver := by
  cases l with
  | crossing p t i => cases p <;> cases b <;> simp [shapeWithPos, row, forgetOver]
  | _ => rfl

end Shape

/-- The level with the kind of its crossing, if it has one, set to `b`. -/
def levelWithPos (b : Bool) (l : Level) : Level where
  shape := shapeWithPos b l.shape
  top := l.top
  bottom := l.bottom
  unsigned_top := by rw [above_shapeWithPos b l.shape, l.unsigned_top]
  unsigned_bottom := by rw [below_shapeWithPos b l.shape, l.unsigned_bottom]
  oriented := by
    rw [← orientedRow_map_forgetOver, map_forgetOver_row_shapeWithPos,
      orientedRow_map_forgetOver]
    exact l.oriented

end Level

section ParenthesizedDiagram

open Kontsevich.ParenthesizedDiagram

variable {k : ℕ}

/-- The diagram with the crossing of the level `j`, if there is one, of the kind `b j`. -/
def withPos (D : ParenthesizedDiagram k) (b : ℕ → Bool) : ParenthesizedDiagram k :=
  have htop : (D.slices.mapIdx fun j l => levelWithPos (b j) l).map Level.top =
      D.slices.map Level.top := by
    apply List.ext_getElem <;> simp [levelWithPos]
  have hbot : (D.slices.mapIdx fun j l => levelWithPos (b j) l).map Level.bottom =
      D.slices.map Level.bottom := by
    apply List.ext_getElem <;> simp [levelWithPos]
  have hdirs : Level.dirsOf (D.slices.mapIdx fun j l => levelWithPos (b j) l) =
      Level.dirsOf D.slices := by
    simp only [Level.dirsOf]
    congr 1
    apply List.ext_getElem <;> simp [levelWithPos]
  have hshadow : ((Level.shapes (D.slices.mapIdx fun j l => levelWithPos (b j) l)).map
        Level.Shape.row).map (List.map forgetOver) =
      ((Level.shapes D.slices).map Level.Shape.row).map (List.map forgetOver) := by
    apply List.ext_getElem
    · simp [Level.shapes]
    · intro j h₁ h₂
      simp [Level.shapes, levelWithPos, map_forgetOver_row_shapeWithPos]
  { slices := D.slices.mapIdx fun j l => levelWithPos (b j) l
    walk := D.walk
    joins := by unfold Level.IsProduct; rw [htop, hbot]; exact D.joins
    walk_follows := fun c => by
      obtain ⟨g, hg, hw⟩ := D.walk_follows c
      refine ⟨g, by rw [hdirs]; exact hg, ?_⟩
      rw [← orbit_map_forgetOver, hshadow, orbit_map_forgetOver]
      exact hw
    exhausts := by
      rw [hdirs, show (Level.shapes (D.slices.mapIdx fun j l => levelWithPos (b j) l)).length =
        (Level.shapes D.slices).length by simp [Level.shapes]]
      exact D.exhausts
    walk_ne_nil := D.walk_ne_nil
    walk_start := fun c => by rw [hdirs]; exact D.walk_start c }

variable (D : ParenthesizedDiagram k) (b : ℕ → Bool)

/-- The walks are kept. -/
@[simp]
theorem walk_withPos : (withPos D b).walk = D.walk := rfl

/-- The levels, each with its prescribed kind. -/
theorem levels_withPos :
    (withPos D b).levels = D.levels.mapIdx fun j l => shapeWithPos (b j) l := by
  apply List.ext_getElem <;> simp [levels, Level.shapes, withPos, levelWithPos]

/-- The directions along the cuts are kept. -/
@[simp]
theorem dirs_withPos : (withPos D b).dirs = D.dirs := by
  simp only [dirs, Level.dirsOf, withPos]
  congr 1
  apply List.ext_getElem <;> simp [levelWithPos]

/-- The signs along the cuts are kept. -/
@[simp]
theorem signs_withPos (j : ℕ) : (withPos D b).signs j = D.signs j := by
  simp [signs]

/-- The directions at the points of the cuts are kept. -/
@[simp]
theorem isUp_withPos (x : ℕ × ℕ) : (withPos D b).isUp x = D.isUp x := by
  simp [isUp]

end ParenthesizedDiagram

end SkeinStructure.LoopExpansion
