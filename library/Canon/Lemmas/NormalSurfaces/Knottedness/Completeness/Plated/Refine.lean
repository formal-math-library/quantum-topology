/-
Parts whose boundary subdivides that of a cell.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.Groups
import Canon.Lemmas.NormalSurfaces.Knottedness.HeightPattern

/-!
# Refinements of the boundary of a cell

The lakes of a part refine the regions of a cell when every edge of the cell is a path of edges of
the part, the rim, so that the paths follow one another as the edges do, and the other edges lie
inside faces, one disc for each region of the cell. The part stands for the cell when moreover its
lakes are a sphere, so that values on their edges that sum to zero round every vertex are changes
of values of the regions.

## Main definitions

* `PatternedComplex.IsRefinement`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv

variable (Y : PatternedComplex)

/-- A dart is on the rim: it is in the path of a dart of the cell. -/
def IsRim {X : PatternedComplex} (cell : Fin X.size → Prop)
    (path : Fin X.size → List (Fin Y.size)) (e : Fin Y.size) : Prop :=
  ∃ a, cell a ∧ e ∈ path a

/-- The dart `e'` is the first on the rim after `e`: at the head of `e` one turns inside the face
until the rim is met. -/
def IsRimStep (rim : Fin Y.size → Prop) (e e' : Fin Y.size) : Prop :=
  ∃ n, (⇑Y.turn)^[n] (Y.next e) = e' ∧ rim e' ∧ ∀ m < n, ¬ rim ((⇑Y.turn)^[m] (Y.next e))

variable {Y} {X : PatternedComplex}

/-- **The lakes of `Y` refine the regions of a cell of `X`**, each dart of which has its path and
each lake of `Y` its region. -/
structure IsRefinement (cell : Fin X.size → Prop) (path : Fin X.size → List (Fin Y.size))
    (face : Fin Y.size → Fin X.size) : Prop where
  /-- The cell is whole at its edges. -/
  cell_flip : ∀ a, cell (X.flip a) ↔ cell a
  /-- The cell is whole along rims. -/
  cell_next : ∀ a, cell (X.next a) ↔ cell a
  /-- Lakes meet lakes only. -/
  kind_mate : ∀ e, Y.kind e = .lake → Y.kind (Y.boundaryMate e) = .lake
  /-- An edge of the cell has a path. -/
  path_ne_nil : ∀ a, cell a → path a ≠ []
  /-- The paths are in lakes. -/
  kind_path : ∀ a, cell a → ∀ e ∈ path a, Y.kind e = .lake
  /-- A dart is in one path. -/
  eq_of_mem_path : ∀ a b, cell a → cell b → ∀ e ∈ path a, e ∈ path b → a = b
  /-- A dart is once in its path. -/
  nodup_path : ∀ a, cell a → (path a).Nodup
  /-- The path of an edge from the other end. -/
  path_flip : ∀ a, cell a → path (X.flip a) = ((path a).reverse).map Y.boundaryMate
  /-- A path runs along the rim. -/
  step : ∀ a, cell a → ∀ p ∈ (path a).zip (path a).tail, Y.IsRimStep (Y.IsRim cell path) p.1 p.2
  /-- The paths follow one another as the edges do. -/
  step_next : ∀ a, cell a → ∀ z ∈ (path a).getLast?, ∀ b ∈ (path (X.next a)).head?,
    Y.IsRimStep (Y.IsRim cell path) z b
  /-- A lake is in a region of the cell. -/
  face_cell : ∀ e, Y.kind e = .lake → cell (face e)
  /-- A lake is in one region. -/
  face_next : ∀ e, Y.kind e = .lake → X.SameRegion (face e) (face (Y.next e))
  /-- Off the rim one stays in the region. -/
  face_mate : ∀ e, Y.kind e = .lake → ¬ Y.IsRim cell path e →
    X.SameRegion (face e) (face (Y.boundaryMate e))
  /-- The path of a dart is in its region. -/
  face_path : ∀ a, cell a → ∀ e ∈ path a, X.SameRegion a (face e)
  /-- The lakes of a region are joined off the rim. -/
  face_connected : ∀ e e', Y.kind e = .lake → Y.kind e' = .lake →
    X.SameRegion (face e) (face e') → Relation.EqvGen (fun x y => Y.kind x = .lake ∧
      (y = Y.next x ∨ (¬ Y.IsRim cell path x ∧ y = Y.boundaryMate x))) e e'
  /-- A face is a disc: its lakes and inner vertices are one more than its inner edges. -/
  euler : ∀ a, cell a →
    2 * Nat.card (Quotient ((Perm.SameCycle.setoid Y.next).comap (Subtype.val :
        {e // Y.kind e = .lake ∧ X.SameRegion a (face e)} → Fin Y.size))) +
      2 * Nat.card (Quotient ((Perm.SameCycle.setoid Y.turn).comap (Subtype.val :
        {e // Y.kind e = .lake ∧ X.SameRegion a (face e) ∧
          ∀ n, ¬ Y.IsRim cell path ((⇑Y.turn)^[n] e)} → Fin Y.size))) =
      Nat.card {e // Y.kind e = .lake ∧ X.SameRegion a (face e) ∧ ¬ Y.IsRim cell path e} + 2
  /-- The lakes are a sphere: values of their edges that sum to zero round the vertices are
  changes of values of the regions. -/
  potential : ∀ ω : Fin Y.size → ZMod 2, (∀ e, Y.kind e = .lake → ω (Y.boundaryMate e) = ω e) →
    (∀ a : Fin Y.size → ZMod 2, (∀ e, Y.kind e = .lake → a (Y.turn e) = a e) →
      ∑ e with Y.kind e = .lake, a e * ω e = 0) →
    ∃ φ : Fin Y.size → ZMod 2, (∀ e, Y.kind e = .lake → φ (Y.next e) = φ e) ∧
      ∀ e, Y.kind e = .lake → φ e + φ (Y.boundaryMate e) = ω e

end NormalSurfaces.Knottedness.PatternedComplex
