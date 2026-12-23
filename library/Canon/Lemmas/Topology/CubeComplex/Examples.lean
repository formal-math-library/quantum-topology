import Canon.Lemmas.Topology.CubeComplex.SquareTable
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.VecNotation

/-!
# Examples of square complexes, and the finite questions about them

For a table with finitely many cubes this file states link conditions and questions about
hyperplanes as decidable properties of the table, and gives small tables.
-/

namespace SquareTable

/-- The index of an end value. -/
def boolFin : Bool → Fin 2
  | false => 0
  | true => 1

variable (D : SquareTable)

/-- The vertex at an end. -/
abbrev endVertex (a : D.E × Bool) : D.V :=
  D.vert a.1 a.2

/-- The two ends are consecutive sides at a corner of a square of the table. -/
def TableAdjacent (a b : D.E × Bool) : Prop :=
  a ≠ b ∧ ∃ (q : D.Q) (c : Fin 2 → Bool), (D.squareEnd q c 0 = a ∧ D.squareEnd q c 1 = b) ∨
    (D.squareEnd q c 0 = b ∧ D.squareEnd q c 1 = a)

/-- The two oriented edges are opposite sides of a square of the table with the same direction. -/
def TableOpposite (a b : D.E × Bool) : Prop :=
  ∃ (q : D.Q) (c : Fin 2 → Bool) (i j : Fin 2), i ≠ j ∧ D.squareEnd q c i = a ∧
    D.squareEnd q (Function.update c j (!c j)) i = b

/-- The sides at each corner of a square give different ends. -/
abbrev CornersEmbedded : Prop :=
  ∀ (q : D.Q) (c : Fin 2 → Bool), D.squareEnd q c 0 ≠ D.squareEnd q c 1

/-- Two corners of squares with the same two ends coincide. -/
abbrev CornersDetermined : Prop :=
  ∀ (q : D.Q) (c : Fin 2 → Bool) (q' : D.Q) (c' : Fin 2 → Bool),
    ((D.squareEnd q c 0 = D.squareEnd q' c' 0 ∧ D.squareEnd q c 1 = D.squareEnd q' c' 1) ∨
      (D.squareEnd q c 0 = D.squareEnd q' c' 1 ∧ D.squareEnd q c 1 = D.squareEnd q' c' 0)) →
        q = q' ∧ c = c'

/-- The link has no triangle. -/
def TriangleFree : Prop :=
  ∀ a b : D.E × Bool, D.TableAdjacent a b → ∀ d, D.TableAdjacent b d → ¬D.TableAdjacent a d

/-- A labelling of oriented edges that is constant on opposite sides of squares. -/
abbrev IsLabelling {α : Type} (cls : D.E × Bool → α) : Prop :=
  ∀ a b, D.TableOpposite a b → cls a = cls b

/-- Two oriented edges have one label up to orientation. -/
abbrev Related {α : Type} (cls : D.E × Bool → α) (a b : D.E × Bool) : Prop :=
  cls a = cls b ∨ cls a = cls (b.1, !b.2)

/-- Where two labels cross, two ends with these labels at one vertex span a square or visibly
belong to one hyperplane. -/
def NoCrossingOsculation {α : Type} (cls : D.E × Bool → α) : Prop :=
  ∀ a b : D.E × Bool, D.endVertex a = D.endVertex b → ¬D.TableAdjacent a b →
    (a = b ∨ b = (a.1, !a.2) ∨ D.TableOpposite a b ∨ D.TableOpposite a (b.1, !b.2)) ∨
      ∀ a' b', D.TableAdjacent a' b' → ¬(D.Related cls a a' ∧ D.Related cls b b')

instance decidableTableAdjacent [Fintype D.Q] [DecidableEq D.E] (a b : D.E × Bool) :
    Decidable (D.TableAdjacent a b) :=
  inferInstanceAs (Decidable (a ≠ b ∧ ∃ (q : D.Q) (c : Fin 2 → Bool),
    (D.squareEnd q c 0 = a ∧ D.squareEnd q c 1 = b) ∨
      (D.squareEnd q c 0 = b ∧ D.squareEnd q c 1 = a)))

instance decidableTableOpposite [Fintype D.Q] [DecidableEq D.E] (a b : D.E × Bool) :
    Decidable (D.TableOpposite a b) :=
  inferInstanceAs (Decidable (∃ (q : D.Q) (c : Fin 2 → Bool) (i j : Fin 2), i ≠ j ∧
    D.squareEnd q c i = a ∧ D.squareEnd q (Function.update c j (!c j)) i = b))

instance decidableTriangleFree [Fintype D.E] [Fintype D.Q] [DecidableEq D.E] :
    Decidable D.TriangleFree :=
  inferInstanceAs (Decidable (∀ a b : D.E × Bool, D.TableAdjacent a b → ∀ d : D.E × Bool,
    D.TableAdjacent b d → ¬D.TableAdjacent a d))

instance decidableRelated {α : Type} [DecidableEq α] (cls : D.E × Bool → α) (a b : D.E × Bool) :
    Decidable (D.Related cls a b) :=
  inferInstanceAs (Decidable (cls a = cls b ∨ cls a = cls (b.1, !b.2)))

set_option synthInstance.maxSize 1024 in
instance decidableNoCrossingOsculation [Fintype D.E] [Fintype D.Q] [DecidableEq D.E]
    [DecidableEq D.V] {α : Type} [DecidableEq α] (cls : D.E × Bool → α) :
    Decidable (D.NoCrossingOsculation cls) :=
  inferInstanceAs (Decidable (∀ a b : D.E × Bool,
    D.endVertex a = D.endVertex b → ¬D.TableAdjacent a b →
    (a = b ∨ b = (a.1, !a.2) ∨ D.TableOpposite a b ∨ D.TableOpposite a (b.1, !b.2)) ∨
      ∀ a' b' : D.E × Bool, D.TableAdjacent a' b' →
        ¬(D.Related cls a a' ∧ D.Related cls b b')))

end SquareTable

namespace SquareTable.Example

/-- The circle: one vertex and one edge. -/
abbrev loop : SquareTable where
  V := Fin 1
  E := Fin 1
  Q := Fin 0
  vert _ _ := 0
  side q := q.elim0
  compat q := q.elim0

/-- The torus: one vertex, two edges and one square. -/
abbrev torus : SquareTable where
  V := Fin 1
  E := Fin 2
  Q := Fin 1
  vert _ _ := 0
  side _ i _ := if i = 0 then (1, false) else (0, false)
  compat := by decide

/-- The Möbius band as one square with two sides glued by a reflection. -/
abbrev mobiusOne : SquareTable where
  V := Fin 2
  E := Fin 3
  Q := Fin 1
  vert e b := (![![0, 1], ![0, 1], ![1, 0]] : Fin 3 → Fin 2 → Fin 2) e (boolFin b)
  side _ i b := (![![(0, false), (0, true)], ![(1, false), (2, false)]] :
      Fin 2 → Fin 2 → Fin 3 × Bool) i (boolFin b)
  compat := by decide

/-- The Möbius band as two squares, cut along its core. -/
abbrev mobiusTwo : SquareTable where
  V := Fin 3
  E := Fin 5
  Q := Fin 2
  vert e b := (![![0, 1], ![0, 2], ![0, 0], ![1, 2], ![2, 1]] :
      Fin 5 → Fin 2 → Fin 3) e (boolFin b)
  side q i b := (![![![(2, false), (3, false)], ![(0, false), (1, false)]],
      ![![(2, false), (4, false)], ![(1, false), (0, false)]]] :
      Fin 2 → Fin 2 → Fin 2 → Fin 5 × Bool) q i (boolFin b)
  compat := by decide

/-- One square whose bottom side is glued to its right side. -/
abbrev crossed : SquareTable where
  V := Fin 2
  E := Fin 3
  Q := Fin 1
  vert e b := (![![0, 0], ![0, 1], ![1, 0]] : Fin 3 → Fin 2 → Fin 2) e (boolFin b)
  side _ i b := (![![(1, false), (0, false)], ![(0, false), (2, false)]] :
      Fin 2 → Fin 2 → Fin 3 × Bool) i (boolFin b)
  compat := by decide

/-- One square with two sides at a corner folded together. -/
abbrev folded : SquareTable where
  V := Fin 3
  E := Fin 3
  Q := Fin 1
  vert e b := (![![0, 1], ![1, 2], ![1, 2]] : Fin 3 → Fin 2 → Fin 3) e (boolFin b)
  side _ i b := (![![(0, false), (1, false)], ![(0, false), (2, false)]] :
      Fin 2 → Fin 2 → Fin 3 × Bool) i (boolFin b)
  compat := by decide

/-- Two squares glued along their boundaries. -/
abbrev pillow : SquareTable where
  V := Fin 4
  E := Fin 4
  Q := Fin 2
  vert e b := (![![0, 1], ![0, 2], ![2, 3], ![1, 3]] : Fin 4 → Fin 2 → Fin 4) e (boolFin b)
  side _ i b := (![![(1, false), (3, false)], ![(0, false), (2, false)]] :
      Fin 2 → Fin 2 → Fin 4 × Bool) i (boolFin b)
  compat := by decide

/-- The boundary of the 3-cube: at each corner three squares form an empty triangle in the link. -/
abbrev cubeBoundary : SquareTable where
  V := Fin 8
  E := Fin 12
  Q := Fin 6
  vert e b := (![![0, 1],![0, 2],![2, 3],![1, 3],![4, 5],![4, 6],![6, 7],![5, 7],![0, 4],![1, 5],![2, 6],![3, 7]] : Fin 12 → Fin 2 → Fin 8) e (boolFin b)
  side q i b := (![![![(0, false), (2, false)], ![(1, false), (3, false)]]
      , ![![(4, false), (6, false)], ![(5, false), (7, false)]]
      , ![![(0, false), (4, false)], ![(8, false), (9, false)]]
      , ![![(2, false), (6, false)], ![(10, false), (11, false)]]
      , ![![(1, false), (5, false)], ![(8, false), (10, false)]]
      , ![![(3, false), (7, false)], ![(9, false), (11, false)]]] :
      Fin 6 → Fin 2 → Fin 2 → Fin 12 × Bool) q i (boolFin b)
  compat := by decide

/-- Five squares of the 4-cube: a square, and two strips of two squares that lead from two of its edges to two edges at one vertex that span no square. -/
abbrev fiveSquares : SquareTable where
  V := Fin 11
  E := Fin 16
  Q := Fin 5
  vert e b := (![![0, 1],![0, 2],![2, 3],![1, 3],![4, 0],![4, 5],![5, 2],![6, 4],![6, 7],![7, 5],![8, 0],![8, 9],![9, 1],![6, 8],![6, 10],![10, 9]] : Fin 16 → Fin 2 → Fin 11) e (boolFin b)
  side q i b := (![![![(0, false), (2, false)], ![(1, false), (3, false)]]
      , ![![(4, false), (6, false)], ![(5, false), (1, false)]]
      , ![![(7, false), (9, false)], ![(8, false), (5, false)]]
      , ![![(10, false), (12, false)], ![(11, false), (0, false)]]
      , ![![(13, false), (15, false)], ![(14, false), (11, false)]]] :
      Fin 5 → Fin 2 → Fin 2 → Fin 16 × Bool) q i (boolFin b)
  compat := by decide

end SquareTable.Example
