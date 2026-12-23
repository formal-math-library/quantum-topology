/-
The darts of a tetrahedron truncated at its four vertices.
-/
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.GroupTheory.Perm.Sign

/-!
# The map on the sphere of a truncated tetrahedron

The corners of a truncated tetrahedron are the ordered pairs `a`, `b` of different vertices: the
corner near `a` on the edge from `a` to `b`.  A dart at this corner is given by a third vertex
different from `a`: it is `b` itself for the long edge towards the corner near `b`, and `c` for
the short edge towards the corner near `a` on the edge from `a` to `c`.  The turn about a corner
is the one of the tetrahedron with its vertices in even order, so that the regions of the map are
the four vertex triangles and the four hexagons.

## Main definitions

* `TruncatedTetrahedron.Dart`, `TruncatedTetrahedron.flip`, `TruncatedTetrahedron.rot`.
* `TruncatedTetrahedron.region`: the triangle or hexagon of a dart.
* `TruncatedTetrahedron.mapDart`: the darts carried by a relabelling of the vertices.
-/

namespace NormalSurfaces.Knottedness.TruncatedTetrahedron

open Equiv

/-- A dart: its vertex, then the numbers among the other three vertices of the far end of its
original edge and of the vertex it heads for. -/
abbrev Dart : Type := Fin 4 × Fin 3 × Fin 3

/-- The number of `b` among the vertices other than `a`. -/
def otherIndex (a b : Fin 4) : Fin 3 :=
  ⟨min 2 (if b.1 < a.1 then b.1 else b.1 - 1), by omega⟩

/-- The far end of the edge of the tetrahedron through the tail of a dart. -/
def farEnd (x : Dart) : Fin 4 := x.1.succAbove x.2.1

/-- The vertex a dart heads for. -/
def heading (x : Dart) : Fin 4 := x.1.succAbove x.2.2

/-- The vertex after `a` in the turn about `b`. -/
def turnAbout (b a : Fin 4) : Fin 4 :=
  ![![0, 2, 3, 1], ![3, 1, 0, 2], ![1, 3, 2, 0], ![2, 0, 1, 3]] b a

/-- The same edge from its other end. -/
def flipFun (x : Dart) : Dart :=
  if x.2.1 = x.2.2 then (farEnd x, otherIndex (farEnd x) x.1, otherIndex (farEnd x) x.1)
  else (x.1, x.2.2, x.2.1)

/-- The next dart at the same tail. -/
def rotFun (x : Dart) : Dart :=
  (x.1, x.2.1, otherIndex x.1 (turnAbout x.1 (heading x)))

/-- Flipping twice does nothing. -/
theorem flipFun_flipFun : ∀ x, flipFun (flipFun x) = x := by decide +kernel

/-- Three turns come back. -/
theorem rotFun_rotFun_rotFun : ∀ x, rotFun (rotFun (rotFun x)) = x := by decide +kernel

/-- The flip of a truncated tetrahedron. -/
def flip : Perm Dart := ⟨flipFun, flipFun, flipFun_flipFun, flipFun_flipFun⟩

/-- The turn at the corners of a truncated tetrahedron. -/
def rot : Perm Dart :=
  ⟨rotFun, fun x => rotFun (rotFun x), rotFun_rotFun_rotFun, rotFun_rotFun_rotFun⟩

/-- The region of a dart: the triangle at a vertex or the hexagon opposite to one. -/
inductive Region
  /-- The triangle that cuts off a vertex. -/
  | triangle (a : Fin 4)
  /-- The hexagon in the face opposite to a vertex. -/
  | hexagon (a : Fin 4)
  deriving DecidableEq

/-- The region on whose rim a dart runs. -/
def region (x : Dart) : Region :=
  if x.2.1 = x.2.2 then .hexagon (turnAbout (farEnd x) (turnAbout (farEnd x) x.1))
  else if turnAbout x.1 (heading x) = farEnd x then .triangle x.1
  else .hexagon (turnAbout x.1 (heading x))

/-- A dart stays in its region along the rim. -/
theorem region_rot_flip : ∀ x, region (rot (flip x)) = region x := by decide +kernel

/-- The turn moves every dart. -/
theorem rot_ne : ∀ x, rot x ≠ x := by decide +kernel

/-- The flip moves every dart. -/
theorem flip_ne : ∀ x, flip x ≠ x := by decide +kernel

/-- The two sides of an edge lie in different regions. -/
theorem region_flip_ne : ∀ x, region (flip x) ≠ region x := by decide +kernel

/-- Darts of one region are joined along its rim, which has at most six. -/
theorem exists_next_pow_eq : ∀ x y, region x = region y →
    ∃ k : Fin 6, (⇑(rot * flip))^[k.1] x = y := by decide +kernel

/-- The darts carried by a relabelling of the vertices. -/
def mapDart (f : Fin 4 → Fin 4) (x : Dart) : Dart :=
  (f x.1, otherIndex (f x.1) (f (farEnd x)), otherIndex (f x.1) (f (heading x)))

/-- The regions carried by a relabelling of the vertices. -/
def mapRegion (f : Fin 4 → Fin 4) : Region → Region
  | .triangle a => .triangle (f a)
  | .hexagon a => .hexagon (f a)

/-- Relabellings commute with the flip. -/
theorem mapDart_flip : ∀ (π : Perm (Fin 4)) (x : Dart),
    mapDart π (flip x) = flip (mapDart π x) := by decide +kernel

/-- An odd relabelling reverses the turns. -/
theorem rot_mapDart_rot : ∀ (π : Perm (Fin 4)), Perm.sign π = -1 → ∀ x : Dart,
    rot (mapDart π (rot x)) = mapDart π x := by decide +kernel

/-- An odd relabelling carries a dart to the region of the image of the region on its other
side. -/
theorem region_mapDart : ∀ (π : Perm (Fin 4)), Perm.sign π = -1 → ∀ x : Dart,
    region (mapDart π (flip x)) = mapRegion π (region x) := by decide +kernel

/-- Relabelling back. -/
theorem mapDart_mapDart_symm : ∀ (π : Perm (Fin 4)) (x : Dart),
    mapDart π.symm (mapDart π x) = x := by decide +kernel

/-- The vertices of a dart avoid the one opposite to its hexagon. -/
theorem ne_of_region_eq_hexagon : ∀ (x : Dart) (a : Fin 4), region x = .hexagon a →
    x.1 ≠ a ∧ farEnd x ≠ a ∧ heading x ≠ a := by decide +kernel

/-- The tail of a dart of a triangle is at the vertex of the triangle. -/
theorem fst_eq_of_region_eq_triangle : ∀ (x : Dart) (a : Fin 4), region x = .triangle a →
    x.1 = a := by decide +kernel

/-- Every corner has a dart of a triangle. -/
theorem exists_rot_triangle : ∀ x : Dart, ∃ a,
    region x = .triangle a ∨ region (rot x) = .triangle a ∨
      region (rot (rot x)) = .triangle a := by decide +kernel

/-- The turn keeps the corner. -/
theorem tail_rot : ∀ x : Dart, ((rot x).1, (rot x).2.1) = (x.1, x.2.1) := by decide +kernel

/-- Darts at one corner are joined by turns. -/
theorem exists_rot_pow_eq : ∀ x y : Dart, (x.1, x.2.1) = (y.1, y.2.1) →
    ∃ k : Fin 3, (⇑rot)^[k.1] x = y := by decide +kernel

/-- Every triangle and every hexagon has a dart. -/
theorem exists_region_eq : ∀ a : Fin 4,
    (∃ x, region x = .triangle a) ∧ ∃ x, region x = .hexagon a := by decide +kernel

/-- All darts are reached from one of them by turns and flips. -/
theorem exists_word : ∀ x : Dart, ∃ p q r s : Fin 3,
    x = (⇑rot)^[p.1] (flip ((⇑rot)^[q.1] (flip ((⇑rot)^[r.1] (flip
      ((⇑rot)^[s.1] (0, 0, 0))))))) ∨
    x = (⇑rot)^[p.1] (flip ((⇑rot)^[q.1] (flip ((⇑rot)^[r.1] (0, 0, 0))))) := by
  decide +kernel

/-- The number of a dart. -/
def code (x : Dart) : ℕ := 9 * x.1.1 + 3 * x.2.1.1 + x.2.2.1

/-- The two darts of an edge have different numbers. -/
theorem code_flip_lt_iff : ∀ x : Dart, code (flip x) < code x ↔ ¬ code x < code (flip x) := by
  decide +kernel

/-- A truncated tetrahedron has eighteen edges. -/
theorem card_lower :
    (Finset.univ.filter fun x : Dart => code x < code (flip x)).card = 18 := by
  decide +kernel

end NormalSurfaces.Knottedness.TruncatedTetrahedron
