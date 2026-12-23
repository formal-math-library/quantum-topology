/-
Forks, joins and H-shaped pieces of layered A2 webs.
-/
import Canon.Lemmas.Skein.Spider.A2.Slices

/-!
# Pieces of layered A2 webs

A fork turns one end into two ends of the other direction, a join does the reverse, and a fork
followed by a join beside it is an H-shaped piece. Each is given by one list of layers, and the
mirror forms are isotopic to it.

## Main definitions

* `Skein.A2Layers.fork`, `Skein.A2Layers.join`, `Skein.A2Layers.hPiece`.

## Main results

* `Skein.A2Layers.fork_iso`, `Skein.A2Layers.join_iso`: the mirror forms.
* `Skein.A2Layers.cup_join_right`, `Skein.A2Layers.cup_join_left`: a join on an arc is a fork.
* `Skein.A2Layers.cup_hPiece_right`, `Skein.A2Layers.cup_hPiece_left`,
  `Skein.A2Layers.fork_hPiece`: the overlaps of two growth steps.
-/

namespace Skein.A2Layers

/-- The fork at position `i`: the end `!x` becomes two ends `x`. -/
def fork (i : ℕ) (x : Bool) : List Layer :=
  [(i, .vert x), (i + 2, .cap x)]

/-- The join at position `i`: two ends `x` become the end `!x`. -/
def join (i : ℕ) (x : Bool) : List Layer :=
  [(i + 1, .vert (!x)), (i + 3, .cap (!x)), (i, .cap x)]

/-- The H-shaped piece at position `i`: the ends `!x, x` become `x, !x`. -/
def hPiece (i : ℕ) (x : Bool) : List Layer :=
  fork i x ++ join (i + 1) x

/-- Shifting a fork. -/
theorem shift_fork (j i : ℕ) (x : Bool) : shift j (fork i x) = fork (j + i) x := by
  simp [shift, fork, Nat.add_assoc]

/-- Shifting a join. -/
theorem shift_join (j i : ℕ) (x : Bool) : shift j (join i x) = join (j + i) x := by
  simp [shift, join, Nat.add_assoc]

/-- Shifting an H-shaped piece. -/
theorem shift_hPiece (j i : ℕ) (x : Bool) : shift j (hPiece i x) = hPiece (j + i) x := by
  simp [shift, hPiece, fork, join, Nat.add_assoc]

/-- A fork has one vertex. -/
@[simp] theorem vertices_fork (i : ℕ) (x : Bool) : vertices (fork i x) = 1 := rfl

/-- A join has one vertex. -/
@[simp] theorem vertices_join (i : ℕ) (x : Bool) : vertices (join i x) = 1 := rfl

/-- An H-shaped piece has two vertices. -/
@[simp] theorem vertices_hPiece (i : ℕ) (x : Bool) : vertices (hPiece i x) = 2 := rfl

/-- A fork fits on the end `!x`. -/
theorem exec_fork (u v : List Bool) (x : Bool) :
    exec (u ++ [!x] ++ v) (fork u.length x) = some (u ++ [x, x] ++ v) := by
  have h : exec [!x] (fork 0 x) = some [x, x] := by cases x <;> rfl
  simpa [shift_fork] using exec_shift h u v

/-- The fork with the vertex on the other side of the strand. -/
theorem fork_iso (x : Bool) : Iso [!x] (fork 0 x) [(1, .vert x), (0, .cap (!x))] :=
  calc
    Iso [!x] (fork 0 x) [(0, .cup (!x)), (1, .vert x), (0, .cap (!x)), (2, .cap x)] :=
      (Iso.move [] [(2, .cap x)] rfl (Move.turn [] [!x] x)).symm
    Iso [!x] _ [(0, .cup (!x)), (1, .vert x), (4, .cap x), (0, .cap (!x))] :=
      Iso.move [(0, .cup (!x)), (1, .vert x)] [] (by cases x <;> rfl)
        (Move.exchange [] [x, x] [] (.cap (!x)) (.cap x))
    Iso [!x] _ [(0, .cup (!x)), (1, .cap x), (1, .vert x), (0, .cap (!x))] :=
      Iso.move [(0, .cup (!x))] [(0, .cap (!x))] (by cases x <;> rfl)
        (Move.exchange [!x] [] [] (.vert x) (.cap x))
    Iso [!x] _ [(1, .vert x), (0, .cap (!x))] := by
      simpa using Iso.move [] [(1, .vert x), (0, .cap (!x))] rfl (Move.zigRight [] [] (!x))

/-- The join with the outer arcs in the other order. -/
theorem join_iso (x : Bool) :
    Iso [x, x] (join 0 x) [(1, .vert (!x)), (0, .cap x), (1, .cap (!x))] :=
  (Iso.move [(1, .vert (!x))] [] (by cases x <;> rfl)
    (Move.exchange [] [!x] [] (.cap x) (.cap (!x)))).symm

/-- A join of a strand with an arc to its right is a fork. -/
theorem cup_join_right (x : Bool) : Iso [x] ((1, .cup x) :: join 0 x) (fork 0 (!x)) := by
  refine Iso.trans ?_ (by simpa using (fork_iso (!x)).symm)
  refine Iso.trans (Iso.move [] [(3, .cap (!x)), (0, .cap x)] rfl
    (Move.exchange [x] [] [] (.vert (!x)) (.cup x))).symm ?_
  simpa [Kind.cod] using Iso.move [(1, .vert (!x))] [(0, .cap x)] (by cases x <;> rfl)
    (Move.zigLeft [x, !x, !x] [] (!x))

/-- An arc with a fork on its left end is a vertex. -/
theorem cup_fork_left (x : Bool) : Iso [] ((0, .cup (!x)) :: fork 0 x) [(0, .vert x)] := by
  refine Iso.trans (Iso.move [] [(2, .cap x)] rfl
    (Move.exchange [] [] [] (.vert x) (.cup (!x)))).symm ?_
  cases x <;> exact Iso.move [(0, .vert _)] [] rfl (Move.zigLeft [_, _] [] _)

/-- An arc with a fork on its right end is a vertex. -/
theorem cup_fork_right (x : Bool) : Iso [] ((0, .cup x) :: fork 1 x) [(0, .vert x)] := by
  have h : Iso [x, !x] (fork 1 x) [(2, .vert x), (1, .cap (!x))] := by
    simpa [fork, shift] using (fork_iso x).shift [x] []
  refine Iso.trans (h.append_left (w := []) (p := [(0, .cup x)]) rfl) ?_
  refine Iso.trans (Iso.move [] [(1, .cap (!x))] rfl
    (Move.exchange [] [] [] (.cup x) (.vert x))) ?_
  exact Iso.move [(0, .vert x)] [] rfl (Move.zigRight [] [x, x] x)

/-- An H-shaped piece whose fork sits on the other strand. -/
theorem hPiece_iso (y : Bool) :
    Iso [!y, y] (hPiece 0 y) (fork 1 (!y) ++ join 0 (!y)) := by
  cases y <;>
    refine Iso.trans (((fork_iso _).shift [] [_]).append_right (join 1 _)) ?_ <;>
    refine Iso.trans (Iso.move [(1, .vert _)] [(4, .cap _), (1, .cap _)] rfl
      (Move.exchange [] [_, _] [_] (.cap _) (.vert _))) ?_ <;>
    refine Iso.trans (Iso.move [(1, .vert _), (4, .vert _)] [(1, .cap _)] rfl
      (Move.exchange [] [_, _, _, _] [] (.cap _) (.cap _))) ?_ <;>
    refine Iso.trans (Iso.move [] [(6, .cap _), (0, .cap _), (1, .cap _)] rfl
      (Move.exchange [_] [] [_] (.vert _) (.vert _))) ?_ <;>
    refine Iso.trans (Iso.move [(1, .vert _)] [(0, .cap _), (1, .cap _)] rfl
      (Move.exchange [_] [_, _] [] (.vert _) (.cap _))) ?_ <;>
    first
      | exact (((join_iso true).shift [] [true]).append_left (w := [true, false]) (p := fork 1 true) rfl).symm
      | exact (((join_iso false).shift [] [false]).append_left (w := [false, true]) (p := fork 1 false) rfl).symm

/-- A join followed by an arc is invariant under the turn. -/
theorem join_cap_iso (x : Bool) :
    Iso [x, x, x] (join 1 x ++ [(0, .cap x)]) (join 0 x ++ [(0, .cap (!x))]) := by
  cases x <;>
    refine Iso.trans (((join_iso _).shift [_] []).append_right _) ?_ <;>
    refine Iso.trans (Iso.move [(2, .vert _), (1, .cap _)] [] rfl
      (Move.exchange [] [] [] (.cap _) (.cap _))).symm ?_ <;>
    first
      | exact ((fork_iso false).shift [_] [_]).symm.append_right [(0, .cap _), (0, .cap _)]
      | exact ((fork_iso true).shift [_] [_]).symm.append_right [(0, .cap _), (0, .cap _)]

/-- A join of a strand with an arc to its left is a fork. -/
theorem cup_join_left (x : Bool) : Iso [x] ((0, .cup (!x)) :: join 1 x) (fork 0 (!x)) := by
  have h : Iso [x] ((0, .cup (!x)) :: join 1 x)
      [(0, .cup (!x)), (2, .vert (!x)), (1, .cap x), (2, .cap (!x))] := by
    cases x
    · exact ((join_iso false).shift [true] []).append_left (p := [(0, .cup true)]) rfl
    · exact ((join_iso true).shift [false] []).append_left (p := [(0, .cup false)]) rfl
  refine h.trans ?_
  cases x <;>
    refine Iso.trans (Iso.move [] [(1, .cap _), (2, .cap _)] rfl
      (Move.exchange [] [] [_] (.cup _) (.vert _))) ?_ <;>
    exact Iso.move [(0, .vert _)] [(2, .cap _)] rfl (Move.zigRight [] [_, _, _] _)

/-- An H-shaped piece beside an arc to its left is two nested forks. -/
theorem cup_hPiece_right (x : Bool) :
    Iso [x] ((0, .cup x) :: hPiece 1 x) (fork 0 (!x) ++ fork 0 x) := by
  refine Iso.trans (((cup_fork_right x).shift [] [x]).append_right (join 2 x)) ?_
  cases x <;>
    refine Iso.trans (Iso.move [] [(5, .cap _), (2, .cap _)] rfl
      (Move.exchange [] [] [_] (.vert _) (.vert _))) ?_ <;>
    first
      | exact Iso.move [(0, .vert true)] [(2, .cap false)] rfl
          (Move.exchange [] [true, true] [] (.vert false) (.cap true))
      | exact Iso.move [(0, .vert false)] [(2, .cap true)] rfl
          (Move.exchange [] [false, false] [] (.vert true) (.cap false))

/-- An H-shaped piece beside an arc to its right is two nested forks. -/
theorem cup_hPiece_left (x : Bool) :
    Iso [!x] ((1, .cup x) :: hPiece 0 x) (fork 0 x ++ fork 1 (!x)) := by
  have h₁ : Iso [!x] ([(1, .cup x)] ++ fork 0 x) (fork 0 x ++ [(2, .cup x)]) :=
    (Iso.exchange_list (u := [!x]) (v := []) (exec_fork [] [] x)
      (b := [(0, .cup x)]) (v' := [x, !x]) rfl).symm
  refine Iso.trans (h₁.append_right (join 1 x)) ?_
  cases x
  · exact ((cup_join_right false).shift [false] []).append_left (w := [true])
      (p := fork 0 false) rfl
  · exact ((cup_join_right true).shift [true] []).append_left (w := [false])
      (p := fork 0 true) rfl

/-- The two orders of a fork and an H-shaped piece on neighbouring strands. -/
theorem fork_hPiece (x : Bool) :
    Iso [!x, !x] (fork 1 x ++ hPiece 0 x) (fork 0 x ++ hPiece 1 (!x)) := by
  have h₁ : Iso [!x, !x] (fork 0 x ++ fork 2 x) (fork 1 x ++ fork 0 x) :=
    Iso.exchange_list (u := [!x]) (v := [!x]) (exec_fork [] [] x) (exec_fork [] [] x)
  refine Iso.trans (h₁.symm.append_right (join 1 x)) ?_
  cases x
  · exact (((hPiece_iso true).shift [false] []).append_left (w := [true, true])
      (p := fork 0 false) rfl).symm
  · exact (((hPiece_iso false).shift [true] []).append_left (w := [false, false])
      (p := fork 0 true) rfl).symm

end Skein.A2Layers
