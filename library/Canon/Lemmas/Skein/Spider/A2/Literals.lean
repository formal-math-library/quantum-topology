/-
Two forms of the bigon and the square.
-/
import Canon.Lemmas.Skein.Spider.A2.Features
import Canon.Lemmas.Skein.Spider.A2.Growth

/-!
# Two forms of the bigon and the square

A bigon with both vertices to the right of their strands, and a square with all four legs on top,
are isotopic to the bigon and the square made of forks, joins and H-shaped pieces, up to arcs at
the legs.

## Main definitions

* `Skein.A2Layers.bigonTop`, `Skein.A2Layers.squareTop`: these forms.

## Main results

* `Skein.A2Layers.bigonTop_iso`, `Skein.A2Layers.squareTop_iso`,
  `Skein.A2Layers.square_iso_squareTop`: the comparisons.
-/

namespace Skein.A2Layers

/-- The bigon on the end `!x` with each vertex to the right of the strands below it. -/
def bigonTop (x : Bool) : List Layer :=
  [(1, .vert x), (0, .cap (!x)), (2, .vert (!x)), (1, .cap x), (0, .cap x)]

/-- The square with its four legs `x, !x, x, !x` on top. -/
def squareTop (x : Bool) : List Layer :=
  [(0, .vert x), (3, .vert (!x)), (2, .cap x), (2, .vert (!x)), (5, .vert x), (4, .cap (!x)),
    (1, .cap x), (3, .cap x)]

/-- A join with its vertex to the right of both strands. -/
theorem join_iso_right (x : Bool) :
    Iso [x, x] (join 0 x) [(2, .vert (!x)), (1, .cap x), (0, .cap x)] := by
  cases x
  · exact ((fork_iso true).shift [false] []).append_right [(0, .cap false)]
  · exact ((fork_iso false).shift [true] []).append_right [(0, .cap true)]

/-- The two forms of the bigon. -/
theorem bigonTop_iso (x : Bool) : Iso [!x] (fork 0 x ++ join 0 x) (bigonTop x) := by
  have h : exec [!x] (fork 0 x) = some [x, x] := by cases x <;> rfl
  exact ((join_iso_right x).append_left h).trans ((fork_iso x).append_right _)

/-- An H-shaped piece as two vertices and three upper arcs. -/
theorem hPiece_caps_iso (x : Bool) :
    Iso [x, !x] (hPiece 0 (!x))
      [(1, .vert (!x)), (4, .vert x), (3, .cap (!x)), (0, .cap x), (2, .cap x)] := by
  cases x
  · refine Iso.trans (((fork_iso true).shift [] [true]).append_right (join 1 true)) ?_
    refine Iso.trans (Iso.move [(1, .vert true)] [(4, .cap false), (1, .cap true)] rfl
      (Move.exchange [] [true, true] [true] (.cap false) (.vert false))) ?_
    refine Iso.trans (Iso.move [(1, .vert true), (4, .vert false)] [(1, .cap true)] rfl
      (Move.exchange [] [true, true, false, false] [] (.cap false) (.cap false))) ?_
    refine Iso.trans (Iso.move [(1, .vert true), (4, .vert false), (6, .cap false)] [] rfl
      (Move.exchange [] [true] [false] (.cap false) (.cap true))) ?_
    refine Iso.trans (Iso.move [(1, .vert true), (4, .vert false)] [(0, .cap false)] rfl
      (Move.exchange [false, true, true] [false] [] (.cap true) (.cap false))).symm ?_
    exact (Iso.move [(1, .vert true), (4, .vert false), (3, .cap true)] [] rfl
      (Move.exchange [] [true, false] [] (.cap false) (.cap false))).symm
  · refine Iso.trans (((fork_iso false).shift [] [false]).append_right (join 1 false)) ?_
    refine Iso.trans (Iso.move [(1, .vert false)] [(4, .cap true), (1, .cap false)] rfl
      (Move.exchange [] [false, false] [false] (.cap true) (.vert true))) ?_
    refine Iso.trans (Iso.move [(1, .vert false), (4, .vert true)] [(1, .cap false)] rfl
      (Move.exchange [] [false, false, true, true] [] (.cap true) (.cap true))) ?_
    refine Iso.trans (Iso.move [(1, .vert false), (4, .vert true), (6, .cap true)] [] rfl
      (Move.exchange [] [false] [true] (.cap true) (.cap false))) ?_
    refine Iso.trans (Iso.move [(1, .vert false), (4, .vert true)] [(0, .cap true)] rfl
      (Move.exchange [true, false, false] [true] [] (.cap false) (.cap true))).symm ?_
    exact (Iso.move [(1, .vert false), (4, .vert true), (3, .cap false)] [] rfl
      (Move.exchange [] [false, true] [] (.cap true) (.cap true))).symm

/-- The square with its legs on top is the square between two arcs. -/
theorem squareTop_iso (x : Bool) :
    Iso [] (squareTop x)
      ([(0, .cup x), (0, .cup x)] ++ shift 1 (hPiece 0 x ++ hPiece 0 (!x))) := by
  refine Iso.symm ?_
  cases x
  · refine Iso.trans ((((cup_hPiece_right false).shift [] [true]).append_left (w := [])
      (p := [(0, .cup false)]) rfl).append_right (hPiece 1 true)) ?_
    refine Iso.trans ((cup_fork_left true).append_right (fork 0 false ++ hPiece 1 true)) ?_
    refine Iso.trans (Iso.move [] ((2, .cap false) :: hPiece 1 true) rfl
      (Move.exchange [] [] [] (.vert false) (.vert true))).symm ?_
    exact ((hPiece_caps_iso false).shift [false] [true]).append_left (w := [])
      (p := [(0, .vert false), (3, .vert true), (2, .cap false)]) rfl
  · refine Iso.trans ((((cup_hPiece_right true).shift [] [false]).append_left (w := [])
      (p := [(0, .cup true)]) rfl).append_right (hPiece 1 false)) ?_
    refine Iso.trans ((cup_fork_left false).append_right (fork 0 true ++ hPiece 1 false)) ?_
    refine Iso.trans (Iso.move [] ((2, .cap true) :: hPiece 1 false) rfl
      (Move.exchange [] [] [] (.vert true) (.vert false))).symm ?_
    exact ((hPiece_caps_iso true).shift [true] [false]).append_left (w := [])
      (p := [(0, .vert true), (3, .vert false), (2, .cap true)]) rfl

/-- The square is the square with its legs on top and two arcs on its lower legs. -/
theorem square_iso_squareTop (x : Bool) :
    Iso [!x, x] (hPiece 0 x ++ hPiece 0 (!x))
      (shift 1 (squareTop x) ++ [(0, .cap (!x)), (2, .cap (!x))]) := by
  refine Iso.symm ?_
  have h₁ := ((squareTop_iso x).shift [!x] [x]).append_right [(0, .cap (!x)), (2, .cap (!x))]
  refine Iso.trans (by simpa [shift_append, shift_shift, List.append_assoc] using h₁) ?_
  cases x
  · refine Iso.trans (((Iso.exchange_list (u := [true, false]) (v := [true, false, true, false])
      (a := [(0, Kind.cap true)]) (b := shift 0 (hPiece 0 false ++ hPiece 0 true)) (u' := [])
      (v' := [true, false, true, false]) rfl rfl).symm.append_left (w := [true, false])
      (p := [(1, .cup false), (1, .cup false)]) rfl).append_right [(2, .cap true)]) ?_
    refine Iso.trans ((Iso.exchange_list (u := [true, false]) (v := [true, false])
      (a := hPiece 0 false ++ hPiece 0 true) (b := [(0, Kind.cap true)]) (u' := [true, false])
      (v' := []) rfl rfl).append_left (w := [true, false])
      (p := [(1, .cup false), (1, .cup false), (0, .cap true)]) rfl) ?_
    refine Iso.trans (Iso.move [(1, .cup false)] ([(2, .cap true)] ++ hPiece 0 false ++ hPiece 0 true)
      rfl (Move.zigLeft [] [false, true, false] true)) ?_
    exact Iso.move [] (hPiece 0 false ++ hPiece 0 true) rfl (Move.zigRight [true] [] false)
  · refine Iso.trans (((Iso.exchange_list (u := [false, true]) (v := [false, true, false, true])
      (a := [(0, Kind.cap false)]) (b := shift 0 (hPiece 0 true ++ hPiece 0 false)) (u' := [])
      (v' := [false, true, false, true]) rfl rfl).symm.append_left (w := [false, true])
      (p := [(1, .cup true), (1, .cup true)]) rfl).append_right [(2, .cap false)]) ?_
    refine Iso.trans ((Iso.exchange_list (u := [false, true]) (v := [false, true])
      (a := hPiece 0 true ++ hPiece 0 false) (b := [(0, Kind.cap false)]) (u' := [false, true])
      (v' := []) rfl rfl).append_left (w := [false, true])
      (p := [(1, .cup true), (1, .cup true), (0, .cap false)]) rfl) ?_
    refine Iso.trans (Iso.move [(1, .cup true)] ([(2, .cap false)] ++ hPiece 0 true ++ hPiece 0 false)
      rfl (Move.zigLeft [] [true, false, true] false)) ?_
    exact Iso.move [] (hPiece 0 true ++ hPiece 0 false) rfl (Move.zigRight [false] [] true)

end Skein.A2Layers
