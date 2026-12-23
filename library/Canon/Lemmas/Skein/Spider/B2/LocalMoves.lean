/-
Local isotopies and elliptic pictures of B2 webs with tetravalent vertices.
-/
import Canon.Lemmas.Skein.Spider.B2.Spanning
import Canon.Lemmas.WebCategory.SliceScript

/-!
# Local moves of B2 webs

Webs with tetravalent vertices are read as lists of slices.  A crossing or a merge of two strands
is a vertex whose first two legs are capped with them.  The few local isotopies that the
classification of basis webs uses, and the small configurations that hold a loop, a face with few
sides or an internal double edge, are checked here by scripts.

* `Skein.B2.joinOp`, `Skein.B2.crossOp`, `Skein.B2.mergeOp`, `Skein.B2.forkOp`: the operations.
* `Skein.B2.IsRed`: lists with a picture that a basis web avoids.
* `Skein.B2.IsRed.not_nonElliptic`: such lists are no basis webs.
-/

namespace Skein.B2

open PlanarWebSignature Strand

/-- A list of slices of extended webs. -/
abbrev Slices : Type :=
  List extendedSignature.Slice

/-- A vertex with its first two legs capped with the strands at the positions `i` and `i + 1`. -/
def joinOp (w : extendedSignature.Vertex) (i : ℕ) : Slices :=
  [(i + 2, .vertex w), (i + 1, .cap single), (i, .cap single)]

/-- Two single strands cross at a tetravalent vertex. -/
abbrev crossOp (i : ℕ) : Slices :=
  joinOp none i

/-- Two single strands merge into a double strand. -/
abbrev mergeOp (i : ℕ) : Slices :=
  joinOp (some 0) i

/-- A double strand forks into two single strands. -/
def forkOp (i : ℕ) : Slices :=
  [(i + 1, .vertex (some 2)), (i, .cap double)]

/-- A join is moved with its position. -/
theorem shift_joinOp (w : extendedSignature.Vertex) (i j : ℕ) :
    shift i (joinOp w j) = joinOp w (i + j) := by
  simp [joinOp, shift, Nat.add_assoc]

/-- A fork is moved with its position. -/
theorem shift_forkOp (i j : ℕ) : shift i (forkOp j) = forkOp (i + j) := by
  simp [forkOp, shift, Nat.add_assoc]

/-- The slices have a representative with a picture that a basis web avoids. -/
def IsRed (w : List Strand) (l : Slices) : Prop :=
  ∃ (s t : List Strand) (P : extendedSignature.Web s t) (L R : List Strand) (pre post : Slices),
    Elliptic P ∧ run w pre = some (L ++ s ++ R) ∧
      SliceIso w l (pre ++ shift L.length (slicesOf P.1) ++ post)

namespace IsRed

variable {w : List Strand} {l l' : Slices}

/-- Isotopic lists have the same pictures. -/
theorem of_iso (h : IsRed w l') (hi : SliceIso w l l') : IsRed w l := by
  obtain ⟨s, t, P, L, R, pre, post, hP, hr, h⟩ := h
  exact ⟨s, t, P, L, R, pre, post, hP, hr, hi.trans h⟩

/-- Pictures persist under slices above. -/
theorem append_right (h : IsRed w l) (m : Slices) : IsRed w (l ++ m) := by
  obtain ⟨s, t, P, L, R, pre, post, hP, hr, h⟩ := h
  exact ⟨s, t, P, L, R, pre, post ++ m, hP, hr, by simpa using h.append_right m⟩

/-- Pictures persist over slices below. -/
theorem append_left {v : List Strand} {m : Slices} (hm : run v m = some w) (h : IsRed w l) :
    IsRed v (m ++ l) := by
  obtain ⟨s, t, P, L, R, pre, post, hP, hr, h⟩ := h
  exact ⟨s, t, P, L, R, m ++ pre, post, hP,
    by rw [runs_append (S := extendedSignature), hm]; exact hr,
    by simpa using h.append_left hm⟩

/-- Pictures persist beside further strands. -/
theorem shift (h : IsRed w l) (u v : List Strand) :
    IsRed (u ++ w ++ v) (PlanarWebSignature.shift u.length l) := by
  obtain ⟨s, t, P, L, R, pre, post, hP, hr, h⟩ := h
  refine ⟨s, t, P, u ++ L, R ++ v, PlanarWebSignature.shift u.length pre,
    PlanarWebSignature.shift u.length post, hP, ?_, ?_⟩
  · simpa using runs_shift hr u v
  · simpa [shift_append, shift_shift] using h.shift u v

/-- A web with such a picture is no basis web. -/
theorem not_nonElliptic {x : List Strand} {d : extendedSignature.Web [] x}
    (h : IsRed [] (slicesOf d.1)) : ¬ IsNonElliptic (Quot.mk _ d) := by
  obtain ⟨s, t, P, L, R, pre, post, hP, hr, h⟩ := h
  have hc := contains_of_sliceIso hr h
  intro hn
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hn d rfl
  cases hP with
  | doubleEdge => exact h₁ hc
  | loop l => exact h₂ l hc
  | monogon a => exact h₃ a hc
  | bigon a b => exact h₄ a b hc
  | triangle a b c => exact h₅ a b c hc

/-- A script that ends at a list showing a picture proves that the start has it. -/
theorem of_script {t : List Strand} {P : extendedSignature.Web [] t} (hP : Elliptic P)
    (os : List (ℕ × extendedSignature.Instr)) (k i : ℕ)
    (h : ((execScript w os l).bind fun l' => (run w (l'.take k)).map fun m =>
      decide (i ≤ m.length ∧
        (l'.drop k).take (slicesOf P.1).length = PlanarWebSignature.shift i (slicesOf P.1))) =
      some true) : IsRed w l := by
  obtain ⟨l', hl, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨m, hm, h⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨hi, he⟩ := of_decide_eq_true h
  refine ⟨[], t, P, m.take i, m.drop i, l'.take k, (l'.drop k).drop (slicesOf P.1).length, hP,
    by simpa using hm, (SliceIso.of_execScript hl).trans ?_⟩
  rw [List.length_take, Nat.min_eq_left hi, ← he, List.append_assoc, List.take_append_drop,
    List.take_append_drop]
  exact .refl _ _

end IsRed

/-- Two scripts with one end prove that their starts are isotopic. -/
theorem sliceIso_of_scripts {w : List Strand} {a b : Slices}
    (p q : List (ℕ × extendedSignature.Instr))
    (h : (execScript w p a).isSome = true ∧ execScript w p a = execScript w q b) :
    SliceIso w a b := by
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 h.1
  exact (SliceIso.of_execScript hm).trans (SliceIso.of_execScript (h.2.symm.trans hm)).symm

/-- A crossing over a cup on its right is one over a cup on its left. -/
theorem cup_cross :
    SliceIso (S := extendedSignature) [single] ((1, .cup single) :: crossOp 0)
      ((0, .cup single) :: crossOp 1) :=
  sliceIso_of_scripts [(4, .bendLeft 0), (3, .fromRight)]
    [(0, .fromLeft), (0, .twist none)] (by decide +kernel)

/-- A crossing under a cap on its right is one under a cap on its left. -/
theorem cross_cap :
    SliceIso (S := extendedSignature) [single, single, single] (crossOp 0 ++ [(1, .cap single)])
      (crossOp 1 ++ [(0, .cap single)]) :=
  sliceIso_of_scripts [(2, .fromLeft)]
    [(0, .bendLeft 2), (1, .fromRight), (2, .fromRight), (0, .untwist), (1, .fromRight)]
    (by decide +kernel)

/-- Two nested cups crossed at their left ends are the same crossed at their right ends. -/
theorem cup_cup_cross : SliceIso (S := extendedSignature) []
    ([(0, .cup single), (1, .cup single)] ++ crossOp 0 : Slices)
    ([(0, .cup single), (1, .cup single)] ++ crossOp 2 : Slices) :=
  sliceIso_of_scripts [(1, .untwist), (3, .bendLeft 0), (5, .bendLeft 1)]
    [(1, .fromLeft), (0, .fromLeft), (0, .twist none), (4, .fromLeft)] (by decide +kernel)

/-- The tetravalent vertex is two cups that cross. -/
theorem vertex_none : SliceIso (S := extendedSignature) [] [(0, .vertex none)]
    ([(0, .cup single), (2, .cup single)] ++ crossOp 1 : Slices) :=
  sliceIso_of_scripts [(1, .bendLeft 0), (0, .fromRight)] [(1, .untwist)] (by decide +kernel)

/-- The trivalent vertex in its first position is two cups with a merge on the right. -/
theorem vertex_zero : SliceIso (S := extendedSignature) [] [(0, .vertex (some 0))]
    ([(0, .cup single), (1, .cup single)] ++ mergeOp 2 : Slices) :=
  sliceIso_of_scripts [(1, .bendLeft 0), (3, .bendLeft 1)]
    [(1, .fromLeft), (0, .fromLeft), (2, .fromLeft)] (by decide +kernel)

/-- The trivalent vertex in its second position is two cups with a merge between them. -/
theorem vertex_one : SliceIso (S := extendedSignature) [] [(0, .vertex (some 1))]
    ([(0, .cup single), (2, .cup single)] ++ mergeOp 1 : Slices) :=
  sliceIso_of_scripts [(1, .bendLeft 0), (0, .fromRight)] [(1, .untwist)] (by decide +kernel)

/-- The trivalent vertex in its third position is two cups with a merge on the left. -/
theorem vertex_two : SliceIso (S := extendedSignature) [] [(0, .vertex (some 2))]
    ([(0, .cup single), (1, .cup single)] ++ mergeOp 0 : Slices) :=
  sliceIso_of_scripts [(0, .twist (some 1))] [(1, .untwist)] (by decide +kernel)

/-- A merge capped with a double strand on its right is that strand forked. -/
theorem merge_cap_right :
    SliceIso (S := extendedSignature) [single, single, double] (mergeOp 0 ++ [(0, .cap double)])
      (forkOp 2 ++ [(1, .cap single), (0, .cap single)]) :=
  sliceIso_of_scripts [(2, .fromLeft)]
    [(0, .bendLeft 2), (1, .fromRight), (2, .fromRight), (0, .untwist), (1, .fromRight)]
    (by decide +kernel)

/-- A merge capped with a double strand on its left is that strand forked. -/
theorem merge_cap_left :
    SliceIso (S := extendedSignature) [double, single, single] (mergeOp 1 ++ [(0, .cap double)])
      (forkOp 0 ++ [(1, .cap single), (0, .cap single)]) :=
  sliceIso_of_scripts
    [(0, .bendLeft 2), (1, .fromRight), (2, .fromRight), (0, .untwist), (0, .bendLeft 1),
      (1, .fromRight), (3, .fromRight), (2, .fromRight)]
    [(0, .twist (some 1)), (3, .fromLeft), (4, .fromLeft)] (by decide +kernel)

/-- A double cup forked on its left is two cups merged on the right. -/
theorem cup_fork_left : SliceIso (S := extendedSignature) [] ((0, .cup double) :: forkOp 0)
    ([(0, .cup single), (1, .cup single)] ++ mergeOp 2 : Slices) :=
  sliceIso_of_scripts [(3, .bendLeft 0), (5, .bendLeft 1)]
    [(1, .fromLeft), (0, .fromLeft), (0, .twist (some 2)), (4, .fromLeft)] (by decide +kernel)

/-- A double cup forked on its right is two cups merged on the left. -/
theorem cup_fork_right : SliceIso (S := extendedSignature) [] ((0, .cup double) :: forkOp 1)
    ([(0, .cup single), (1, .cup single)] ++ mergeOp 0 : Slices) :=
  sliceIso_of_scripts [(0, .fromLeft), (1, .straightLeft)] [(1, .untwist), (0, .untwist)]
    (by decide +kernel)

/-- A loop. -/
theorem isRed_loop (c : Strand) : IsRed [] [(0, .cup c), (0, .cap c)] :=
  .of_script (.loop c) [] 0 0 (by cases c <;> decide +kernel)

/-- A join over a cup is a monogon. -/
theorem isRed_cup_join (b : Bool) :
    IsRed [] ((0, .cup single) :: joinOp (cornerVertex b 0) 0) :=
  .of_script (.monogon b) [(0, .fromLeft), (1, .straightLeft)] 0 0
    (by cases b <;> decide +kernel)

/-- A capped crossing is a monogon. -/
theorem isRed_cross_cap : IsRed [single, single] (crossOp 0 ++ [(0, .cap single)]) :=
  .of_script (.monogon true)
    [(0, .bendLeft 1), (1, .fromRight), (2, .fromRight), (0, .untwist), (1, .fromRight),
      (0, .bendLeft 0), (1, .fromRight), (2, .fromRight), (0, .untwist), (2, .fromRight),
      (1, .fromRight)] 0 0 (by decide +kernel)

/-- A join over a crossing is a bigon. -/
theorem isRed_cross_join (b : Bool) :
    IsRed [single, single] (crossOp 0 ++ joinOp (cornerVertex b 0) 0) :=
  .of_script (.bigon true b)
    [(2, .fromLeft), (1, .fromLeft), (3, .fromLeft), (2, .fromLeft), (4, .fromLeft),
      (3, .fromLeft)] 0 2 (by cases b <;> decide +kernel)

/-- A join on the left over two crossings is a triangle. -/
theorem isRed_join_left (b : Bool) :
    IsRed [single, single, single] (crossOp 0 ++ crossOp 1 ++ joinOp (cornerVertex b 0) 0) :=
  .of_script (.triangle true b true)
    [(3, .bendLeft 2), (4, .fromRight), (5, .fromRight), (3, .untwist), (6, .bendLeft 1),
      (7, .fromRight), (8, .fromRight), (6, .untwist), (2, .fromLeft), (1, .fromLeft),
      (4, .fromRight), (3, .fromLeft), (2, .fromLeft), (5, .fromRight), (4, .fromLeft),
      (3, .fromLeft), (7, .fromRight), (6, .fromRight), (5, .fromLeft), (4, .fromLeft),
      (7, .fromRight), (6, .fromLeft), (5, .fromLeft)] 0 2 (by cases b <;> decide +kernel)

/-- A join on the right over two crossings is a triangle. -/
theorem isRed_join_right (b : Bool) :
    IsRed [single, single, single] (crossOp 1 ++ crossOp 0 ++ joinOp (cornerVertex b 0) 1) :=
  .of_script (.triangle true true b)
    [(5, .fromLeft), (4, .fromLeft), (3, .fromLeft), (2, .fromLeft), (1, .fromLeft),
      (6, .fromLeft), (5, .fromLeft), (4, .fromLeft), (3, .fromLeft), (2, .fromLeft),
      (4, .fromLeft), (3, .fromLeft), (5, .fromLeft), (4, .fromLeft), (7, .fromLeft),
      (6, .fromLeft), (5, .fromLeft)] 0 3 (by cases b <;> decide +kernel)

/-- Two merges joined by their double strands have an internal double edge. -/
theorem isRed_merge_cap :
    IsRed [single, single, single, single] (mergeOp 2 ++ mergeOp 0 ++ [(0, .cap double)]) :=
  .of_script .doubleEdge
    [(5, .fromLeft), (4, .fromLeft), (3, .twist (some 2)), (5, .fromLeft), (4, .fromLeft),
      (3, .straightLeft), (2, .fromLeft), (1, .fromLeft), (3, .fromLeft), (2, .fromLeft)] 0 4
    (by decide +kernel)

/-- Two merges on the same two nested cups are a bigon. -/
theorem isRed_merge_merge :
    IsRed [] ([(0, .cup single), (1, .cup single)] ++ mergeOp 2 ++ mergeOp 0 : Slices) :=
  .of_script (.bigon false false)
    [(1, .fromLeft), (2, .fromLeft), (3, .straightLeft), (0, .fromLeft), (1, .straightLeft),
      (0, .twist (some 2)), (2, .fromLeft), (3, .fromLeft), (4, .fromLeft)] 1 1
    (by decide +kernel)

/-- Two merges beside a cup between crossed strands are a triangle. -/
theorem isRed_merges_outside :
    IsRed [single, single] (crossOp 0 ++ [(1, .cup single)] ++ mergeOp 2 ++ mergeOp 0 : Slices) :=
  .of_script (.triangle true false false)
    [(3, .fromLeft), (4, .fromLeft), (6, .fromRight), (7, .fromRight), (5, .untwist),
      (2, .fromLeft), (1, .fromLeft), (3, .fromLeft), (2, .fromLeft), (4, .fromLeft),
      (3, .fromLeft), (6, .fromRight), (5, .fromLeft), (4, .fromLeft), (6, .fromLeft),
      (5, .fromLeft)] 0 2 (by decide +kernel)

/-- Two merges of a strand with the two crossed strands under it are a triangle. -/
theorem isRed_merges_inside :
    IsRed [] ([(0, .cup single), (1, .cup single), (3, .cup single)] ++ crossOp 2 ++ mergeOp 4 ++
      mergeOp 0 : Slices) :=
  .of_script (.triangle false true false)
    [(2, .untwist), (1, .fromLeft), (2, .straightLeft), (1, .fromLeft), (0, .fromLeft),
      (2, .fromLeft), (1, .straightLeft), (3, .bendLeft 1), (4, .fromRight), (5, .fromRight),
      (3, .untwist), (4, .fromRight), (3, .bendLeft 0), (4, .fromRight), (5, .fromRight),
      (3, .untwist), (2, .fromRight), (1, .fromRight), (0, .fromRight), (3, .fromRight),
      (2, .fromRight), (4, .fromRight)] 0 0 (by decide +kernel)

/-- Three merges joined in a circle are a triangle. -/
theorem isRed_three_merges :
    IsRed [] ([(0, .cup single), (1, .cup single), (3, .cup single)] ++ mergeOp 4 ++ mergeOp 2 ++
      mergeOp 0 : Slices) :=
  .of_script (.triangle false false false)
    [(2, .fromLeft), (3, .fromLeft), (4, .straightLeft), (1, .fromLeft), (0, .fromLeft),
      (2, .fromLeft), (1, .straightLeft), (1, .fromLeft), (2, .fromLeft), (4, .fromRight),
      (5, .fromRight), (3, .untwist), (0, .twist (some 2)), (2, .fromLeft), (3, .fromLeft),
      (4, .fromLeft), (6, .fromRight), (5, .fromLeft), (6, .fromLeft)] 1 1 (by decide +kernel)

end Skein.B2
