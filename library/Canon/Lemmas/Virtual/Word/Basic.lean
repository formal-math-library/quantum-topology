/-
Words of virtual braids and their closures.
-/
import Canon.Lemmas.SharedLemmas.Bridges.CodeRealisation

/-!
# Closed virtual braids

A virtual braid is a word in letters of two kinds: the Artin generators and their inverses, which
are classical crossings of neighbouring strands, and the virtual crossings of neighbouring strands.
Its closure is an oriented virtual link diagram.

## Main definitions

* `Virtual.BraidWord n`: words of virtual braids on `n` strands.
* `Virtual.BraidWord.closure`: the closed braid, directed down the braid.
* `Virtual.BraidWord.lift`: the same word on one more strand.
* `Virtual.OrientedDiagram.DetourEquivalent`: diagrams joined by isotopies and virtual moves.
-/

open Diagram Braid SharedLemmas.CodeRealisation

namespace Virtual

/-- The equivalence relation that isotopies, virtual moves and mixed moves generate on virtual link
diagrams: the classical crossings stay, the strands between them take other ways. -/
def OrientedDiagram.DetourEquivalent (X Y : OrientedDiagram) : Prop :=
  Relation.EqvGen (fun U V => U.IsPlanarIsotopic V ∨ U.IsVirtualMove V) X Y

/-- A word of a virtual braid on `n` strands.  The letter `(i, none)` is a virtual crossing of the
strands in the positions `i` and `i + 1`, the letters `(i, some true)` and `(i, some false)` are the
Artin generator of these strands and its inverse. -/
abbrev BraidWord (n : ℕ) : Type := List (Fin (n - 1) × Option Bool)

namespace BraidWord

variable {n : ℕ} (w : BraidWord n)

/-- The braid word in which every virtual letter is replaced by the inverse of the generator of its
strands. -/
def toBraid : List (Fin (n - 1) × Bool) := w.map fun a => (a.1, a.2.getD false)

/-- The braid word has as many letters. -/
@[simp]
theorem length_toBraid : w.toBraid.length = w.length := by
  simp [toBraid]

/-- Whether a letter is virtual. -/
def isVirtual (j : Fin w.toBraid.length) : Bool := (w.get (j.cast w.length_toBraid)).2.isNone

/-- The letters of the braid word. -/
theorem get_toBraid (j : Fin w.toBraid.length) :
    w.toBraid.get j =
      ((w.get (j.cast w.length_toBraid)).1, (w.get (j.cast w.length_toBraid)).2.getD false) :=
  List.getElem_map _

/-- The virtual letters are inverses of generators in the braid word. -/
theorem get_toBraid_of_isVirtual (j : Fin w.toBraid.length) (h : w.isVirtual j = true) :
    (w.toBraid.get j).2 = false := by
  rw [get_toBraid]
  show (w.get (j.cast w.length_toBraid)).2.getD false = false
  rw [Option.isNone_iff_eq_none.1 h]
  rfl

/-- The closure of a virtual braid, directed down the braid. -/
def closure : OrientedDiagram :=
  closedPicture w.toBraid w.isVirtual w.get_toBraid_of_isVirtual (closureDiagram w.toBraid).loops

/-- The same word on one more strand, the new strand being the last one. -/
def lift : BraidWord (n + 1) :=
  w.map fun a => (⟨a.1.val, by have := a.1.isLt; omega⟩, a.2)

end BraidWord

end Virtual
