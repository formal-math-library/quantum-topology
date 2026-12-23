import Canon.Lemmas.Tangle.ElementaryWords
import Canon.Lemmas.Tangle.FramedClass

/-!
# The classes of the elementary framed tangles

The classes, as morphisms of the category of framed tangles, of the vertical strands on a sign
word, of the crossings, of the cups and the caps, and of the strand with one full turn of the
framing.
-/

namespace TangleB

namespace FramedHom

/-- The class of the vertical strands on a word. -/
noncomputable def strands (v : List Bool) : FramedHom v v :=
  mk (FramedTangleB.strands v) ⟨TangleB.strands_botWord v, TangleB.strands_topWord v⟩

/-- The class of the crossing of a strand of sign `s` with a strand of sign `t`; the strand from
the bottom left is in front when `p` holds. -/
noncomputable def crossing (p s t : Bool) : FramedHom [s, t] [t, s] :=
  mk (FramedTangleB.crossing p (!s) (!t))
    ⟨(TangleB.crossing_botWord p (!s) (!t)).trans (by simp),
      (TangleB.crossing_topWord p (!s) (!t)).trans (by simp)⟩

/-- The class of the cup of sign `s`. -/
noncomputable def cup (s : Bool) : FramedHom [] [s, !s] :=
  mk (FramedTangleB.cup s) ⟨TangleB.cup_botWord s, TangleB.cup_topWord s⟩

/-- The class of the cap of sign `s`. -/
noncomputable def cap (s : Bool) : FramedHom [!s, s] [] :=
  mk (FramedTangleB.cap s) ⟨TangleB.cap_botWord s, TangleB.cap_topWord s⟩

/-- The class of the cup of sign `!s`, as a class to the word `[!s, s]`. -/
noncomputable def cup' : (s : Bool) → FramedHom [] [!s, s]
  | true => cup false
  | false => cup true

/-- The class of the cap of sign `!s`, as a class from the word `[s, !s]`. -/
noncomputable def cap' : (s : Bool) → FramedHom [s, !s] []
  | true => cap false
  | false => cap true

/-- The class of the strand directed downwards with one full turn of the framing. -/
noncomputable def twist : FramedHom [true] [true] :=
  mk (FramedTangleB.twist 1) ⟨TangleB.strands_botWord [true], TangleB.strands_topWord [true]⟩

end FramedHom

end TangleB
