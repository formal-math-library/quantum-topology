/-
The closure to several circles after gluing with turned strands, with the gluing map first.
-/
import Canon.Lemmas.StrandChord.ClosuresCap

/-!
# The closure to several circles after gluing with turned strands

`ChordAlgebra.closures_glue_turn` is the rule `ChordAlgebra.closures_glue` for the closure of a
glued element, with the hypotheses in the order gluing map, lists, circles, order of the lists,
turning.
-/

namespace StrandChord

namespace ChordAlgebra

variable (R : Type*) [CommRing R] {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {k : ℕ}

/-- **The closure after gluing with turned strands.**  Let strands be glued end to end, each
turned or not, the pieces of a glued strand lying on the circle of the glued strand, and let
`o` be lists of the strands in which a strand comes before another strand of its circle when
its glued strand comes first in the list `o'` of the circle, or when both are pieces of one
glued strand and it is the higher piece.  Then the closure along `o'` of a glued element is the
closure along `o` of the element with its strands turned as in the gluing. -/
theorem closures_glue_turn {p : ι → κ × ℕ} (hp : Function.Injective p) {comp : ι → Fin k}
    {o : Fin k → List ι} {comp' : κ → Fin k} {o' : Fin k → List κ}
    (ho : ∀ a, a ∈ o (comp a)) (ho' : ∀ s, s ∈ o' (comp' s)) (hc : ∀ a, comp' (p a).1 = comp a)
    (h : ∀ a b, comp a = comp b → (o (comp a)).idxOf a < (o (comp a)).idxOf b →
      (o' (comp a)).idxOf (p a).1 < (o' (comp a)).idxOf (p b).1 ∨
        ((p a).1 = (p b).1 ∧ (p b).2 < (p a).2))
    (r : ι → Bool) (x : ChordAlgebra R ι) :
    closures R comp' o' (glue R p r x) = closures R comp o (glue R (fun s => (s, 0)) r x) :=
  closures_glue R ho ho' hp r hc h x

end ChordAlgebra

end StrandChord
