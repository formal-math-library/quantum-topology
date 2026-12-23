import Canon.Other.Proofs.DiagramAlgebra.CategorifiedQuantumGroup.Diagram
import Canon.Other.Proofs.Lemmas.Algebra.NilHecke

/-!
# The idempotent of a divided power

On parallel strands of one label the longest word in the crossings, with the staircase of dots on
top, represents the idempotent that cuts out a divided power.
-/

noncomputable section

namespace Canon

variable {I X k : Type*} [AddCommGroup X] [CommRing k] {D : CartanDatum I}
  {R : RootDatum D X}

namespace CategorifiedQuantumGroup

open Generator SignedIndex
open GradedTwoQuiver hiding degree source target

variable (k R) in
/-- The crossing of the strands in the positions `a`, `a + 1` among `m` strands with the signed
index `s`, and zero when there are no such strands. -/
def strandCrossing (s : SignedIndex I) (m a : ℕ) : (quiver R).DiagramAlgebra k :=
  if a + 1 < m then
    match s with
    | .pos i => (quiver R).slice k (List.replicate a (.pos i)) (Generator.crossUp i i)
        (List.replicate (m - 2 - a) (.pos i))
    | .neg i => -(quiver R).slice k (List.replicate a (.neg i)) (Generator.crossDown i i)
        (List.replicate (m - 2 - a) (.neg i))
  else 0

variable (k R) in
/-- The dot on the strand in the position `a` among `m` strands with the signed index `s`, and zero
when there is no such strand. -/
def strandDot (s : SignedIndex I) (m a : ℕ) : (quiver R).DiagramAlgebra k :=
  if a < m then (quiver R).slice k (List.replicate a s) (Generator.dot s)
      (List.replicate (m - 1 - a) s) else 0

variable (k R) in
/-- The diagram of the idempotent of the `m`-th divided power on `m` strands with the signed
index `s`: the longest word in the crossings with the dots `m - 1, …, 1, 0` on top, times
`(-1)^(m(m-1)/2)` for downward strands, the sign being carried by the crossings. In a product the
left factor is the lower diagram. At every weight it represents the idempotent 2-morphism that
`dividedPower` cuts out. -/
def dividedIdempotentDiagram (s : SignedIndex I) (m : ℕ) : (quiver R).DiagramAlgebra k :=
  longestWord (strandCrossing k R s m) m * staircase (strandDot k R s m) m

end CategorifiedQuantumGroup

end Canon
