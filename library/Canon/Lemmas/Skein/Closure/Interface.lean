/-
The edge numbers of a closure of a glued space of ideal triangles.
-/
import Canon.Lemmas.Skein.Closure.Pattern

/-!
# The edge numbers of a closure

Let `P` be a closure pattern of a labelling `side₀` of the sides of a family of ideal triangles
(`Surface.ClosurePattern`).  A stated tangle of the glued space of `side₀` with `P.num b` ends
on every boundary side `b` is closed up in the fans of `P` by strands which run through the
triangles of the fans: the strand `(b, i)` crosses the spines of the ears `(b, j)`, `j < i`, and
leaves through the final side of the ear `(b, i)`.  The numbers of points of the closed-up
tangle on the sides of the triangles of the fans are the *edge numbers of a closure*.

## Main definitions

* `Surface.ClosurePattern.IsClosed k`: the edge numbers `k` are those of a closure.
-/

universe u t

namespace Surface

namespace ClosurePattern

variable {F : Type u} {E : Type t} {side₀ : F → Fin 3 → E} (P : ClosurePattern side₀)

/-- The edge numbers `k` on the labels of the closure are *those of a closure*: `num b` on
every boundary side `b`, the number of the strands which cross it on every spine, `1` on every
pair of matched final sides and `0` on the folds of the caps. -/
def IsClosed (k : P.Label → ℤ) : Prop :=
  (∀ b : BoundarySide side₀, k (Label.old (side₀ b.1.1 b.1.2)) = P.num b) ∧
  (∀ x : P.End, k (Label.spine x) = (P.num x.1 : ℤ) - x.2 - 1) ∧
  (∀ s, k (Label.final s) = 1) ∧ ∀ b, k (Label.fold b) = 0

end ClosurePattern

end Surface
