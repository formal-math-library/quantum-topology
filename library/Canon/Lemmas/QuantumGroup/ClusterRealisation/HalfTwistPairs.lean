import Canon.QuantumGroup.ClusterRealisation
import Mathlib.Data.List.FinRange

/-!
# The pairs of partial path products along the half twist

The exponents, in two punctured discs, of the vectors at which the four flips of the half twist
mutate: within a flip by its steps, and in a step by the position in the rectangle of centres,
which the third flip runs through backwards.
The four flips run over the halves of the `Λ`-paths of the left disc and of the `V`-paths of the
right one.
-/

namespace QuantumGroup.ClusterRealisation

/-- The position in a step as the flip `h` runs through it: the third flip, `h = (0, 1)`, takes
the positions backwards, its quadrilateral being turned by a half turn. -/
def turnIndex (h : ℕ × ℕ) {m : ℕ} (a : Fin m) : Fin m :=
  if h = (0, 1) then a.rev else a

/-- Turning twice changes nothing. -/
@[simp]
theorem turnIndex_turnIndex (h : ℕ × ℕ) {m : ℕ} (a : Fin m) :
    turnIndex h (turnIndex h a) = a := by
  unfold turnIndex
  split <;> simp

/-- The pairs of a partial product of a `Λ`-path in the first disc and of the `V`-path of the same
node in the second, in the order in which the half twist meets them. -/
def halfTwistPairs (n : ℕ) : List (DiscVertex n ⊕ DiscVertex n → ℤ) :=
  [(0, 0), (1, 0), (0, 1), (1, 1)].flatMap fun h : ℕ × ℕ =>
    (List.finRange n).flatMap fun s : Fin n =>
      (List.finRange ((s : ℕ) + 1)).flatMap fun a₀ : Fin ((s : ℕ) + 1) =>
        (List.finRange (n - (s : ℕ))).map fun b₀ : Fin (n - (s : ℕ)) =>
        let a := turnIndex h a₀
        let b := turnIndex h b₀
        let j : Fin n := ⟨(a : ℕ) + b, by have := a.isLt; have := b.isLt; omega⟩
        Sum.elim (pathExponent true j.rev ((s : ℕ) - a + 1 + h.1 * (n - a - b)))
          (pathExponent false j ((a : ℕ) + 1 + h.2 * ((a : ℕ) + b + 1)))

end QuantumGroup.ClusterRealisation
