import Canon.Other.Proofs.FiniteType.Goussarov.GeometricBraid
import Canon.Other.Proofs.Knot.KnotType
import Mathlib.LinearAlgebra.Ray

/-!
# The moves of Goussarov and Habiro

The tangle `Bₙ` has `n + 2` components, and becomes trivial when any one of them is removed. It is
drawn as a pure braid: `B₀` is a clasp of two strands and `Bₙ₊₁` is the commutator of `Bₙ` with a
clasp of its last strand and one further strand. The move `Mₙ` puts the trivial tangle in its
place.
-/

noncomputable section

namespace Canon

namespace BraidWord

/-- The inverse word: the letters in reverse order with opposite exponents. -/
def invWord {n : ℕ} (w : BraidWord n) : BraidWord n := (w.map fun l => (l.1, !l.2)).reverse

/-- A word for the pure braid of the tangle `Bₙ` on `n + 2` strands: a clasp `σ₀²` for `n = 0`,
and the commutator `x a x⁻¹ a⁻¹` of `x = Bₙ` with the clasp `a = σₙ₊₁²` of the last two strands
for `n + 1`. It is a Brunnian tangle, with the trivial tangle given by the empty word.


-/
def brunnianWord : (n : ℕ) → BraidWord (n + 2)
  | 0 => [(⟨0, by omega⟩, true), (⟨0, by omega⟩, true)]
  | n + 1 =>
    let x : BraidWord (n + 3) :=
      (brunnianWord n).map fun l => (⟨l.1, by have := l.1.isLt; omega⟩, l.2)
    let a : BraidWord (n + 3) := [(⟨n + 1, by omega⟩, true), (⟨n + 1, by omega⟩, true)]
    x ++ a ++ invWord x ++ invWord a

/-- Some knot of type `k` meets the box in the braid of `w`, and some knot of type `k'` meets it in
straight strands and agrees with the first knot, directions included, outside the box. -/
def Replacement {m : ℕ} (w : BraidWord m) (k k' : KnotType) : Prop :=
  ∃ K K' : Knot, K.type = k ∧ K'.type = k' ∧
    Set.range K.curve ∩ box m = geometricBraid w ∧
    Set.range K'.curve ∩ box m = geometricBraid ([] : BraidWord m) ∧
    Set.range K.curve \ box m = Set.range K'.curve \ box m ∧
    ∀ s t, K.curve s = K'.curve t → K.curve s ∉ box m →
      SameRay ℝ (deriv K.curve s) (deriv K'.curve t)

end BraidWord

/-- The move `Mₙ` on knot types, from `k` to `k'`: some knot of type `k` meets a ball, drawn as a
box, in the tangle `Bₙ`, and some knot of type `k'` meets it in the trivial tangle `Tₙ` and agrees
with the first knot, directions included, outside the ball.


-/
def BrunnianMove (n : ℕ) (k k' : KnotType) : Prop :=
  BraidWord.Replacement (BraidWord.brunnianWord n) k k'

end Canon
