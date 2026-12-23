import Canon.FareySet.Basic
import Canon.Lemmas.Combinatorics.NoncrossingTrees
import Mathlib.Order.Circular.ZMod

/-!
# Crossing chords of a polygon are crossing pairs of a cyclic order

`NoncrossingPartition.Crosses e f` says of two ordered pairs of numbers below `n` that their ends
alternate on a circle; it is written out with the four rotations of a chain of inequalities.
`FareySet.Crosses s t` says of two unordered pairs of points of any cyclically ordered set that
they are linked. For the numbers below `n`, with their cyclic order, they are the same relation.
-/

namespace SharedLemmasB.CrossingChords

variable {n : ℕ}

/-- Four numbers below `n` are in cyclic order when the second lies between the first and the
third and the fourth between the third and the first. -/
theorem cyclic_iff_sbtw {a b c d : Fin n} :
    NoncrossingPartition.Cyclic a b c d ↔ sbtw a b c ∧ sbtw c d a := by
  have h (x y z : Fin n) : sbtw x y z ↔ x < y ∧ y < z ∨ y < z ∧ z < x ∨ z < x ∧ x < y := Iff.rfl
  rw [h, h, NoncrossingPartition.Cyclic]
  simp only [Fin.lt_def]
  omega

/-- Two chords of a polygon cross exactly when their pairs of ends are linked in the cyclic order
of its corners. -/
theorem crosses_iff (e f : Fin n × Fin n) :
    NoncrossingPartition.Crosses e f ↔ FareySet.Crosses s(e.1, e.2) s(f.1, f.2) := by
  simp only [NoncrossingPartition.Crosses, cyclic_iff_sbtw, FareySet.Crosses]
  constructor
  · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
    exacts [⟨_, _, _, _, rfl, rfl, h, h'⟩, ⟨_, _, _, _, rfl, Sym2.eq_swap, h, h'⟩]
  · rintro ⟨a, b, c, d, hs, ht, h, h'⟩
    rw [Sym2.eq_iff] at hs ht
    obtain ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ := hs <;> obtain ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩ := ht <;> subst a b c d
    exacts [.inl ⟨h, h'⟩, .inr ⟨h, h'⟩, .inr ⟨h', h⟩, .inl ⟨h', h⟩]

end SharedLemmasB.CrossingChords
