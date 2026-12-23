/-
The signs of the tetrahedra of a closed braid cancel across every face.
-/
import Canon.Lemmas.QuantumHyperbolic.BraidComplex.Gluing
import Mathlib.Tactic.NormNum

/-!
# The signs of the complex of a closed braid

Two tetrahedra with a common face of the complex of a closed braid have their vertices in one
order, so their signs induce opposite orientations of the face exactly when the signs, times the
parities of the places of the opposite vertices, add up to zero.  This holds for `isPos`.

## Main results

* `QuantumHyperbolic.BraidComplex.isPos_cancels`: the two signed copies of every face cancel.
-/

noncomputable section

open scoped Classical

namespace QuantumHyperbolic.BraidComplex

variable {n : ℕ} (w : List (Fin (n - 1) × Bool))

/-- The signed copies of a face, on its two sides, cancel. -/
theorem isPos_cancels (f : Face w) :
    (-1 : ℤ) ^ (side w (f, false)).2.val *
        (bif isPos w (side w (f, false)).1 then 1 else -1) +
      (-1 : ℤ) ^ (side w (f, true)).2.val *
        (bif isPos w (side w (f, true)).1 then 1 else -1) = 0 := by
  rcases f with h | ⟨h, i⟩ | ⟨e, u⟩
  · simp only [side, Equiv.coe_fn_mk, toSide, isPos, cond_false, cond_true]
    cases sgn w h.1 <;> simp
  · simp only [side, Equiv.coe_fn_mk, toSide, isPos]
    obtain ⟨c, l, j⟩ := h
    cases hs : sgn w c <;> cases l <;> cases j <;> cases i <;>
      cases hr : reversed w (edgeAt w _) <;> simp [isOver, hs]
  · cases u <;> cases hr : reversed w e <;> simp [side, toSide, isPos, hr]

end QuantumHyperbolic.BraidComplex

end
