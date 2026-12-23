/-
The side of a cusp at a crossing of a code.
-/
import Canon.Lemmas.Virtual.CuspWord
import Canon.Lemmas.Virtual.Arrow.StateBound

/-!
# The side of the cusp at a disoriented smoothing

* `Virtual.Arrow.cuspWeight_eq_of_planar_side`: the cusp weight of a crossing of a code is the side
  on which the region between the two new arcs lies, with the sign of the agreement before it.
-/

namespace Virtual.Arrow

/-- At a smoothing against the orientation, left along `(c, i)`, the cusp points into the region
between the two new arcs.  That region lies to the left, counted with the agreement with the
orientation before the cusp, exactly as the cusp weight says: `(c, i)` is arrived at from outside,
the new arc turns to the neighbouring dart and the region between the arcs is on the side of the
two other darts. -/
theorem cuspWeight_eq_of_planar_side (D : Diagram.PD) (o : D.Orientation) (c : D.Crossing)
    (i : ZMod 4) :
    (o.out (c, i + 1) = o.out (c, i) →
        cuspWeight D o (c, i) = CuspWord.sideValue (!o.out (c, i))) ∧
      (o.out (c, i - 1) = o.out (c, i) →
        cuspWeight D o (c, i) = -CuspWord.sideValue (!o.out (c, i))) := by
  have key : ∀ out ov : ZMod 4 → Bool, out 2 = (!out 0) → out 3 = (!out 1) →
      (∀ j, ov (j + 1) = !ov j) → ∀ i,
      (out (i + 1) = out i → (if (out 0 == out 1) != ov 1 then 1 else -1) *
          ((bif ov i then 1 else -1) * (bif out i then -1 else 1)) =
            CuspWord.sideValue (!out i)) ∧
        (out (i - 1) = out i → (if (out 0 == out 1) != ov 1 then 1 else -1) *
          ((bif ov i then 1 else -1) * (bif out i then -1 else 1)) =
            -CuspWord.sideValue (!out i)) := by
    unfold CuspWord.sideValue
    decide
  have h0 := o.out_opp (c, 0)
  have h1 := o.out_opp (c, 1)
  simp only [Diagram.PD.opp, zero_add, show (1 : ZMod 4) + 2 = 3 by decide] at h0 h1
  exact key (fun j => o.out (c, j)) (fun j => D.isOver (c, j)) h0 h1 (D.isOver_rot c) i

end Virtual.Arrow
