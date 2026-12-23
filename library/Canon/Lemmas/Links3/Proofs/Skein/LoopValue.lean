import Canon.Lemmas.JonesDichotomy.GenericPlat
import Canon.Published2.KauffmanBracket.UnknotValue
import Canon.Skein.Algebra.Stacking

/-!
# The loop value and the skein variable of the Kauffman bracket

At a unit `A` the loop value of the Kauffman bracket, `JonesRep.Generic.loop A`, is `-A² - A⁻²`, the
official `Published2.KauffmanBracket.unknotValue A`.  The skein variable `Kauffman.delta A` is
`A² - A⁻²`, a different number: they are equal only in characteristic two. The loop value is minus
the quotient of the skein variables at `A²` and at `A`, the quantum integer `[2]` with the opposite
sign.

## Main results

* `Published3.Links.LoopValue.loop_eq_unknotValue`: the loop value is the official one.
* `Published3.Links.LoopValue.loop_eq_delta_iff`: the loop value is the skein variable only in
  characteristic two.
* `Published3.Links.LoopValue.loop_mul_delta`: the loop value times `δ(A)` is `-δ(A²)`.
-/

namespace Published3.Links.LoopValue

variable {K : Type*} [Field K]

/-- **The loop value** of the proof is the official one. -/
theorem loop_eq_unknotValue (A : Kˣ) :
    JonesRep.Generic.loop A = Published2.KauffmanBracket.unknotValue A :=
  rfl

/-- The loop value `-A² - A⁻²` is the skein variable `A² - A⁻²` only in characteristic two. -/
theorem loop_eq_delta_iff (A : Kˣ) : JonesRep.Generic.loop A = Kauffman.delta A ↔ (2 : K) = 0 := by
  rw [JonesRep.Generic.loop, Kauffman.delta, sub_left_inj, neg_eq_iff_add_eq_zero, ← two_mul]
  simp

/-- The loop value at `A` times the skein variable at `A` is minus the skein variable at `A²`. -/
theorem loop_mul_delta (A : Kˣ) :
    JonesRep.Generic.loop A * Kauffman.delta A = -Kauffman.delta (A ^ 2) := by
  rw [JonesRep.Generic.loop, Kauffman.delta, Kauffman.delta, ← inv_pow]
  push_cast
  ring

end Published3.Links.LoopValue
