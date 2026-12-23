/-
The bracket of a virtual link diagram without virtual crossings.
-/
import Canon.LinkPoly.KauffmanBracket
import Canon.Virtual.KauffmanBracket

/-!
# The bracket of a classical diagram

The three-variable bracket `[D](A, B, d)` of a virtual link diagram gives, when no crossing is
virtual, the Kauffman bracket of the diagram: this is `d` times the value at `B = A⁻¹` and
`d = -A² - A⁻²`.

## Main results

* `Virtual.LinkDiagram.kauffmanBracket_code`: **the Kauffman bracket** of a classical diagram.
-/

namespace Virtual.LinkDiagram

open Diagram LaurentPolynomial

variable {V : LinkDiagram}

/-- Without virtual crossings the closed curves of a state are the circles of the code. -/
theorem numCircles_eq_numCircles_code (hV : ∀ c, V.isVirtual c = false) (s : V.code.State) :
    V.numCircles (fun c => s c.1) = V.code.numCircles s := by
  have h : V.smoothPerm (fun c => s c.1) = V.code.smoothPerm s := Equiv.ext fun d =>
    dif_pos (hV d.1)
  rw [numCircles, PD.numCircles, h]

/-- **The Kauffman bracket of a diagram without virtual crossings** is `d` times its bracket
`[D](A, B, d)` at `B = A⁻¹` and `d = -A² - A⁻²`.  The exponent of `d` in the bracket is the number
of closed curves less one. -/
theorem kauffmanBracket_code (hV : ∀ c, V.isVirtual c = false) :
    LinkPoly.kauffmanBracket V.code = V.bracketABd.coeff.sum fun e m =>
      (m : ℤ[T;T⁻¹]) * (T 1 ^ e.1.1 * T (-1) ^ e.1.2 * (-T 2 - T (-2)) ^ (e.2 + 1).toNat) := by
  classical
  let E : V.code.State ≃ V.State := (Equiv.subtypeUnivEquiv hV).symm.arrowCongr (Equiv.refl Bool)
  have hcard : ∀ (s : V.code.State) (b : Bool), (Finset.univ.filter fun c => E s c = b).card =
      (Finset.univ.filter fun c => s c = b).card := fun s b =>
    Finset.card_equiv (Equiv.subtypeUnivEquiv hV) fun c => by
      simp [E]
  have hA : (((isUnit_T (R := ℤ) 1).unit⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (-1) :=
    Units.inv_eq_of_mul_eq_one_right ((T_add 1 (-1)).symm.trans T_zero)
  rw [bracketABd, AddMonoidAlgebra.coeff_sum,
    ← Finsupp.sum_finsetSum_index (fun _ => by rw [Int.cast_zero, zero_mul])
      (fun _ _ _ => by rw [Int.cast_add, add_mul]), LinkPoly.kauffmanBracket, LinkPoly.bracketAt]
  refine Fintype.sum_equiv E _ _ fun s => ?_
  rw [AddMonoidAlgebra.coeff_single,
    Finsupp.sum_single_index (by rw [Int.cast_zero, zero_mul]), hcard, hcard,
    show V.numCircles (E s) = V.code.numCircles s from numCircles_eq_numCircles_code hV s,
    Int.cast_one, one_mul, sub_add_cancel, Int.toNat_natCast, hA, IsUnit.unit_spec,
    show (T 1 : ℤ[T;T⁻¹]) ^ 2 = T 2 from T_pow 1 2, show (T (-1) : ℤ[T;T⁻¹]) ^ 2 = T (-2) from
      T_pow (-1) 2]

end Virtual.LinkDiagram
