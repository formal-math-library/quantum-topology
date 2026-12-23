/-
The normalised bracket of a diagram without virtual crossings.
-/
import Canon.Lemmas.LinkPoly.JonesSkein
import Canon.Lemmas.LinkPoly.NormalisedBracket
import Canon.Virtual.ArrowPolynomial

/-!
# The normalised bracket extends the Jones polynomial

The normalised bracket of an oriented virtual link diagram is a Laurent polynomial in `A`.  If the
diagram has no virtual crossing, it is the Jones polynomial of the diagram with `A⁻²` put for
`t^(1/2)`.

## Main results

* `Virtual.OrientedDiagram.normalizedBracket_eq_jones`
-/

open Diagram LaurentPolynomial

namespace Virtual.OrientedDiagram

variable (X : OrientedDiagram)

/-- Without virtual crossings the bracket is the state sum of the classical diagram in which a
circle counts `1`. -/
theorem bracket_eq_normBracket (h : ∀ c, X.isVirtual c = false) :
    X.bracket = LinkPoly.normBracket (isUnit_T (R := ℤ) 1).unit X.code := by
  let e : X.ClassicalCrossing ≃ X.code.Crossing := Equiv.subtypeUnivEquiv h
  refine Fintype.sum_equiv (e.arrowCongr (.refl Bool)) _ _ fun s => ?_
  have hs : X.smoothPerm s = X.code.smoothPerm (e.arrowCongr (.refl Bool) s) :=
    Equiv.ext fun d => dif_pos (h d.1)
  have hc (b : Bool) : (Finset.univ.filter fun c => s c = b).card =
      (Finset.univ.filter fun c => e.arrowCongr (.refl Bool) s c = b).card :=
    Finset.card_equiv e fun c => by simp
  rw [LinkDiagram.stateExponent, LinkDiagram.numCircles, hs, hc, hc, LinkPoly.unit_T_inv,
    IsUnit.unit_spec, IsUnit.unit_spec, T_pow, T_pow, T_pow, T_pow, ← T_add, mul_one, mul_neg_one,
    ← sub_eq_add_neg]
  rfl

/-- **The normalised bracket of a diagram without virtual crossings is its Jones polynomial**, with
`t^(1/2) = A⁻²`. -/
theorem normalizedBracket_eq_jones (h : ∀ c, X.isVirtual c = false) :
    X.normalizedBracket = eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T (-2)).unit
      (LinkPoly.jones X.code X.orientation) := by
  have hw : X.writhe = X.code.writhe X.orientation :=
    Fintype.sum_equiv (Equiv.subtypeUnivEquiv h) _ _ fun _ => rfl
  have hu : (isUnit_T (R := ℤ) 3).unit = (isUnit_T 1).unit ^ 3 := Units.ext (T_pow 1 3).symm
  have hv : Units.map
      (eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T (-2)).unit : ℤ[T;T⁻¹] →* ℤ[T;T⁻¹])
      (isUnit_T 1).unit = (isUnit_T 1).unit⁻¹ ^ 2 := by
    rw [LinkPoly.unit_T_inv]
    exact Units.ext (by simp [T_pow])
  rw [LinkPoly.jones, LinkPoly.map_jonesAt, hv, LinkPoly.jonesAt_eq_zpow_mul_normBracket,
    ← X.bracket_eq_normBracket h, normalizedBracket, writheFactor, hw, hu]

end Virtual.OrientedDiagram
