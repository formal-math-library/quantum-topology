import Canon.Other.Proofs.Lemmas.Knot.TwoBridge.AdequateDiagram
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Recurrence.DegreeTwo

/-!
# The recurrence polynomial of a two-bridge knot has degree at least two

A two-bridge knot has an adequate diagram, so for a non-trivial one the coloured Jones polynomials
satisfy no recurrence of first order.

## Main results

* `Canon.two_le_natDegree_of_isTwoBridgeOfType`
-/

noncomputable section

open scoped LaurentPolynomial
open Polynomial

namespace Canon

/-- The recurrence polynomial of a non-trivial two-bridge knot has degree at least two. -/
theorem two_le_natDegree_of_isTwoBridgeOfType {K : Knot} (hK : ¬K.1.IsUnknot) {p : ℕ} {m : ℤ}
    (h : K.1.IsTwoBridgeOfType p m) (hp : p ≠ 0) {D : LinkDiagram} (hD : D.Represents K.1)
    {α : (ℤ[T;T⁻¹])[X][X]}
    (hα : IsRecurrencePolynomial laurentComplexification variableSquare
      (fun n => laurentComplexification (D.coloredJones n)) α) :
    2 ≤ α.natDegree :=
  let ⟨_, hD₀, had⟩ := Knot.exists_isAdequate_of_isTwoBridgeOfType h hp
  two_le_natDegree_of_isAdequate hK hD hD₀ had hα

end Canon

end
