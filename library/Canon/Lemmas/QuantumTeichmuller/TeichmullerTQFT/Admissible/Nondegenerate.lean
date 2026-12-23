/-
Admissible triangulations are non-degenerate.
-/
import Canon.Lemmas.QuantumTeichmuller.Admissible.Homology
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.Admissible.Cocycle
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.Admissible.Damped

/-!
# Admissible triangulations are non-degenerate

## Main results

* `QuantumTeichmuller.OrderedTriangulation.IsRigid.isNondegenerate`
* `QuantumTeichmuller.OrderedTriangulation.IsAdmissible.isNondegenerate`
-/

namespace QuantumTeichmuller.OrderedTriangulation

/-- The forms of a rigid triangulation are independent, and its phases are non-degenerate. -/
theorem IsRigid.isNondegenerate {X : OrderedTriangulation} (hX : X.IsRigid) : X.IsNondegenerate :=
  ⟨hX.surjective_faceForms, fun _ hf hn hs hp => hX.eq_zero_of_pairing hn hf
    (fun t => sub_eq_zero.1 (congrFun hs t)) fun v hv =>
      (mul_eq_zero.1 (hp v hv)).resolve_left (by positivity)⟩

/-- Admissible triangulations are non-degenerate, being rigid. -/
theorem IsAdmissible.isNondegenerate {X : OrderedTriangulation} (hX : X.IsAdmissible) :
    X.IsNondegenerate :=
  (isAdmissible_iff_isRigid.1 hX).isNondegenerate

end QuantumTeichmuller.OrderedTriangulation
