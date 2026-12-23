/-
The two notions of an admissible triangulation agree.
-/
import Canon.Lemmas.QuantumTeichmuller.Admissible.Homology
import Canon.Lemmas.StatementNotions.AdmissibleTriangulation.Cocycles
import Canon.Lemmas.StatementNotions.AdmissibleTriangulation.Vanishing

/-!
# The two notions of an admissible triangulation

## Main results

* `StatementNotions.isRigid_iff`: a triangulation is rigid if it has no relative cocycle but zero.
* `StatementNotions.isAdmissibleTriangulation_iff_isAdmissible`: `IsAdmissibleTriangulation` and
  `OrderedTriangulation.IsAdmissible` say the same.
-/

open QuantumTeichmuller QuantumTeichmuller.OrderedTriangulation

namespace StatementNotions

variable {X : OrderedTriangulation}

/-- A triangulation is rigid if and only if zero is its only relative cocycle. -/
theorem isRigid_iff : X.IsRigid ↔ ∀ w, IsRelativeCocycle X w → w = 0 :=
  ⟨fun h w hw => h w hw.2 fun t i j k hij hjk => (hw.1 t i j k hij hjk).symm,
    fun h w h0 hw => h w ⟨fun t i j k hij hjk => (hw t i j k hij hjk).symm, h0⟩⟩

/-- Both notions of an admissible triangulation agree. -/
theorem isAdmissibleTriangulation_iff_isAdmissible :
    IsAdmissibleTriangulation X ↔ X.IsAdmissible :=
  ⟨fun h => isAdmissible_iff_isRigid.2 (isRigid_iff.2 fun _ => h.eq_zero),
    fun h => isAdmissibleTriangulation_of_forall_eq_zero
      (isRigid_iff.1 (isAdmissible_iff_isRigid.1 h))⟩

end StatementNotions
