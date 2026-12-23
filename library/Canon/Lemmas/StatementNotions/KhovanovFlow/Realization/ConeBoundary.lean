/-
The boundaries of the cells of a homotopy colimit over the cube.
-/
import Canon.Lemmas.StatementNotions.KhovanovFlow.ConeCellular
import Canon.Lemmas.StatementNotions.KhovanovFlow.PermutohedronBoundary
import Canon.Lemmas.Topology.CofibredCube

/-!
# The boundaries of the cells of a homotopy colimit over the cube

## Main results

* `StatementNotions.KhovanovFlow.cofibred_coneBoundary`: the boundary of a cell is cofibred.
-/

open Burnside Topology Set

namespace StatementNotions.KhovanovFlow

variable {n : ℕ}

/-- The ends of the interval of a cell are cofibred. -/
theorem cofibred_ends (u : Cube n) :
    Cofibred {s : {s : unitInterval // u = bottom n → s = 0} |
      u ≠ bottom n ∧ (s.1 = 0 ∨ s.1 = 1)} := by
  by_cases hu : u = bottom n
  · convert cofibred_empty
    exact eq_empty_of_forall_notMem fun s hs => hs.1 hu
  · let f : {s : unitInterval // u = bottom n → s = 0} ≃ₜ unitInterval :=
      { toEquiv := Equiv.subtypeUnivEquiv fun _ h => absurd h hu
        continuous_toFun := continuous_subtype_val
        continuous_invFun := continuous_id.subtype_mk _ }
    convert cofibred_endpoints.preimage_homeomorph f using 1
    ext s
    exact and_iff_right hu

/-- **The boundary of a cell of a homotopy colimit over the cube is cofibred.** -/
theorem cofibred_coneBoundary (u : Cube n) {A : Type*} [TopologicalSpace A] {B : Set A}
    (hB : Cofibred B) : Cofibred (coneBoundary u B) := by
  convert (cofibred_ends u).prod ((cofibred_facets (dropped u (bottom n))).prod hB) using 1
  ext ⟨s, p, t⟩
  simp only [coneBoundary, facets, mem_union, mem_prod, mem_univ, true_and, and_true,
    mem_ofPred_eq]
  exact or_comm.trans (or_congr_left or_comm)

end StatementNotions.KhovanovFlow
