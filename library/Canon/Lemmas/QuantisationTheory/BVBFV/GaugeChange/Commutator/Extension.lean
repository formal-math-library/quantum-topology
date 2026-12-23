/-
The extension of a field on the boundary variables.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.Commutator.Kernel

/-!
# Fields on the boundary variables

## Main results

* `QuantisationTheory.BVBFV.collapseField_liftKernel_with_eta`: the extension to all variables does
  not depend on the propagator.
-/

open scoped Manifold ContDiff
open BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} (G : GaugeData n P.M P.N)

/-- The extension of a field on the boundary variables does not depend on the propagator. -/
theorem collapseField_liftKernel_with_eta (η : P.PairForm n)
    (κ' : List ((G.boundaryData G.eta).variables ι).Point →
      List (StateRing × List ((G.boundaryData G.eta).variables ι).Point))
    (f : List (G.variables ι).Point → StateRing) (l : List (G.variables ι).Point) :
    collapseField (liftKernel { G with eta := η } κ') f l =
      collapseField (liftKernel G κ') f l := by
  have hincl : (boundaryInclusion G G.eta :
      ((G.boundaryData G.eta).variables ι).Point → (G.variables ι).Point) =
      boundaryInclusion { G with eta := η } η := by
    funext x
    obtain ⟨⟨_, _, r⟩ | c, α⟩ := x
    · exact (r : Empty).elim
    · rfl
  refine splitSum_congr fun S T _ => ?_
  by_cases hS : ∃ x ∈ S, CompositeIndex.block? x.1 = none
  · rw [liftKernel_eq_nil_of_mem κ' hS,
      liftKernel_eq_nil_of_mem (G := { G with eta := η }) κ' hS]
  obtain ⟨S', rfl⟩ := exists_map_boundaryInclusion G S fun x hx hb => hS ⟨x, hx, hb⟩
  rw [listKernelValue_liftKernel, hincl]
  exact listKernelValue_liftKernel (G := { G with eta := η }) κ' S' _

end QuantisationTheory.BVBFV

end
