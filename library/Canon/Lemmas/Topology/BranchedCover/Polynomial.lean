import Canon.Lemmas.Topology.BranchedCover.Proper
import Canon.Lemmas.Topology.ConnectedDiff
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Polynomials are branched coverings

* `Polynomial.isBranchedCovering_eval`: a complex polynomial of positive degree is a branched
  covering of the plane over each finite set that contains its critical values.
-/

open Set Topology Polynomial

/-- **A complex polynomial is a branched covering** of the plane over each finite set that contains
its critical values. -/
theorem Polynomial.isBranchedCovering_eval {P : ℂ[X]} (hP : 0 < P.natDegree) {S : Set ℂ}
    (hS : S.Finite) (h : ∀ z, P.derivative.eval z = 0 → P.eval z ∈ S) :
    IsBranchedCovering (fun z => P.eval z) S := by
  have hdeg := natDegree_pos_iff_degree_pos.1 hP
  have hfin : ∀ a, ((fun z => P.eval z) ⁻¹' {a}).Finite := fun a => by
    have hPa : P ≠ C a := fun h => hP.ne' (by rw [h, natDegree_C])
    exact preimage_eval_singleton hPa ▸ rootSet_finite _ _
  have hS' : ((fun z => P.eval z) ⁻¹' S).Finite := by
    rw [← biUnion_preimage_singleton]
    exact hS.biUnion fun a _ => hfin a
  have hr : 1 < Module.rank ℝ ℂ := by simp
  refine .of_isProperMap (P.isProperMap_eval hdeg) (fun a => ?_) hfin
    (P.isCoveringMapOn_eval.mono (compl_subset_compl.2 (image_subset_iff.2 h)))
    (fun y N => exists_isConnected_diff_of_countable hr hS.countable y)
    fun x N => exists_isConnected_diff_of_countable hr hS'.countable x
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (P - C a) ((degree_sub_C hdeg).symm ▸ hdeg.ne')
  exact ⟨z, by simpa [sub_eq_zero] using hz⟩
