import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.Sets.Opens

/-!
# Open connected parts of an open interval

An open connected subset of the interval `(-1, 1)` is homeomorphic to it.
-/

open Set TopologicalSpace

namespace Canon

/-- An open connected subset of `(-1, 1)` is homeomorphic to `(-1, 1)`. -/
theorem nonempty_homeomorph_openInterval_of_isConnected (J : Opens (Ioo (-1 : ℝ) 1))
    (hJ : IsConnected (J : Set (Ioo (-1 : ℝ) 1))) :
    Nonempty ((J : Set (Ioo (-1 : ℝ) 1)) ≃ₜ Ioo (-1 : ℝ) 1) := by
  let S : Set ℝ := Subtype.val '' (J : Set (Ioo (-1 : ℝ) 1))
  have hconn : IsConnected S := hJ.image _ continuous_subtype_val.continuousOn
  have hopen : IsOpen S := isOpen_Ioo.isOpenMap_subtype_val _ J.isOpen
  have hsub : S ⊆ Ioo (-1 : ℝ) 1 := fun x hx ↦ by
    obtain ⟨y, -, rfl⟩ := hx
    exact y.2
  have hba : BddAbove S := bddAbove_Ioo.mono hsub
  have hbb : BddBelow S := bddBelow_Ioo.mono hsub
  have hS : S = Ioo (sInf S) (sSup S) := by
    refine Subset.antisymm (fun x hx ↦ ⟨?_, ?_⟩)
      (hconn.Ioo_csInf_csSup_subset hbb hba)
    · refine lt_of_le_of_ne (csInf_le hbb hx) fun h ↦ ?_
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen x hx
      have := csInf_le hbb (hball (show x - ε / 2 ∈ Metric.ball x ε by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith))
      linarith
    · refine lt_of_le_of_ne (le_csSup hba hx) fun h ↦ ?_
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen x hx
      have := le_csSup hba (hball (show x + ε / 2 ∈ Metric.ball x ε by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith))
      linarith
  obtain ⟨x, hx⟩ := hconn.nonempty
  rw [hS] at hx
  have hlt : sInf S < sSup S := hx.1.trans hx.2
  let m : ℝ := (sSup S - sInf S) / 2
  have hm : 0 < m := by simp only [m]; linarith
  have himg : affineHomeomorph m ((sInf S + sSup S) / 2) hm.ne' '' Ioo (-1 : ℝ) 1 = S := by
    conv_rhs => rw [hS]
    rw [affineHomeomorph_image_Ioo _ _ _ _ hm]
    congr 1 <;> simp only [m] <;> ring
  exact ⟨((Topology.IsEmbedding.subtypeVal).homeomorphImage _).trans
    ((Homeomorph.setCongr himg).symm.trans
      ((affineHomeomorph m ((sInf S + sSup S) / 2) hm.ne').image _).symm)⟩

end Canon
