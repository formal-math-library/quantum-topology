/-
Singular cycles of positive degree in a contractible space are boundaries.
-/
import Mathlib.Topology.Homotopy.Contractible
import Canon.Lemmas.SingularHomology.HomotopyBoundary

/-!
# Cycles in contractible spaces

The contraction moves a cycle of positive degree to a multiple of a constant simplex, which is a
boundary or zero according to the degree.

## Main results

* `SingularSubdivision.exists_sbdry_eq_of_contractibleSpace`
-/

open Finsupp

noncomputable section

namespace SingularSubdivision

variable {X : Type*} [TopologicalSpace X] {q : ℕ}

/-- The boundary of a constant simplex. -/
theorem sbdry_single_const (x : X) (a : ℤ) :
    sbdry X q (single (ContinuousMap.const _ x) a) =
      if Even q then 0 else single (ContinuousMap.const _ x) a := by
  rw [← smul_single_one (ContinuousMap.const _ x) a, map_smul, sbdry_single]
  simp only [ContinuousMap.const_comp]
  rw [← Finset.sum_smul, Fin.sum_neg_one_pow]
  by_cases h : Even q <;> simp [h, Nat.even_add]

/-- The image of a chain under a constant map is a multiple of the constant simplex. -/
theorem push_const {Y : Type*} [TopologicalSpace Y] (y : Y) (z : SChain X q) :
    push (ContinuousMap.const X y) q z =
      single (ContinuousMap.const _ y) (z.sum fun _ a => a) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [map_add, hf, hg, Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, single_add]
  | single σ a =>
    rw [← smul_single_one σ a, map_smul, push_single, ContinuousMap.const_comp]
    simp

/-- **Every cycle of positive degree in a contractible space is a boundary.** -/
theorem exists_sbdry_eq_of_contractibleSpace [ContractibleSpace X] {z : SChain X (q + 1)}
    (hz : sbdry X q z = 0) : ∃ w, sbdry X (q + 1) w = z := by
  obtain ⟨x, ⟨H⟩⟩ := id_nullhomotopic X
  obtain ⟨w, hw⟩ := exists_sbdry_eq_push_sub_push
    (F := ⟨fun p : ℝ × X => H (Set.projIcc 0 1 zero_le_one p.1, p.2), by fun_prop⟩) hz
  have h0 : (⟨fun p : ℝ × X => H (Set.projIcc 0 1 zero_le_one p.1, p.2), by fun_prop⟩ :
      C(ℝ × X, X)).comp ((ContinuousMap.const X 0).prodMk (.id X)) = .id X :=
    ContinuousMap.ext fun y => by simp
  have h1 : (⟨fun p : ℝ × X => H (Set.projIcc 0 1 zero_le_one p.1, p.2), by fun_prop⟩ :
      C(ℝ × X, X)).comp ((ContinuousMap.const X 1).prodMk (.id X)) = .const X x :=
    ContinuousMap.ext fun y => by simp
  rw [h0, h1, push_id, push_const] at hw
  have hc : sbdry X q (single (ContinuousMap.const _ x) (z.sum fun _ a => a)) = 0 := by
    rw [← push_const, ← push_sbdry, hz, map_zero]
  rw [sbdry_single_const] at hc
  by_cases h : Even q
  · refine ⟨single (ContinuousMap.const _ x) (z.sum fun _ a => a) - w, ?_⟩
    rw [map_sub, hw, sbdry_single_const, if_neg (by simpa [Nat.even_add_one] using h)]
    abel
  · rw [if_neg h] at hc
    exact ⟨-w, by rw [map_neg, hw, show (z.sum fun _ a => a) = 0 by simpa using hc]; simp⟩

end SingularSubdivision
