/-
Bounds of the coefficients of Laurent expansions.
-/
import Canon.Lemmas.ConformalBlock.Finiteness.Residues
import Mathlib.Analysis.Complex.Liouville

/-!
# Bounds of Laurent coefficients

A function holomorphic on a punctured disc which is meromorphic at the centre has Laurent
coefficients bounded by its maximum on the boundary circle.

## Main results

* `LaurentSeries.IsExpansionAtZero.norm_coeff_le`: Cauchy's estimate for expansions.
-/

noncomputable section

open Filter Metric Set
open scoped Topology

namespace LaurentSeries

/-- **Cauchy's estimate for expansions.**  If `F` is holomorphic on the punctured closed disc of
radius `ρ` and at most `B` on its circle, the coefficient of degree `j` of its expansion is at
most `B ρ ^ (-j)`. -/
theorem IsExpansionAtZero.norm_coeff_le {c : LaurentSeries ℂ} {F : ℂ → ℂ}
    (h : c.IsExpansionAtZero F) {ρ B : ℝ} (hρ : 0 < ρ)
    (hF : ∀ z ∈ closedBall (0 : ℂ) ρ, z ≠ 0 → DifferentiableAt ℂ F z)
    (hB : ∀ z ∈ sphere (0 : ℂ) ρ, ‖F z‖ ≤ B) (j : ℤ) : ‖c.coeff j‖ ≤ B * ρ ^ (-j) := by
  set N : ℤ := min j c.order
  obtain ⟨A, hA, hFA, hco⟩ := h.exists_eq_zpow_mul (N := N)
    fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hn (min_le_right _ _))
  classical
  set G : ℂ → ℂ := Function.update (fun z => z ^ (-N) * F z) 0 (A 0) with hGdef
  have hGA : G =ᶠ[𝓝 0] A := by
    rw [eventuallyEq_iff_exists_mem]
    rw [eventually_nhdsWithin_iff] at hFA
    refine ⟨_, hFA, fun z hz => ?_⟩
    rcases eq_or_ne z 0 with rfl | hz0
    · simp [hGdef]
    · rw [hGdef, Function.update_of_ne hz0, hz hz0, ← mul_assoc, ← zpow_add₀ hz0, neg_add_cancel,
        zpow_zero, one_mul]
  have hdiff : ∀ z ∈ closedBall (0 : ℂ) ρ, DifferentiableAt ℂ G z := fun z hz => by
    rcases eq_or_ne z 0 with rfl | hz0
    · exact hA.differentiableAt.congr_of_eventuallyEq hGA
    · refine ((differentiableAt_zpow (m := -N).2 (Or.inl hz0)).mul (hF z hz hz0)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ne.mem_nhds hz0] with w hw
      exact Function.update_of_ne hw _ _
  have hcl : DiffContOnCl ℂ G (ball 0 ρ) := DifferentiableOn.diffContOnCl fun z hz =>
    (hdiff z (closure_ball_subset_closedBall hz)).differentiableWithinAt
  have hGB : ∀ z ∈ sphere (0 : ℂ) ρ, ‖G z‖ ≤ ρ ^ (-N) * B := fun z hz => by
    have hn : ‖z‖ = ρ := by simpa using hz
    have hz0 : z ≠ 0 := fun e => hρ.ne (by rw [← hn, e, norm_zero])
    rw [hGdef, Function.update_of_ne hz0, norm_mul, norm_zpow, hn]
    exact mul_le_mul_of_nonneg_left (hB z hz) (by positivity)
  obtain ⟨i, hi⟩ := Int.le.dest (min_le_left j c.order)
  have hcoeff : c.coeff j = iteratedDeriv i G 0 / i.factorial := by
    rw [← hi, ← hco i, TopologicalRecursion.taylorSeries, PowerSeries.coeff_mk,
      hGA.iteratedDeriv_eq i]
  have hb := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le i hρ hcl hGB
  rw [hcoeff, norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity)]
  refine hb.trans_eq ?_
  rw [← hi, neg_add, zpow_add₀ hρ.ne', zpow_neg _ (i : ℤ), zpow_natCast]
  field_simp
  exact mul_comm _ _

end LaurentSeries

end
