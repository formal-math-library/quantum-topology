/-
Bounds for the sheets of curves at their ends.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.Basic
import Mathlib.Algebra.Field.Periodic
import Mathlib.Analysis.Complex.Liouville

/-!
# The sheets are bounded

The sheets of a curve at an end are periodic up to their order and tend to zero, so they are bounded
with their derivatives at a distance from the boundary.

## Main result

* `SeibergWitten.VortexEnd.IsSheets.exists_norm_le_of_le`.
-/

open Complex Filter Metric Set Topology

namespace SeibergWitten.VortexEnd

variable {τ φ S : ℝ} {m : ℕ} {a : Fin m → ℂ → ℂ}

/-- **The sheets are bounded** with their derivatives. -/
theorem IsSheets.exists_norm_le_of_le (ha : IsSheets τ φ S a) (hτ : 0 < τ) {d : ℝ} (hd : 0 < d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ i b, S + d ≤ b.re → ‖a i b‖ ≤ K ∧ ‖deriv (a i) b‖ ≤ K := by
  have h1 : ∀ᶠ b in comap re atTop, ∀ i, ‖a i b‖ < 1 := eventually_all.2 fun i =>
    (tendsto_zero_iff_norm_tendsto_zero.1 (ha.tendsto i)).eventually_lt_const one_pos
  obtain ⟨s, -, h2⟩ := (atTop_basis.comap re).eventually_iff.1 h1
  -- the sum of the norms is periodic
  obtain ⟨σ, hσ⟩ := ha.exists_apply_add
  set N : ℂ → ℝ := fun b => ∑ i, ‖a i b‖ with hN
  have h3 {x : ℝ} (hx : S < x) : Function.Periodic (fun t : ℝ => N ⟨x, t⟩) τ := fun t => by
    have h4 (i : Fin m) : ‖a i ⟨x, t + τ⟩‖ = ‖a (σ i) ⟨x, t⟩‖ := by
      have h5 : (⟨x, t + τ⟩ : ℂ) = ⟨x, t⟩ + τ * I := Complex.ext (by simp) (by simp)
      rw [h5, hσ i _ hx, norm_mul, ← neg_mul, ← ofReal_neg, norm_exp_ofReal_mul_I, one_mul]
    simp only [hN, h4]
    exact Equiv.sum_comp σ fun i => ‖a i ⟨x, t⟩‖
  have h4 : IsCompact ((fun q : ℝ × ℝ => (⟨q.1, q.2⟩ : ℂ)) '' Icc (S + d / 2) s ×ˢ Icc 0 τ) :=
    (isCompact_Icc.prod isCompact_Icc).image equivRealProdCLM.symm.continuous
  obtain ⟨C, hC⟩ := h4.exists_bound_of_continuousOn (f := N) (continuousOn_finsetSum _ fun i _ =>
    ((ha.differentiableOn i).continuousOn.mono (by
      rintro _ ⟨q, hq, rfl⟩
      change S < q.1
      linarith [hq.1.1])).norm)
  have h5 (i : Fin m) (b : ℂ) (hb : S + d / 2 ≤ b.re) : ‖a i b‖ ≤ max 1 C := by
    rcases le_or_gt s b.re with h6 | h6
    · exact (h2 h6 i).le.trans (le_max_left _ _)
    · obtain ⟨y, hy, h7⟩ := (h3 (by linarith : S < b.re)).exists_mem_Ico₀ hτ b.im
      refine (Finset.single_le_sum (f := fun i => ‖a i b‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ i)).trans (le_trans (h7.trans_le ((le_abs_self _).trans
          (hC _ ⟨(b.re, y), ⟨⟨hb, h6.le⟩, Ico_subset_Icc_self hy⟩, rfl⟩))) (le_max_right _ _))
  refine ⟨max (max 1 C) (max 1 C / (d / 2)), by positivity, fun i b hb =>
    ⟨(h5 i b (by linarith)).trans (le_max_left _ _), le_trans ?_ (le_max_right _ _)⟩⟩
  have h6 (c : ℂ) (hc : c ∈ closedBall b (d / 2)) : S + d / 2 ≤ c.re := by
    have h7 := (abs_le.1 ((abs_re_le_norm (c - b)).trans (mem_closedBall_iff_norm.1 hc))).1
    rw [sub_re] at h7
    linarith
  exact norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hd)
    (DifferentiableOn.diffContOnCl_ball (U := {b | S < b.re}) (ha.differentiableOn i)
      fun c hc => lt_of_lt_of_le (by linarith) (h6 c hc))
    fun c hc => h5 i c (h6 c (sphere_subset_closedBall hc))

end SeibergWitten.VortexEnd
