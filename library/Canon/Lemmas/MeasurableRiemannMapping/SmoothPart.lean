/-
Solutions of the Beltrami equation are smooth where the coefficient is.
-/
import Canon.Lemmas.Kleinian.Teichmueller.Solution
import Canon.Lemmas.MeasurableRiemannMapping.Locality
import Canon.Lemmas.MeasurableRiemannMapping.Locality.Basic
import Canon.Lemmas.MeasurableRiemannMapping.MeasurableSolution

/-!
# Smooth parts of quasiconformal maps

Where the coefficient of a normalised solution is smooth, the solution is a holomorphic function of
the smooth solution for a coefficient with compact support that agrees with it nearby.

## Main result

* `MeasurableRiemann.contDiffAt_of_coefficient`: the solution is smooth there.
-/

open Complex Filter MeasureTheory Metric Set Topology
open scoped ContDiff
open StableMappingClass.Moduli

noncomputable section

namespace MeasurableRiemann

variable {k : ℝ} {F : ℂ ≃ₜ ℂ} {μ p : ℂ → ℂ} {V : Set ℂ} {z : ℂ}

/-- **A solution is smooth where its coefficient is.** -/
theorem contDiffAt_of_coefficient (h₀ : 0 ≤ k) (h₁ : k < 1) (hμm : AEStronglyMeasurable μ volume)
    (hμb : ∀ z, ‖μ z‖ ≤ k) (F0 : F 0 = 0) (F1 : F 1 = 1)
    (hF : HasWeakWirtinger F p fun z => μ z * p z) (hV : IsOpen V) (hμ : ContDiffOn ℝ ∞ μ V)
    (hz : z ∈ V) : ContDiffAt ℝ ∞ F z ∧ wirtinger F z ≠ 0 ∧
      wirtingerBar F z = μ z * wirtinger F z := by
  obtain ⟨r, hr, hrV⟩ := nhds_basis_closedBall.mem_iff.1 (hV.mem_nhds hz)
  set b : ContDiffBump z := ⟨r / 2, r, by positivity, half_lt_self hr⟩
  set ν : ℂ → ℂ := fun w => (b w : ℂ) * μ w
  have hb0 (w : ℂ) (hw : w ∉ closedBall z r) : b w = 0 :=
    b.zero_of_le_dist (not_le.1 hw).le
  have hν : ContDiff ℝ ∞ ν := contDiff_iff_contDiffAt.2 fun w => by
    by_cases hw : w ∈ V
    · exact (ofRealCLM.contDiff.comp b.contDiff).contDiffAt.mul (hμ.contDiffAt (hV.mem_nhds hw))
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds fun h => hw (hrV h)] with y hy
      simp [ν, hb0 y hy]
  have hνc : HasCompactSupport ν := HasCompactSupport.intro (isCompact_closedBall z r) fun w hw => by
    simp [ν, hb0 w hw]
  have hνk (w : ℂ) : ‖ν w‖ ≤ k := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg b.nonneg]
    exact (mul_le_mul b.le_one (hμb w) (norm_nonneg _) zero_le_one).trans_eq (one_mul k)
  obtain ⟨e, he, hes, heν⟩ := exists_smooth_normalised h₁ hν hνc hνk
  obtain ⟨E, q, E0, E1, hE⟩ := Kleinian.Teichmueller.exists_solution h₀ h₁
    hν.continuous.aestronglyMeasurable (ae_of_all _ hνk)
  have heE : e = E := Homeomorph.ext fun w => tendsto_nhds_unique tendsto_const_nhds
    (tendsto_of_coefficients h₀ h₁ (fun _ => hν.continuous) (fun _ => hνk)
      hν.continuous.aestronglyMeasurable (ae_of_all _ hνk) (ae_of_all _ fun _ => tendsto_const_nhds)
      (e := fun _ => e) (fun _ => he) (fun _ => hes) (fun _ => heν) E0 E1 hE
      (ae_of_all _ fun _ => rfl) w).1
  subst heE
  have hU : IsOpen (e '' ball z (r / 2)) := e.isOpenMap _ isOpen_ball
  have hhol := differentiableOn_symm_trans h₀ h₁ hν.continuous.aestronglyMeasurable
    (ae_of_all _ hνk) hμm (ae_of_all _ hμb) E0 E1 hE F0 F1 hF isOpen_ball (U := ball z (r / 2))
    (ae_of_all _ fun w hw => by
      simp [ν, b.one_of_mem_closedBall (ball_subset_closedBall hw)])
  set h : ℂ → ℂ := fun w => F (e.symm w)
  have hez : e z ∈ e '' ball z (r / 2) := mem_image_of_mem e (mem_ball_self (half_pos hr))
  have hFh : F = h ∘ e := funext fun w => by simp [h]
  have hd := hhol.differentiableAt (hU.mem_nhds hez)
  have hh : ContDiffAt ℝ ∞ h (e z) :=
    ((hhol.analyticAt (hU.mem_nhds hez)).contDiffAt (n := ∞)).restrict_scalars ℝ
  have h0 : deriv h (e z) ≠ 0 := deriv_ne_zero_of_injOn hU hhol
    (F.injective.comp e.symm.injective).injOn hez
  obtain ⟨c1, c2⟩ := wirtinger_comp (f := h) (g := e) (z := z) (hh.differentiableAt (by simp))
    (hes.differentiable (by simp) z)
  obtain ⟨d1, d2⟩ := wirtinger_of_differentiableAt hd
  rw [d1, d2, zero_mul, add_zero] at c1 c2
  have hbz : ν z = μ z := by
    simp [ν, b.one_of_mem_closedBall (mem_closedBall_self (half_pos hr).le)]
  rw [hFh, c1, c2, heν, hbz]
  exact ⟨hh.comp z hes.contDiffAt, mul_ne_zero h0 (he.wirtinger_ne_zero z), mul_left_comm _ _ _⟩

end MeasurableRiemann
