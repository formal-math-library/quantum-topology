/-
The decay of homogeneous solutions at the edge.
-/
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Estimates.Angular
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Estimates.Decay
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Estimates.Edge

/-!
# Homogeneous solutions at the edge

A smooth homogeneous solution on the half space that is square integrable near the edge away from
the origin is `O(√y)` at the edge.

## Main results

* `KapustinWitten.KnotEstimate.System.exists_edge_bound`: the bound.
-/

open Set MeasureTheory
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KapustinWitten.KnotEstimate.System

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (S : System F)

/-- The system on three coordinates is the system read on themselves. -/
theorem opThree_eq_spaceOp (u : (Fin 3 → ℝ) → F) (x : Fin 3 → ℝ) :
    S.opThree u x = S.spaceOp (ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) (Pi.single 2 1)
      (fun j : Fin 2 => Pi.single j.castSucc 1) Fin.succ u x := by
  simp [opThree, spaceOp, spatial, Fin.sum_univ_three, Fin.sum_univ_two]
  abel

/-- **Decay at the edge.** -/
theorem exists_edge_bound [FiniteDimensional ℝ F] {u : (Fin 3 → ℝ) → F} {d : ℝ}
    (hu : ContDiffOn ℝ ∞ u upperThree)
    (hhomu : ∀ c : ℝ, 0 < c → ∀ x ∈ upperThree, u (c • x) = c ^ d • u x)
    (heq : ∀ x ∈ upperThree, S.opThree u x = 0)
    (hk : ∀ K, IsCompact K → (0 : Fin 3 → ℝ) ∉ K →
      IntegrableOn (fun x => ‖u x‖ ^ 2) (K ∩ upperThree)) :
    ∃ δ > 0, ∃ C, ∀ x ∈ upperThree, x 0 ^ 2 + x 1 ^ 2 = 1 → x 2 < δ →
      ‖u x‖ ≤ C * Real.sqrt (x 2) := by
  set W : Set (Fin 3 → ℝ) := {y | 0 < y 0 ^ 2 + y 1 ^ 2}
  have hW : IsOpen W := isOpen_lt continuous_const
    (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2))
  have hiu : ∀ K, IsCompact K → K ⊆ W → IntegrableOn (fun y => ‖u y‖ ^ 2)
      (K ∩ {y | 0 < height (ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) y}) := fun K hK hKW =>
    hk K hK fun h => by simpa [W] using hKW h
  have hlocal : ∀ x₀ : Fin 3 → ℝ, x₀ 2 = 0 → x₀ 0 ^ 2 + x₀ 1 ^ 2 = 1 →
      ∃ V, IsOpen V ∧ x₀ ∈ V ∧ ∃ C, ∀ y ∈ V, 0 < y 2 → ‖u y‖ ≤ C * Real.sqrt (y 2) := by
    intro x₀ h0 h1
    have hr : 0 < x₀ 0 ^ 2 + x₀ 1 ^ 2 := by rw [h1]; exact one_pos
    obtain ⟨O, v, hO, hxO, -, hn, hv, i1, i2, i34⟩ := S.exists_edge_solution (μ := volume)
      (π := ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) (e := Pi.single 2 1)
      (v := fun j : Fin 2 => Pi.single j.castSucc 1) (σ := Fin.succ) (Fin.succ_injective _) rfl
      (fun j => by fin_cases j <;> simp) hW (show x₀ ∈ W from hr) h0 hr
      (hu.mono fun y hy => hy.2) (fun y _ hy => (S.opThree_eq_spaceOp u y).symm.trans (heq y hy))
      hiu
    have i1' : IntegrableOn (fun y => (y 2 ^ 2)⁻¹ * ‖v y‖ ^ 2) (O ∩ {y | 0 < y 2}) := by
      refine i1.congr_fun (fun y hy => ?_)
        (hO.inter (isOpen_lt continuous_const (continuous_apply 2))).measurableSet
      simp [hn y hy.1]
    by_cases hne : x₀ 0 = 0
    · have hne' : x₀ 1 ≠ 0 := fun h => by simp [hne, h] at h1
      exact exists_sqrt_bound (a := 1) (fun k hk y hy => hhomu k hk y hy) hO hxO h0 rfl hne' hv hn
        i1' i2 (i34 0).1 (i34 0).2
    · exact exists_sqrt_bound (a := 0) (fun k hk y hy => hhomu k hk y hy) hO hxO h0 rfl hne hv hn
        i1' i2 (i34 1).1 (i34 1).2
  set circle : Set (Fin 3 → ℝ) := {y | y 2 = 0 ∧ y 0 ^ 2 + y 1 ^ 2 = 1}
  have hcirc : IsCompact circle := by
    refine (isCompact_Icc (a := (-1 : Fin 3 → ℝ)) (b := 1)).of_isClosed_subset
      ((isClosed_eq (continuous_apply 2) continuous_const).inter (isClosed_eq
        (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)) continuous_const))
      fun y hy => ?_
    obtain ⟨hy2, hy1⟩ := hy
    have a0 := abs_le.1 (abs_le_of_sq_le_sq (a := y 0) (b := 1) (by nlinarith) zero_le_one)
    have a1 := abs_le.1 (abs_le_of_sq_le_sq (a := y 1) (b := 1) (by nlinarith) zero_le_one)
    refine ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i <;>
      simp [hy2, a0.1, a0.2, a1.1, a1.2]
  obtain ⟨δ, hδ, C, hC⟩ : ∃ δ > (0 : ℝ), ∃ C, ∀ y ∈ upperThree, y 2 < δ →
      Function.update y 2 0 ∈ circle → ‖u y‖ ≤ C * Real.sqrt (y 2) := by
    refine hcirc.induction_on (p := fun I => ∃ δ > (0 : ℝ), ∃ C, ∀ y ∈ upperThree, y 2 < δ →
      Function.update y 2 0 ∈ I → ‖u y‖ ≤ C * Real.sqrt (y 2))
      ⟨1, one_pos, 0, fun y _ _ h => (notMem_empty _ h).elim⟩ ?_ ?_ ?_
    · rintro I J hIJ ⟨δ, hδ, C, h⟩
      exact ⟨δ, hδ, C, fun y hy hlt hI => h y hy hlt (hIJ hI)⟩
    · rintro I J ⟨δ, hδ, C, h⟩ ⟨δ', hδ', C', h'⟩
      refine ⟨min δ δ', lt_min hδ hδ', max C C', fun y hy hlt hIJ => ?_⟩
      have hs := Real.sqrt_nonneg (y 2)
      rcases hIJ with hI | hJ
      · exact (h y hy (hlt.trans_le (min_le_left _ _)) hI).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hs)
      · exact (h' y hy (hlt.trans_le (min_le_right _ _)) hJ).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hs)
    · rintro x₀ ⟨h0, h1⟩
      obtain ⟨V, hV, hxV, C, hC⟩ := hlocal x₀ h0 h1
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hV x₀ hxV
      refine ⟨Metric.ball x₀ (r / 2), mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ (by
        positivity)), r / 2, by positivity, C, fun y hy hlt hI => hC y (hball ?_) hy⟩
      rw [Metric.mem_ball, dist_pi_lt_iff hr]
      rw [Metric.mem_ball, dist_pi_lt_iff (by positivity)] at hI
      intro i
      have := hI i
      by_cases hi : i = 2
      · subst hi
        rw [Real.dist_eq, h0, sub_zero, abs_of_pos (show 0 < y 2 from hy)]
        linarith
      · rw [Function.update_of_ne hi] at this
        linarith
  exact ⟨δ, hδ, C, fun y hy hr hlt => hC y hy hlt ⟨by simp, by simpa using hr⟩⟩

end KapustinWitten.KnotEstimate.System

end
