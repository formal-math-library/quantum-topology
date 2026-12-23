/-
Operators with dense image stay so under bounded changes which keep a lower bound.
-/
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Dense images

Let `A` and `B` be linear maps from a space of test functions to a Hilbert space, `A` with dense
image and `B` bounded and not positive, such that `A + B` is bounded below.  Then the image of
`A + B` is dense.

## Main results

* `MonopoleFloer.eq_zero_of_forall_inner_add_eq_zero`: the theorem.
-/

open scoped RealInnerProductSpace
open Set

namespace MonopoleFloer

variable {D H : Type*} [AddCommGroup D] [Module ℝ D] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] {ι A B : D →ₗ[ℝ] H} {μ C : ℝ}

/-- **Dense images** are kept by bounded changes which are not positive and leave a lower bound. -/
theorem eq_zero_of_forall_inner_add_eq_zero (hμ : 0 < μ) (hC : 0 ≤ C)
    (hB : ∀ F, ‖B F‖ ≤ C * ‖ι F‖) (hB0 : ∀ F, ⟪ι F, B F⟫ ≤ 0)
    (hAB : ∀ F, μ * ‖ι F‖ ^ 2 ≤ ⟪ι F, A F + B F⟫) (hA : ∀ z, (∀ F, ⟪z, A F⟫ = 0) → z = 0) {z : H}
    (hz : ∀ F, ⟪z, A F + B F⟫ = 0) : z = 0 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (C / μ)
  have hN0 : (0 : ℝ) < N := (div_nonneg hC hμ.le).trans_lt hN
  suffices h : ∀ n : ℕ, n ≤ N → ∀ z, (∀ F, ⟪z, A F + ((n : ℝ) / N) • B F⟫ = 0) → z = 0 from
    h N le_rfl z fun F => by rw [div_self hN0.ne', one_smul, hz]
  intro n
  induction n with
  | zero => exact fun _ z hz => hA z fun F => by simpa using hz F
  | succ n ih =>
    intro hn z hz
    set T : D →ₗ[ℝ] H := A + ((n : ℝ) / N) • B
    have hT : T.range.topologicalClosure = ⊤ := by
      refine Submodule.topologicalClosure_eq_top_iff.2 ((Submodule.eq_bot_iff _).2 fun z hz => ?_)
      refine ih (by lia) z fun F => ?_
      rw [real_inner_comm]
      exact hz _ ⟨F, rfl⟩
    have hlow (F : D) : μ * ‖ι F‖ ≤ ‖T F‖ := by
      rcases (norm_nonneg (ι F)).eq_or_lt with h | h
      · rw [← h, mul_zero]
        exact norm_nonneg _
      · refine le_of_mul_le_mul_left ?_ h
        refine (le_of_eq (by ring)).trans ((hAB F).trans (le_trans ?_ (real_inner_le_norm _ (T F))))
        have h1 : (n : ℝ) / N ≤ 1 := by
          rw [div_le_one hN0]
          exact_mod_cast (Nat.le_succ n).trans hn
        simp only [T, LinearMap.add_apply, LinearMap.smul_apply, inner_add_right, inner_smul_right]
        nlinarith [hB0 F]
    by_contra h0
    have hz0 : 0 < ‖z‖ := norm_pos_iff.2 h0
    set θ := C / μ / N
    have hθ : θ < 1 := (div_lt_one hN0).2 hN
    have hθ0 : 0 ≤ θ := by positivity
    have h1 : z ∈ closure (T.range : Set H) := by
      rw [← Submodule.topologicalClosure_coe, hT]
      trivial
    obtain ⟨_, ⟨F, rfl⟩, hF⟩ := Metric.mem_closure_iff.1 h1 ((1 - θ) * ‖z‖ / 4)
      (by have := sub_pos.2 hθ; positivity)
    set ε := (1 - θ) * ‖z‖ / 4
    rw [dist_eq_norm] at hF
    have h2 : ⟪z, T F⟫ = -(1 / N * ⟪z, B F⟫) := by
      have h3 := hz F
      have h4 : A F + (((n + 1 : ℕ) : ℝ) / N) • B F = T F + (1 / N : ℝ) • B F := by
        simp only [T, LinearMap.add_apply, LinearMap.smul_apply]
        push_cast
        module
      rw [h4, inner_add_right, inner_smul_right] at h3
      linarith
    have h3 : ‖z‖ ^ 2 = ⟪z, z - T F⟫ + ⟪z, T F⟫ := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq]
      ring
    have h4 : ‖T F‖ ≤ ‖z‖ + ε := by
      have h5 := norm_sub_le z (z - T F)
      rw [sub_sub_cancel] at h5
      linarith
    have h5 : 1 / N * ‖B F‖ ≤ θ * (‖z‖ + ε) := by
      have h6 : ‖ι F‖ ≤ ‖T F‖ / μ := (le_div_iff₀' hμ).2 (hlow F)
      calc 1 / N * ‖B F‖ ≤ 1 / N * (C * ((‖z‖ + ε) / μ)) := by
            gcongr
            exact (hB F).trans (by gcongr; exact h6.trans (by gcongr))
        _ = θ * (‖z‖ + ε) := by
            simp only [θ]
            ring
    have h6 : ‖z‖ * ‖z‖ ≤ ‖z‖ * (ε + θ * (‖z‖ + ε)) := by
      rw [← sq, h3, h2, mul_add]
      refine add_le_add ((real_inner_le_norm _ _).trans (by gcongr)) ?_
      rw [← mul_neg, ← inner_neg_right]
      refine (mul_le_mul_of_nonneg_left (real_inner_le_norm z (-B F)) (by positivity)).trans ?_
      rw [norm_neg, mul_left_comm]
      gcongr
    have h7 : ε * 4 = (1 - θ) * ‖z‖ := div_mul_cancel₀ _ (by norm_num)
    nlinarith [le_of_mul_le_mul_left h6 hz0, mul_pos (sub_pos.2 hθ) hz0]

end MonopoleFloer
