/-
The complex line bundle of spinors of a given type has unit sections along discs.
-/
import Canon.Lemmas.SeibergWitten.LargeField.VacuumCurvature

/-!
# Unit sections along discs

For unit vectors `v` and `n` the spinors `φ` with `v φ = φ n` are a complex line. If `v` and `n`
depend smoothly on a point of a disc, these lines have a smooth unit section: turn `v` and `n` in
small steps to constant vectors.

## Main result

* `SeibergWitten.LargeField.exists_section_of_disc`
-/

open scoped ContDiff Quaternion RealInnerProductSpace
open Set Metric FurtherProofs.MonopoleKnot

noncomputable section

namespace SeibergWitten.LargeField

/-- The part `α` of a spinor for nearby vectors does not vanish. -/
theorem alphaPart_ne_zero_of_near {v v' n n' : Fin 3 → ℝ} (hv1 : v ⬝ᵥ v = 1) (hn1 : n ⬝ᵥ n = 1)
    (hn1' : n' ⬝ᵥ n' = 1) {φ : ℍ[ℝ]} (hφ : ‖φ‖ = 1) (h : imQ v * φ = φ * imQ n)
    (hv : ‖imQ v' - imQ v‖ < 1) (hn : ‖imQ n' - imQ n‖ < 1) : alphaPart v' n' φ ≠ 0 := by
  intro h0
  have h1 : imQ v * φ * imQ n = -φ := by
    rw [h, mul_assoc, imQ_mul_self_of_dotProduct_self hn1, mul_neg_one]
  have h2 : φ - imQ v' * φ * imQ n' = 0 := by
    rwa [alphaPart, smul_eq_zero_iff_right (by norm_num)] at h0
  have h3 : φ + φ = (imQ v' - imQ v) * φ * imQ n' + imQ v * φ * (imQ n' - imQ n) := by
    rw [sub_mul, sub_mul, mul_sub, h1, ← sub_eq_zero.1 h2]
    abel
  have h4 : ‖φ + φ‖ = 2 := by rw [← two_smul ℝ, norm_smul, hφ]; norm_num
  rw [h3] at h4
  have h5 := norm_add_le ((imQ v' - imQ v) * φ * imQ n') (imQ v * φ * (imQ n' - imQ n))
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_imQ hn1', norm_imQ hv1, hφ] at h5
  linarith

/-- **Unit sections along discs.** -/
theorem exists_section_of_disc {v n : ℂ → Fin 3 → ℝ} (hv : ContDiff ℝ ∞ v) (hn : ContDiff ℝ ∞ n)
    (hv1 : ∀ z, v z ⬝ᵥ v z = 1) (hn1 : ∀ z, n z ⬝ᵥ n z = 1) (R : ℝ) :
    ∃ q : ℂ → ℍ[ℝ], ContDiffOn ℝ ∞ q (ball 0 R) ∧
      ∀ z ∈ ball 0 R, ‖q z‖ = 1 ∧ imQ (v z) * q z = q z * imQ (n z) := by
  -- sections for the vectors at the points `s • z`
  let P (s : ℝ) : Prop := ∃ q : ℂ → ℍ[ℝ], ContDiffOn ℝ ∞ q (ball 0 R) ∧
    ∀ z ∈ ball 0 R, ‖q z‖ = 1 ∧ imQ (v (s • z)) * q z = q z * imQ (n (s • z))
  have h0 : P 0 := by
    obtain ⟨q, hq⟩ := exists_alphaPart_ne_zero (v 0) (n 0)
    refine ⟨fun _ => ‖alphaPart (v 0) (n 0) q‖⁻¹ • alphaPart (v 0) (n 0) q, contDiffOn_const,
      fun z _ => ⟨norm_smul_inv_norm hq, ?_⟩⟩
    rw [zero_smul, mul_smul_comm, smul_mul_assoc, imQ_mul_alphaPart (hv1 0) (hn1 0)]
  obtain ⟨δ, hδ, hu⟩ : ∃ δ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, |s' - s| < δ →
      ∀ z ∈ ball (0 : ℂ) R, ‖imQ (v (s' • z)) - imQ (v (s • z))‖ < 1 ∧
        ‖imQ (n (s' • z)) - imQ (n (s • z))‖ < 1 := by
    have hF : Continuous fun x : ℝ × ℂ => (imQ (v (x.1 • x.2)), imQ (n (x.1 • x.2))) :=
      ((imQCLM.continuous.comp hv.continuous).comp continuous_smul).prodMk
        ((imQCLM.continuous.comp hn.continuous).comp continuous_smul)
    obtain ⟨δ, hδ, h⟩ := uniformContinuousOn_iff.1 ((isCompact_Icc.prod
      (isCompact_closedBall (0 : ℂ) R)).uniformContinuousOn_of_continuous hF.continuousOn) 1 one_pos
    refine ⟨δ, hδ, fun s hs s' hs' hss z hz => ?_⟩
    have h2 := h (s', z) ⟨hs', ball_subset_closedBall hz⟩ (s, z) ⟨hs, ball_subset_closedBall hz⟩
      (by simpa [Prod.dist_eq, Real.dist_eq, hδ] using hss)
    rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm] at h2
    exact h2
  have h1 (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (s' : ℝ) (hs' : s' ∈ Icc (0 : ℝ) 1)
      (hss : |s' - s| < δ) : P s → P s' := by
    rintro ⟨q, hq, hq1⟩
    have h2 (z : ℂ) (hz : z ∈ ball 0 R) : alphaPart (v (s' • z)) (n (s' • z)) (q z) ≠ 0 :=
      alphaPart_ne_zero_of_near (hv1 _) (hn1 _) (hn1 _) (hq1 z hz).1 (hq1 z hz).2
        (hu s hs s' hs' hss z hz).1 (hu s hs s' hs' hss z hz).2
    have h3 : ContDiffOn ℝ ∞ (fun z => alphaPart (v (s' • z)) (n (s' • z)) (q z)) (ball 0 R) := by
      have h4 : ContDiff ℝ ∞ fun z : ℂ => imQ (v (s' • z)) :=
        imQCLM.contDiff.comp (hv.comp (contDiff_const_smul s'))
      have h5 : ContDiff ℝ ∞ fun z : ℂ => imQ (n (s' • z)) :=
        imQCLM.contDiff.comp (hn.comp (contDiff_const_smul s'))
      unfold alphaPart
      exact (hq.sub ((h4.contDiffOn.mul hq).mul h5.contDiffOn)).const_smul (1 / 2 : ℝ)
    have h6 := (h3.norm ℝ h2).inv fun z hz => norm_ne_zero_iff.2 (h2 z hz)
    refine ⟨fun z => ‖alphaPart (v (s' • z)) (n (s' • z)) (q z)‖⁻¹ •
      alphaPart (v (s' • z)) (n (s' • z)) (q z), h6.smul h3,
      fun z hz => ⟨norm_smul_inv_norm (h2 z hz), ?_⟩⟩
    rw [mul_smul_comm, smul_mul_assoc, imQ_mul_alphaPart (hv1 _) (hn1 _)]
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  have h2 (k : ℕ) (hk : k ≤ N + 1) : P (k / (N + 1 : ℝ)) := by
    induction k with
    | zero => simpa using h0
    | succ k ih =>
      have h3 (j : ℕ) (hj : j ≤ N + 1) : (j / (N + 1 : ℝ)) ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one (by positivity)).2 (by exact_mod_cast hj)⟩
      refine h1 _ (h3 k (by omega)) _ (h3 (k + 1) hk) ?_ (ih (by omega))
      rw [← sub_div, Nat.cast_add_one, add_sub_cancel_left, abs_of_pos (by positivity)]
      exact hN
  have h3 := h2 (N + 1) le_rfl
  rw [Nat.cast_add_one, div_self (by positivity)] at h3
  simpa only [P, one_smul] using h3

end SeibergWitten.LargeField
