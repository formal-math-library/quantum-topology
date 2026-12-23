import Canon.Lemmas.Checks.PathResidues
import Canon.Lemmas.Checks.Plumbing.LaurentExpansion

/-!
# The moments of a logarithmic derivative

Closed curves that enclose all singularities of a function give the same integral as a large circle.
If the function is far out the derivative of `∑ a r z ^ (-r)`, its moments are the numbers `-r a r`.

## Main results

* `QuantumGroup.QuantumAffine.ContourStep.sum_curveIntegral_eq_circleIntegral`
* `QuantumGroup.QuantumAffine.ContourStep.sum_curveIntegral_mul_pow`
-/

noncomputable section

open Filter Topology Checks.PathResidues Checks.LaurentExpansion

namespace QuantumGroup.QuantumAffine.ContourStep

variable {ι : Type*} [Fintype ι] {a : ι → ℂ} {γ : ∀ j, Path (a j) (a j)} {A B Q : Set ℂ}

/-- A large circle encloses a bounded set. -/
theorem encloses_circlePath {R : ℝ} (hQ : ∀ p ∈ Q, ‖p‖ < R) (hR : 0 < R) :
    Encloses (fun _ : Unit => circlePath 0 R) Q ∅ where
  isContour _ := isContour_circlePath 0 R
  notMem _ t := by
    rw [Set.union_empty]
    intro h
    refine (hQ _ h).ne ?_
    simp [circlePath, abs_of_pos hR]
  sum_eq p hp := by
    rw [Fintype.sum_unique, curveIntegral_circlePath]
    exact circleIntegral.integral_sub_inv_of_mem_ball (by simpa using hQ p hp)
  sum_eq_zero p hp := absurd hp (Set.notMem_empty p)

/-- **Curves round all singularities give the same integral as a large circle.** -/
theorem sum_curveIntegral_eq_circleIntegral (h : Encloses γ A B) (hQ : Q.Finite) (hQA : Q ⊆ A)
    {F : ℂ → ℂ} (hF : ∀ z ∉ Q, DifferentiableAt ℂ F z) (hF' : ∀ p ∈ Q, MeromorphicAt F p) {R : ℝ}
    (hR : 0 < R) (hQR : ∀ p ∈ Q, ‖p‖ < R) :
    ∑ j, ∫ᶜ z in γ j, form F z = ∮ z in C(0, R), F z := by
  obtain ⟨ε, h₁, h₂⟩ := ((h.eventually_finsum (F := F) hQ Set.finite_empty hQA (Set.empty_subset B)
    (fun z hz => hF z fun h => hz (.inl h)) fun p hp => hF' p (by simpa using hp)).and
      ((encloses_circlePath hQR hR).eventually_finsum (F := F) hQ Set.finite_empty subset_rfl
        subset_rfl (fun z hz => hF z fun h => hz (.inl h)) fun p hp =>
          hF' p (by simpa using hp))).exists
  rw [h₁] at h₂
  simp only [Finset.univ_unique, Finset.sum_singleton, curveIntegral_circlePath] at h₂
  exact mul_left_cancel₀ (inv_ne_zero Complex.two_pi_I_ne_zero) h₂

/-- On a circle the powers of the variable pick the coefficients of a series in the inverse. -/
theorem circleIntegral_pow_mul {G : ℂ → ℂ} {c : ℕ → ℂ} {R : ℝ} (hR : 0 < R)
    (h : ∀ z : ℂ, ‖z‖ = R → HasSum (fun r => (z ^ (r + 1))⁻¹ * c (r + 1)) (G z)) (k : ℕ) :
    ∮ z in C(0, R), z ^ k * G z = 2 * Real.pi * Complex.I * c (k + 1) := by
  have key := circleIntegral_zpow_mul_eq (f := G)
    (c := fun j => Int.casesOn j (fun _ => 0) fun r => c (r + 1)) hR (fun z hz => ?_)
    (Int.negSucc k)
  · rw [Int.neg_negSucc] at key
    simpa using key
  · refine (Function.Injective.hasSum_iff (g := Int.negSucc) (fun _ _ => Int.negSucc.inj)
      fun j hj => ?_).1 ((h z hz).congr_fun fun r => ?_)
    · cases j with
      | ofNat j => simp
      | negSucc j => exact absurd ⟨j, rfl⟩ hj
    · simp [mul_comm]

/-- **The moments of the derivative of a series in the inverse variable.** -/
theorem sum_curveIntegral_mul_pow (h : Encloses γ A B) (hQ : Q.Finite) (hQA : Q ⊆ A) {L G : ℂ → ℂ}
    (hL : ∀ z ∉ Q, DifferentiableAt ℂ L z) (hL' : ∀ p ∈ Q, MeromorphicAt L p) {R : ℝ} {c : ℕ → ℂ}
    (hG : ∀ z : ℂ, R < ‖z‖ → HasDerivAt G (L z) z ∧
      HasSum (fun r => (z ^ (r + 1))⁻¹ * c (r + 1)) (G z)) (m : ℕ) :
    (2 * Real.pi * Complex.I)⁻¹ * ∑ j, ∫ᶜ z in γ j, form (fun z => L z * z ^ m) z = -(m * c m) := by
  obtain ⟨S, hS⟩ : ∃ S : ℝ, 0 < S ∧ R < S ∧ ∀ p ∈ Q, ‖p‖ < S := by
    obtain ⟨B, hB⟩ := (hQ.image norm).bddAbove
    refine ⟨max (max 0 R) B + 1, by positivity, ?_, fun p hp => ?_⟩
    · linarith [le_max_left (max 0 R) B, le_max_right 0 R]
    · linarith [le_max_right (max 0 R) B, hB ⟨p, hp, rfl⟩]
  obtain ⟨hS0, hRS, hQS⟩ := hS
  rw [sum_curveIntegral_eq_circleIntegral (F := fun z => L z * z ^ m) h hQ hQA
    (fun z hz => (hL z hz).mul (by fun_prop))
    (fun p hp => (hL' p hp).fun_mul (analyticAt_id.fun_pow m).meromorphicAt) hS0 hQS]
  have hnorm : ∀ z ∈ Metric.sphere (0 : ℂ) S, ‖z‖ = S := fun z hz => by simpa using hz
  have hcL : ContinuousOn L (Metric.sphere 0 S) := fun z hz =>
    (hL z fun hzQ => (hQS z hzQ).ne (hnorm z hz)).continuousAt.continuousWithinAt
  have hcG : ContinuousOn G (Metric.sphere 0 S) := fun z hz =>
    (hG z (hRS.trans_eq (hnorm z hz).symm)).1.continuousAt.continuousWithinAt
  have h0 := circleIntegral.integral_eq_zero_of_hasDerivWithinAt (f := fun z => z ^ m * G z)
    (f' := fun z => (m * z ^ (m - 1)) * G z + L z * z ^ m) (c := 0) hS0.le fun z hz => by
      have := ((hasDerivAt_pow m z).fun_mul
        (hG z (hRS.trans_eq (hnorm z hz).symm)).1).hasDerivWithinAt (s := Metric.sphere 0 S)
      simpa [mul_comm (L z)] using this
  have hint1 : CircleIntegrable (fun z => (m * z ^ (m - 1)) * G z) 0 S :=
    ContinuousOn.circleIntegrable hS0.le ((by fun_prop : Continuous fun z : ℂ =>
      (m : ℂ) * z ^ (m - 1)).continuousOn.mul hcG)
  have hint2 : CircleIntegrable (fun z => L z * z ^ m) 0 S :=
    ContinuousOn.circleIntegrable hS0.le (hcL.mul (by fun_prop))
  rw [circleIntegral.integral_add hint1 hint2] at h0
  rw [eq_neg_of_add_eq_zero_right h0]
  rcases m with _ | k
  · simp [circleIntegral]
  · simp only [mul_assoc, circleIntegral.integral_const_mul, Nat.add_sub_cancel]
    rw [circleIntegral_pow_mul hS0 fun z hz => (hG z (hRS.trans_eq hz.symm)).2]
    have := Complex.two_pi_I_ne_zero
    field_simp

end QuantumGroup.QuantumAffine.ContourStep
