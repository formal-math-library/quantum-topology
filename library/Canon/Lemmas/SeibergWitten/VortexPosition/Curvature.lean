/-
The curvature of sections near the pullback of a vortex.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.NearlyPositive
import Canon.Lemmas.EmbeddedContact.ThickCurve.SectionForm
import Canon.Lemmas.SeibergWitten.VortexPosition.Basic

/-!
# The curvature near the pullback of a vortex

The curvature of a section that is near the pullback of a vortex on `ℂ` is up to the sign a closed
two-form that is nearly positive and decays away from `ℂ × {0}`. Its components with a horizontal
vector are bounded by its value on the horizontal planes.

## Main results

* `SeibergWitten.VortexPosition.exists_twoForm`: the closed two-form.
* `SeibergWitten.VortexPosition.IsNearPullback.isNearlyPositive`: it is nearly positive.
* `SeibergWitten.VortexPosition.IsNearPullback.curvature_bounds`: its size.
* `SeibergWitten.VortexPosition.IsNearPullback.abs_add_abs_le`: components with horizontal vectors.
-/

open Complex EmbeddedContact Metric
open scoped ContDiff

noncomputable section

namespace SeibergWitten.VortexPosition

/-- The curvature as a closed two-form. -/
theorem exists_twoForm {U : Set (ℂ × ℂ)} (hU : IsOpen U) {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ}
    (hA : ContDiffOn ℝ ∞ A U) : ∃ τ : ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ, ContDiffOn ℝ ∞ τ U ∧
      (∀ p ∈ U, extDeriv τ p = 0) ∧
        ∀ p ∈ U, ∀ x y, τ p ![x, y] = -connectionCurvature A p x y := by
  have h0 : ContDiffOn ℝ ∞ (fun _ : ℂ × ℂ => (0 : ℂ)) U := contDiffOn_const
  refine ⟨fun p => (2 * Real.pi) • windingForm (fun _ => 0) A p,
    (contDiffOn_windingForm hU h0 hA).const_smul _, fun p hp => ?_, fun p hp x y => ?_⟩
  · exact (extDeriv_smul _ _).trans (by rw [extDeriv_windingForm hU h0 hA hp, smul_zero])
  · have h1 := two_pi_mul_windingForm hU h0 hA hp x y
    rw [Real.smoothTransition.zero_of_nonpos (by simp)] at h1
    simpa [covariantDeriv] using h1

/-- The curvature is smooth. -/
theorem contDiffOn_connectionCurvature {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} (hA : ContDiffOn ℝ ∞ A U) (x y : ℂ × ℂ) :
    ContDiffOn ℝ ∞ (fun p => connectionCurvature A p x y) U := by
  have h1 := hA.fderiv_of_isOpen (m := ∞) hU (by simp)
  exact ((h1.clm_apply contDiffOn_const).clm_apply contDiffOn_const).sub
    ((h1.clm_apply contDiffOn_const).clm_apply contDiffOn_const)

section Pullback

variable {κ K δ R : ℝ} {w : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {p : ℂ × ℂ}

/-- The curvature is nearly negative and nearly of type `(1, 1)`. -/
theorem IsNearPullback.isNearlyPositive (h : IsNearPullback κ K δ R w A) (hp : p ∈ ball 0 R)
    {T : (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ} (hT : ∀ x y, T ![x, y] = -connectionCurvature A p x y) :
    IsNearlyPositive T δ where
  abs_sub_le x y := by
    rw [hT, hT, ← neg_sub', abs_neg]
    exact h.abs_curvature_sub_le p hp x y
  neg_le x := by
    rw [hT]
    exact neg_le_neg (h.curvature_le p hp x)

/-- The curvature decays away from `ℂ × {0}`. -/
theorem IsNearPullback.curvature_bounds (h : IsNearPullback κ K δ R w A) (hκ : 0 ≤ κ) (hK : 0 ≤ K)
    (hp : p ∈ ball 0 R) {T : (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ}
    (hT : ∀ x y, T ![x, y] = -connectionCurvature A p x y) :
    |T ![(1, 0), (I, 0)]| ≤ κ * K * Real.exp (-(‖p.2‖ / K)) + (κ + 3) * δ ∧
      T ![(0, 1), (0, I)] + δ ≤ κ * K * Real.exp (-(‖p.2‖ / K)) + (κ + 3) * δ := by
  have h1 := h.isNearlyPositive hp hT
  have h2 := h1.horizontal_nonneg
  have h3 := h1.vertical_nonneg
  have h4 := (abs_le.1 (h.abs_trace_le p hp)).1
  have h5 := mul_le_mul_of_nonneg_left (h.one_sub_le p hp) hκ
  have h6 := hT (1, 0) (I, 0)
  have h7 := hT (0, 1) (0, I)
  have h8 := h1.nonneg
  have h9 : 0 ≤ κ * K * Real.exp (-(‖p.2‖ / K)) := by positivity
  have h10 : 0 ≤ κ * δ := mul_nonneg hκ h8
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith⟩

/-- All components with a horizontal vector are bounded by the horizontal part. -/
theorem IsNearPullback.abs_add_abs_le (h : IsNearPullback κ K δ R w A) (hκ : 0 ≤ κ) (hK : 0 ≤ K)
    (hp : p ∈ ball 0 R) {l : ℝ} (hl : 0 < l) (x : ℂ × ℂ) :
    |connectionCurvature A p (1, 0) x| + |connectionCurvature A p (I, 0) x| ≤
      ‖x‖ * ((2 + 4 * l) * (δ - connectionCurvature A p (1, 0) (I, 0)) +
        (4 * l⁻¹ * (κ * K + (κ + 3) * δ) + 8 * δ)) := by
  obtain ⟨τ, -, -, hτ⟩ := exists_twoForm isOpen_ball h.contDiffOn_form
  have hT := hτ p hp
  set T := τ p
  have h1 := h.isNearlyPositive hp hT
  have h2 := h1.horizontal_nonneg
  have h3 := h1.abs_mixed_le (.inl rfl) hl
  have h4 := h1.abs_mixed_le (.inr rfl) hl
  have h5 : T ![(0, 1), (0, I)] + δ ≤ κ * K + (κ + 3) * δ := by
    refine (h.curvature_bounds hκ hK hp hT).2.trans (add_le_add_left ?_ _)
    exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 (by
      rw [neg_nonpos]
      positivity))
  have h6 := h1.abs_sub_le (1, 0) (0, I)
  have h7 := h1.abs_sub_le (I, 0) (0, I)
  have hx : x = x.1.re • (1, 0) + x.1.im • (I, 0) + (x.2.re • (0, 1) + x.2.im • (0, I)) := by
    ext <;> simp
  have e1 : T ![(1, 0), x] = x.1.im * T ![(1, 0), (I, 0)] + (x.2.re * T ![(1, 0), (0, 1)] +
      x.2.im * T ![(1, 0), (0, I)]) := by
    conv_lhs => rw [hx]
    simp only [← twoForm_apply, map_add, map_smul, smul_eq_mul, twoForm_self, mul_zero, zero_add]
  have e2 : T ![(I, 0), x] = -x.1.re * T ![(1, 0), (I, 0)] + (x.2.re * T ![(I, 0), (0, 1)] +
      x.2.im * T ![(I, 0), (0, I)]) := by
    conv_lhs => rw [hx]
    simp only [← twoForm_apply, map_add, map_smul, smul_eq_mul, twoForm_self, mul_zero, add_zero,
      twoForm_swap T (1, 0) (I, 0), mul_neg, neg_mul]
  have e3 : |T ![(1, 0), (0, I)]| ≤ |T ![(I, 0), (0, 1)]| + δ := by
    rw [show I • ((1, 0) : ℂ × ℂ) = (I, 0) by simp, show I • ((0, I) : ℂ × ℂ) = -(0, 1) by simp,
      ← twoForm_apply, map_neg, twoForm_apply, ← neg_add', abs_neg] at h6
    have := abs_sub_abs_le_abs_sub (T ![(1, 0), (0, I)]) (-T ![(I, 0), (0, 1)])
    rw [abs_neg, sub_neg_eq_add, add_comm (T ![(1, 0), (0, I)])] at this
    simp at h6
    linarith
  have e4 : |T ![(I, 0), (0, I)]| ≤ |T ![(1, 0), (0, 1)]| + δ := by
    rw [show I • ((I, 0) : ℂ × ℂ) = -(1, 0) by simp, show I • ((0, I) : ℂ × ℂ) = -(0, 1) by simp,
      ← twoForm_apply, map_neg, map_neg, LinearMap.neg_apply, neg_neg, twoForm_apply,
      abs_sub_comm] at h7
    have := abs_sub_abs_le_abs_sub (T ![(I, 0), (0, I)]) (T ![(1, 0), (0, 1)])
    simp at h7
    linarith
  have h8 : |T ![(1, 0), (I, 0)]| ≤ T ![(1, 0), (I, 0)] + δ + δ :=
    abs_le.2 ⟨by linarith [h1.nonneg], by linarith [h1.nonneg]⟩
  have h9 : l⁻¹ * (T ![(0, 1), (0, I)] + δ) ≤ l⁻¹ * (κ * K + (κ + 3) * δ) := by gcongr
  have b1 : |x.1.re| ≤ ‖x‖ := (abs_re_le_norm _).trans (norm_fst_le x)
  have b2 : |x.1.im| ≤ ‖x‖ := (abs_im_le_norm _).trans (norm_fst_le x)
  have b3 : |x.2.re| ≤ ‖x‖ := (abs_re_le_norm _).trans (norm_snd_le x)
  have b4 : |x.2.im| ≤ ‖x‖ := (abs_im_le_norm _).trans (norm_snd_le x)
  have c1 : |T ![(1, 0), x]| ≤ ‖x‖ * (|T ![(1, 0), (I, 0)]| + (|T ![(1, 0), (0, 1)]| +
      |T ![(1, 0), (0, I)]|)) := by
    rw [e1, mul_add, mul_add]
    refine (abs_add_le _ _).trans (add_le_add ?_ ((abs_add_le _ _).trans (add_le_add ?_ ?_))) <;>
    · rw [abs_mul]
      gcongr
  have c2 : |T ![(I, 0), x]| ≤ ‖x‖ * (|T ![(1, 0), (I, 0)]| + (|T ![(I, 0), (0, 1)]| +
      |T ![(I, 0), (0, I)]|)) := by
    rw [e2, mul_add, mul_add]
    refine (abs_add_le _ _).trans (add_le_add ?_ ((abs_add_le _ _).trans (add_le_add ?_ ?_))) <;>
    · rw [abs_mul]
      gcongr
      try rwa [abs_neg]
  rw [← abs_neg, ← hT, ← abs_neg (connectionCurvature A p (I, 0) x), ← hT]
  have h10 : δ - connectionCurvature A p (1, 0) (I, 0) = T ![(1, 0), (I, 0)] + δ := by
    rw [hT]
    ring
  rw [h10]
  refine (add_le_add c1 c2).trans ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg x)
  linarith

end Pullback

end SeibergWitten.VortexPosition
