/-
Radial diffeomorphisms which stretch a ball by a homothety.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Stretching a ball

A radial diffeomorphism of a Euclidean space carries a small ball to a larger one by a homothety
and is the identity off a still larger ball.

## Main results

* `Manifold.exists_diffeomorph_smul`: radial maps with increasing factors are diffeomorphisms.
* `Manifold.exists_radialStretch`: the stretching.
-/

open Set Function Metric Manifold Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A radial map whose factor is positive and increases with the length is a diffeomorphism. -/
theorem exists_diffeomorph_smul {m : ℝ → ℝ} {κ : ℝ} (hκ : 0 < κ) (hm : ContDiff ℝ ∞ m)
    (hmm : Monotone m) (hmκ : ∀ t, κ ≤ m t) : ∃ S : E ≃ₘ[ℝ] E, ∀ u, S u = m (‖u‖ ^ 2) • u := by
  have hm0 (t : ℝ) : 0 < m t := hκ.trans_le (hmκ t)
  have hs : ContDiff ℝ ∞ fun u : E => m (‖u‖ ^ 2) • u :=
    (hm.comp (contDiff_norm_sq ℝ)).smul contDiff_id
  have hlt {u v : E} (h : ‖u‖ < ‖v‖) : ‖m (‖u‖ ^ 2) • u‖ < ‖m (‖v‖ ^ 2) • v‖ := by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (hm0 _).le, Real.norm_of_nonneg (hm0 _).le]
    exact mul_lt_mul' (hmm (pow_le_pow_left₀ (norm_nonneg u) h.le 2)) h (norm_nonneg u) (hm0 _)
  have hinj : Injective fun u : E => m (‖u‖ ^ 2) • u := fun u v h => by
    have h1 : ‖u‖ = ‖v‖ := (lt_trichotomy ‖u‖ ‖v‖).resolve_left (fun h' => (hlt h').ne
      (congrArg norm h)) |>.resolve_right fun h' => (hlt h').ne' (congrArg norm h)
    have h2 : m (‖u‖ ^ 2) • u = m (‖v‖ ^ 2) • v := h
    rw [h1] at h2
    exact smul_right_injective E (hm0 _).ne' h2
  have hsurj : Surjective fun u : E => m (‖u‖ ^ 2) • u := fun w => by
    have hc : Continuous fun t : ℝ => m (‖t • w‖ ^ 2) * t :=
      (hm.continuous.comp (by fun_prop)).mul continuous_id
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc (inv_pos.2 hκ).le hc.continuousOn
      (show (1 : ℝ) ∈ Icc _ _ from ⟨by simp, by
        have h1 := mul_le_mul_of_nonneg_right (hmκ (‖κ⁻¹ • w‖ ^ 2)) (inv_pos.2 hκ).le
        rwa [mul_inv_cancel₀ hκ.ne'] at h1⟩)
    exact ⟨t • w, (smul_smul _ _ _).trans ((congrArg (· • w) ht).trans (one_smul ℝ w))⟩
  have hd (u : E) : Bijective (fderiv ℝ (fun u : E => m (‖u‖ ^ 2) • u) u) := by
    have h1 := ((hm.differentiable (by simp) (‖u‖ ^ 2)).hasDerivAt.comp_hasFDerivAt u
      (hasStrictFDerivAt_norm_sq u).hasFDerivAt).smul (hasFDerivAt_id u)
    have h2 : Injective (fderiv ℝ (fun u : E => m (‖u‖ ^ 2) • u) u) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have h3 : m (‖u‖ ^ 2) • v + (deriv m (‖u‖ ^ 2) * (2 * ⟪u, v⟫)) • u = 0 := by
        rw [← hv]
        refine Eq.trans ?_ (DFunLike.congr_fun h1.fderiv v).symm
        simp
      have h4 := congrArg (fun w => ⟪w, v⟫) h3
      simp only [inner_add_left, real_inner_smul_left, inner_zero_left,
        real_inner_self_eq_norm_sq] at h4
      have h5 := hmm.deriv_nonneg (x := ‖u‖ ^ 2)
      have h6 : m (‖u‖ ^ 2) * ‖v‖ ^ 2 ≤ 0 := by nlinarith [mul_nonneg h5 (sq_nonneg ⟪u, v⟫)]
      have h7 := hm0 (‖u‖ ^ 2)
      by_contra h8
      have h9 : 0 < ‖v‖ := norm_pos_iff.2 h8
      have : 0 < m (‖u‖ ^ 2) * ‖v‖ ^ 2 := by positivity
      linarith
    exact ⟨h2, LinearMap.surjective_of_injective
      (f := (fderiv ℝ (fun u : E => m (‖u‖ ^ 2) • u) u).toLinearMap) h2⟩
  have hl : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ fun u : E => m (‖u‖ ^ 2) • u := fun u =>
    isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
      (.of_forall hs.contMDiff) (by rw [mfderiv_eq_fderiv]; exact hd u)
  exact ⟨hl.diffeomorphOfBijective ⟨hinj, hsurj⟩, fun _ => rfl⟩

/-- **A radial stretching** carries the ball of radius `ε` to that of radius `a` by a homothety,
and is the identity off the ball of radius `b`. -/
theorem exists_radialStretch {ε a b : ℝ} (hε : 0 < ε) (hεa : ε ≤ a) (hab : a < b) :
    ∃ R : E ≃ₘ[ℝ] E, (∀ v, ∃ c : ℝ, 0 < c ∧ R v = c • v) ∧ (∀ v, ‖v‖ ≤ ε → R v = (a / ε) • v) ∧
      (∀ v, b ≤ ‖v‖ → R v = v) ∧ (∀ v, ‖v‖ ≤ b → ‖R v‖ ≤ b) ∧ ∀ v, ε ≤ ‖v‖ → a ≤ ‖R v‖ := by
  have ha : 0 < a := hε.trans_le hεa
  have hκ : 0 < ε / a := div_pos hε ha
  have hκ1 : ε / a ≤ 1 := (div_le_one ha).2 hεa
  have hab2 : 0 < b ^ 2 - a ^ 2 := sub_pos.2 (pow_lt_pow_left₀ hab ha.le two_ne_zero)
  let m : ℝ → ℝ := fun t =>
    ε / a + (1 - ε / a) * Real.smoothTransition ((t - a ^ 2) / (b ^ 2 - a ^ 2))
  have hmm : Monotone m := fun s t hst => by
    have h1 := Real.smoothTransition.monotone
      (div_le_div_of_nonneg_right (sub_le_sub_right hst (a ^ 2)) hab2.le)
    exact add_le_add_right (mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hκ1)) _
  obtain ⟨S, hS⟩ := exists_diffeomorph_smul (E := E) (m := m) hκ
    (contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const _)))) hmm fun t =>
        le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 hκ1) (Real.smoothTransition.nonneg _))
  have hm0 (t : ℝ) : 0 < m t := hκ.trans_le
    (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 hκ1) (Real.smoothTransition.nonneg _)))
  have hsmall (u : E) (hu : ‖u‖ ≤ a) : S u = (ε / a) • u := by
    have h1 : (‖u‖ ^ 2 - a ^ 2) / (b ^ 2 - a ^ 2) ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.2 (pow_le_pow_left₀ (norm_nonneg u) hu 2)) hab2.le
    rw [hS]
    simp only [m, Real.smoothTransition.zero_of_nonpos h1, mul_zero, add_zero]
  have hlarge (u : E) (hu : b ≤ ‖u‖) : S u = u := by
    have h1 : 1 ≤ (‖u‖ ^ 2 - a ^ 2) / (b ^ 2 - a ^ 2) := by
      rw [le_div_iff₀ hab2]
      linarith [pow_le_pow_left₀ (ha.trans hab).le hu 2]
    rw [hS]
    simp only [m, Real.smoothTransition.one_of_one_le h1, mul_one, add_sub_cancel, one_smul]
  have hsymm {u v : E} (h : S u = v) : S.symm v = u := by rw [← h, S.symm_apply_apply]
  refine ⟨S.symm, fun v => ?_, fun v hv => hsymm ?_, fun v hv => hsymm (hlarge v hv),
    fun v hv => ?_, fun v hv => ?_⟩
  · have h1 := hS (S.symm v)
    rw [S.apply_symm_apply] at h1
    exact ⟨_, inv_pos.2 (hm0 (‖S.symm v‖ ^ 2)), by rw [eq_inv_smul_iff₀ (hm0 _).ne', ← h1]⟩
  · rw [hsmall, smul_smul, div_mul_div_cancel₀ ha.ne', div_self hε.ne', one_smul]
    rw [norm_smul, Real.norm_of_nonneg (div_pos ha hε).le, div_mul_eq_mul_div, div_le_iff₀ hε]
    exact mul_le_mul_of_nonneg_left hv ha.le
  · by_contra h
    have h1 := hlarge _ (not_le.1 h).le
    rw [S.apply_symm_apply] at h1
    rw [← h1] at h
    exact h hv
  · by_contra h
    have h1 := hsmall _ (not_le.1 h).le
    rw [S.apply_symm_apply] at h1
    rw [h1, norm_smul, Real.norm_of_nonneg hκ.le, div_mul_eq_mul_div, le_div_iff₀ ha] at hv
    exact h (le_of_mul_le_mul_left hv hε)

end Manifold
