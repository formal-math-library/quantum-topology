/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Topology.InvarianceOfDomainPlane
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Polar shears of the plane

A *polar shear* turns every point `z` of the plane about the origin by an angle `Θ z` that
depends on the point: `z ↦ z * exp (i Θ z)`.  If on every circle about the origin the angle
changes more slowly than the direction of the point, the shear is a homeomorphism of the plane
that preserves the circles about the origin.

## Main results

* `Complex.exists_homeomorph_of_injective_of_norm_eq`: a continuous injective self-map of the
  plane that preserves the norm is a homeomorphism.
* `Complex.exists_homeomorph_polarShear`: a polar shear whose angle has on every circle about the
  origin a Lipschitz constant less than one with respect to the direction is a homeomorphism.
* `Complex.continuous_polarShear`: the polar shears with the angles `t * Θ` depend continuously
  on `t` and on the point.
-/

open Set Metric Topology

namespace Complex

/-- A continuous injective self-map of the plane that preserves the norm is a homeomorphism:
it is open by invariance of domain, and its range is closed because it is proper. -/
theorem exists_homeomorph_of_injective_of_norm_eq {T : ℂ → ℂ} (hc : Continuous T)
    (hinj : Function.Injective T) (hnorm : ∀ z, ‖T z‖ = ‖z‖) : ∃ Φ : ℂ ≃ₜ ℂ, ⇑Φ = T := by
  have hopen : IsOpenMap T := fun U hU =>
    isOpen_image_of_continuousOn_of_injOn hU hc.continuousOn hinj.injOn
  have hclosed : IsClosed (range T) := by
    refine isClosed_of_closure_subset fun w hw => ?_
    have hK : IsClosed (T '' closedBall 0 (‖w‖ + 1)) :=
      ((isCompact_closedBall (0 : ℂ) (‖w‖ + 1)).image hc).isClosed
    have hsub : range T ∩ ball w 1 ⊆ T '' closedBall 0 (‖w‖ + 1) := by
      rintro _ ⟨⟨z, rfl⟩, hz⟩
      refine ⟨z, mem_closedBall_zero_iff.2 ?_, rfl⟩
      have h1 : ‖T z‖ ≤ ‖w‖ + ‖T z - w‖ := by
        have := norm_add_le w (T z - w)
        simpa using this
      have h2 : ‖T z - w‖ < 1 := by rwa [mem_ball, dist_eq_norm] at hz
      rw [← hnorm z]
      linarith
    have hw' : w ∈ closure (range T ∩ ball w 1) := by
      rw [mem_closure_iff_nhds] at hw ⊢
      intro U hU
      obtain ⟨x, hx⟩ := hw (U ∩ ball w 1) (Filter.inter_mem hU (ball_mem_nhds w one_pos))
      exact ⟨x, hx.1.1, hx.2, hx.1.2⟩
    exact image_subset_range _ _ (hK.closure_subset_iff.2 hsub hw')
  have hsurj : Function.Surjective T := by
    rw [← range_eq_univ]
    exact IsClopen.eq_univ ⟨hclosed, hopen.isOpen_range⟩ (range_nonempty T)
  exact ⟨(Equiv.ofBijective T ⟨hinj, hsurj⟩).toHomeomorphOfContinuousOpen hc hopen, rfl⟩

variable {Θ : ℂ → ℝ} {κ : ℝ}

/-- A polar shear preserves the norm. -/
theorem norm_mul_exp_I_mul (z : ℂ) (θ : ℝ) : ‖z * exp (I * θ)‖ = ‖z‖ := by
  rw [norm_mul, mul_comm I, norm_exp_ofReal_mul_I, mul_one]

/-- The polar shears with the angles `t * Θ` depend continuously on `t` and on the point, if
`Θ` is continuous off the origin. -/
theorem continuous_polarShear (hΘ : ContinuousOn Θ {0}ᶜ) :
    Continuous fun q : ℝ × ℂ => q.2 * exp (I * ((q.1 * Θ q.2 : ℝ) : ℂ)) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t, z⟩
  by_cases hz : z = 0
  · subst hz
    have h0 : (fun q : ℝ × ℂ => q.2 * exp (I * ((q.1 * Θ q.2 : ℝ) : ℂ))) (t, 0) = 0 := by simp
    change Filter.Tendsto _ _
      (𝓝 ((fun q : ℝ × ℂ => q.2 * exp (I * ((q.1 * Θ q.2 : ℝ) : ℂ))) (t, 0)))
    rw [h0]
    refine squeeze_zero_norm (fun q => ?_) (a := fun q : ℝ × ℂ => ‖q.2‖) ?_
    · exact (norm_mul_exp_I_mul _ _).le
    · have : Continuous fun q : ℝ × ℂ => ‖q.2‖ := continuous_snd.norm
      simpa using this.tendsto (t, (0 : ℂ))
  · have hΘ' : ContinuousAt (fun q : ℝ × ℂ => Θ q.2) (t, z) :=
      ((hΘ.continuousAt (isOpen_compl_singleton.mem_nhds hz)).comp continuousAt_snd)
    have h1 : ContinuousAt (fun q : ℝ × ℂ => ((q.1 * Θ q.2 : ℝ) : ℂ)) (t, z) :=
      continuous_ofReal.continuousAt.comp (continuousAt_fst.mul hΘ')
    exact continuousAt_snd.mul (continuous_exp.continuousAt.comp (continuousAt_const.mul h1))

/-- A polar shear whose angle has, on every circle about the origin, a Lipschitz constant
`κ < 1` with respect to the direction of the point, is injective. -/
theorem injective_polarShear (hκ : κ < 1)
    (hlip : ∀ z z', ‖z‖ = ‖z'‖ → |Θ z - Θ z'| * ‖z‖ ≤ κ * ‖z - z'‖) :
    Function.Injective fun z : ℂ => z * exp (I * (Θ z : ℂ)) := by
  intro z z' h
  have h' : z * exp (I * (Θ z : ℂ)) = z' * exp (I * (Θ z' : ℂ)) := h
  have hn : ‖z‖ = ‖z'‖ := by
    rw [← norm_mul_exp_I_mul z (Θ z), h', norm_mul_exp_I_mul]
  have hz : z = z' * exp (I * ((Θ z' - Θ z : ℝ) : ℂ)) := by
    have h1 : exp (I * ((Θ z' - Θ z : ℝ) : ℂ)) = exp (I * (Θ z' : ℂ)) * exp (-(I * (Θ z : ℂ))) := by
      rw [← exp_add]
      congr 1
      push_cast
      ring
    rw [h1, ← mul_assoc, ← h', mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
  have h2 : ‖z - z'‖ ≤ ‖z'‖ * |Θ z' - Θ z| := by
    have h3 : z - z' = z' * (exp (I * ((Θ z' - Θ z : ℝ) : ℂ)) - 1) := by
      rw [mul_sub, mul_one, ← hz]
    rw [h3, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans (by rw [Real.norm_eq_abs])
  have h4 := hlip z z' hn
  rw [abs_sub_comm, hn, mul_comm] at h4
  have h5 : ‖z - z'‖ ≤ κ * ‖z - z'‖ := h2.trans h4
  have h6 : ‖z - z'‖ ≤ 0 := by
    by_contra hpos
    have hpos' : 0 < ‖z - z'‖ := not_le.1 hpos
    nlinarith
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h6)

/-- **Polar shears are homeomorphisms.**  Let the angle `Θ` be continuous off the origin and
have, on every circle about the origin, a Lipschitz constant `κ < 1` with respect to the
direction of the point.  Then `z ↦ z * exp (i Θ z)` is a homeomorphism of the plane. -/
theorem exists_homeomorph_polarShear (hΘ : ContinuousOn Θ {0}ᶜ) (hκ : κ < 1)
    (hlip : ∀ z z', ‖z‖ = ‖z'‖ → |Θ z - Θ z'| * ‖z‖ ≤ κ * ‖z - z'‖) :
    ∃ Φ : ℂ ≃ₜ ℂ, ∀ z, Φ z = z * exp (I * (Θ z : ℂ)) := by
  have hc : Continuous fun z : ℂ => z * exp (I * (Θ z : ℂ)) := by
    have h1 := (continuous_polarShear hΘ).comp (Continuous.prodMk_right (1 : ℝ))
    refine h1.congr fun z => ?_
    simp
  obtain ⟨Φ, hΦ⟩ := exists_homeomorph_of_injective_of_norm_eq hc (injective_polarShear hκ hlip)
    fun z => norm_mul_exp_I_mul z (Θ z)
  exact ⟨Φ, fun z => congrFun hΦ z⟩

end Complex
