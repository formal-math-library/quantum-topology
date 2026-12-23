/-
The framing of the boundary of an embedded disk.
-/
import Canon.Lemmas.Analysis.GaussLinking.CubeLinking
import Canon.Lemmas.StatementNotions.DiskBoundary
import Canon.Lemmas.Tangle.FramedLinking

/-!
# The framing of the boundary of a disk

A closed component that bounds a disk and is framed by vectors tangent to the disk has self-linking
number `0`.

## Main results

* `StatementNotions.selfLinking_eq_zero_of_disk`.
-/

open Filter GaussLinking Metric Set
open scoped ContDiff Real Topology

namespace StatementNotions

variable {f : ℂ → ℝ × ℝ × ℝ}

/-- Near a boundary point the outward push-offs of the boundary of a disk are disjoint from it. -/
theorem eventually_disk_ne_pushOff_self (hf : ContDiff ℝ ∞ f) {v₀ : ℂ}
    (hd : Function.Injective (fderiv ℝ f v₀)) :
    ∀ᶠ z : ℝ × ℂ × ℂ in 𝓝 (0, v₀, v₀), 0 < z.1 → ‖z.2.1‖ ≤ 1 → ‖z.2.2‖ = 1 →
      f z.2.1 ≠ f z.2.2 + z.1 • fderiv ℝ f z.2.2 z.2.2 := by
  have hD : Continuous fun v => fderiv ℝ f v v :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_id
  obtain ⟨k, hk, hL⟩ := (fderiv ℝ f v₀ : ℂ →ₗ[ℝ] ℝ × ℝ × ℝ).exists_antilipschitzWith
    (LinearMap.ker_eq_bot.2 hd)
  have hk : (0 : ℝ) < k := hk
  have hη : 0 < 1 / (4 * (k : ℝ)) := by positivity
  have h₁ := (continuous_snd.tendsto ((0, v₀, v₀) : ℝ × ℂ × ℂ)).eventually
    ((hf.contDiffAt.hasStrictFDerivAt (by simp)).isLittleO.def hη)
  have h₂ : ∀ᶠ z : ℝ × ℂ × ℂ in 𝓝 (0, v₀, v₀),
      ‖fderiv ℝ f z.2.2 z.2.2 - fderiv ℝ f v₀ z.2.2‖ < 1 / (4 * k) := by
    have hc : Continuous fun z : ℝ × ℂ × ℂ => ‖fderiv ℝ f z.2.2 z.2.2 - fderiv ℝ f v₀ z.2.2‖ :=
      ((hD.sub (fderiv ℝ f v₀).continuous).comp continuous_snd.snd).norm
    exact (hc.tendsto _).eventually_lt_const (by simpa using hk)
  filter_upwards [h₁, h₂] with ⟨ε, w, v⟩ h₁ h₂ hε hw hv e
  dsimp only at h₁ h₂ hε hw hv e
  have h₃ : ‖fderiv ℝ f v₀ (w - v - ε • v)‖ ≤ 1 / (4 * k) * (‖w - v‖ + ε) := by
    have e' : fderiv ℝ f v₀ (w - v - ε • v) = -(f w - f v - fderiv ℝ f v₀ (w - v)) +
        ε • (fderiv ℝ f v v - fderiv ℝ f v₀ v) := by
      rw [e, map_sub, map_smul, smul_sub]
      abel
    rw [e', mul_add]
    refine (norm_add_le _ _).trans (add_le_add (by rwa [norm_neg]) ?_)
    rw [norm_smul, Real.norm_of_nonneg hε.le, mul_comm]
    exact mul_le_mul_of_nonneg_right h₂.le hε.le
  have h₄ : ‖w - v - ε • v‖ ≤ k * (1 / (4 * k) * (‖w - v‖ + ε)) := by
    have h := hL.le_mul_norm_sub (w - v - ε • v) 0
    rw [map_zero, add_zero, add_zero, norm_neg, norm_neg] at h
    exact h.trans (mul_le_mul_of_nonneg_left h₃ hk.le)
  have h₅ : ‖w - v‖ ≤ ‖w - v - ε • v‖ + ε := by
    simpa [norm_smul, hv, abs_of_pos hε] using norm_add_le (w - v - ε • v) (ε • v)
  have h₆ : 1 + ε ≤ ‖w‖ + ‖w - v - ε • v‖ := by
    have h := norm_sub_le w (w - v - ε • v)
    rwa [show w - (w - v - ε • v) = (1 + ε) • v by module, norm_smul, hv, mul_one,
      Real.norm_of_nonneg (by positivity)] at h
  rw [← mul_assoc, show (k : ℝ) * (1 / (4 * k)) = 1 / 4 by field_simp] at h₄
  linarith

/-- The outward push-offs of the boundary of a disk are disjoint from the disk. -/
theorem eventually_disk_ne_pushOff (hf : ContDiff ℝ ∞ f) (hi : InjOn f (closedBall 0 1))
    (hd : ∀ v ∈ sphere (0 : ℂ) 1, Function.Injective (fderiv ℝ f v)) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ w ∈ closedBall (0 : ℂ) 1, ∀ v ∈ sphere (0 : ℂ) 1,
      f w ≠ f v + ε • fderiv ℝ f v v := by
  have key : ∀ᶠ ε : ℝ in 𝓝 0, ∀ p ∈ closedBall (0 : ℂ) 1 ×ˢ sphere (0 : ℂ) 1, 0 < ε →
      ‖p.1‖ ≤ 1 → ‖p.2‖ = 1 → f p.1 ≠ f p.2 + ε • fderiv ℝ f p.2 p.2 := by
    refine ((isCompact_closedBall _ _).prod
      (isCompact_sphere _ _)).eventually_forall_of_forall_eventually ?_
    rintro ⟨w₀, v₀⟩ ⟨hw₀, hv₀⟩
    obtain rfl | h := eq_or_ne w₀ v₀
    · exact eventually_disk_ne_pushOff_self hf (hd _ hv₀)
    · have hc : Continuous fun z : ℝ × ℂ × ℂ =>
          f z.2.1 - (f z.2.2 + z.1 • fderiv ℝ f z.2.2 z.2.2) := by
        have hD := (hf.continuous_fderiv (by simp)).clm_apply continuous_id
        have hf := hf.continuous
        fun_prop
      refine (hc.continuousAt.eventually_ne (y := 0) ?_).mono fun z hz _ _ _ =>
        sub_ne_zero.1 hz
      rw [zero_smul, add_zero, sub_ne_zero]
      exact fun e => h (hi hw₀ (sphere_subset_closedBall hv₀) e)
  filter_upwards [key.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with ε h hε w hw v hv
  exact h (w, v) ⟨hw, hv⟩ hε (mem_closedBall_zero_iff.1 hw) (mem_sphere_zero_iff_norm.1 hv)

/-- **The boundary of a disk has framing `0`**, if the framing vectors are tangent to the disk. -/
theorem selfLinking_eq_zero_of_disk {a c : ℕ} {T : FramedTangleB a c} {j : Fin c}
    (hf : ContDiff ℝ ∞ f) (hi : InjOn f (closedBall 0 1))
    (hd : ∀ v ∈ sphere (0 : ℂ) 1, Function.Injective (fderiv ℝ f v))
    (hT : ∀ t, T.circle j t = f (circleMap 0 1 (2 * π * t)))
    (hF : ∀ t, T.circleFrame j t =
      fderiv ℝ f (circleMap 0 1 (2 * π * t)) (circleMap 0 1 (2 * π * t))) :
    T.selfLinking j = 0 := by
  obtain ⟨ε, h₁, h₂⟩ := ((T.eventually_pushOffLinking_eq j).and
    (eventually_disk_ne_pushOff hf hi hd)).exists
  have hs : ∀ t : ℝ, circleMap 0 1 (2 * π * t) ∈ sphere (0 : ℂ) 1 := fun t =>
    circleMap_mem_sphere 0 zero_le_one _
  have hc : ContDiff ℝ 2 fun p : ℝ × ℝ => f (p.1 • circleMap 0 1 (2 * π * p.2)) :=
    contDiff_infty.1 (hf.comp (contDiff_fst.smul (contDiff_circleMap_two_pi.comp contDiff_snd))) 2
  have hν : ContDiff ℝ 2 fun t => T.circle j t + ε • T.circleFrame j t :=
    contDiff_infty.1 ((T.circle_contDiff j).add ((T.circleFrame_contDiff j).const_smul ε)) 2
  have h₃ := gaussLinking_eq_of_disjoint_on_uIcc (u := 1) (u' := 0) (T := 1)
    (c₁ := fun u t => f (u • circleMap 0 1 (2 * π * t)))
    (c₂ := fun _ t => T.circle j t + ε • T.circleFrame j t) hc (hν.comp contDiff_snd)
    (fun u t => by rw [circleMap_two_pi_add_one])
    (fun u t => by rw [T.circle_periodic j t, T.circleFrame_periodic j t]) fun u hu s t => by
      rw [hT, hF]
      refine h₂ _ ?_ _ (hs t)
      rw [uIcc_of_ge zero_le_one] at hu
      rw [mem_closedBall_zero_iff, norm_smul, norm_circleMap_one, mul_one,
        Real.norm_of_nonneg hu.1]
      exact hu.2
  simp only [one_smul, ← hT, zero_smul, gaussLinking_const_left] at h₃
  rw [← h₁, FramedTangleB.pushOffLinking, h₃, zero_div]

end StatementNotions
