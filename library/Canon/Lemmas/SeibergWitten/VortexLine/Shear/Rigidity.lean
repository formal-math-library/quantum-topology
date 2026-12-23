/-
Vortices that balance a shear.
-/
import Canon.Lemmas.SeibergWitten.PlaneVortex.NearDecay
import Canon.Lemmas.SeibergWitten.PlaneVortex.Rotation
import Canon.Lemmas.SeibergWitten.VortexLine.Slices

/-!
# Vortices that balance a shear

In a tube with the linear flow `c z̄`, without electric field, the second part of the spinor is
given by the curvature, `2 κ ᾱ b = - i c z̄ F`. As `b` is small where `α` is nearly parallel, this
is possible only for the trivial vortex and for that of degree one about the orbit.

## Main results

* `SeibergWitten.VortexLine.natDegree_le_one`: a vortex that balances a shear.
* `SeibergWitten.VortexLine.exists_forall_sub_profile_le_of_shear`: **rigidity**, for near vortices.
-/

open Complex Set Filter Metric MeasureTheory Topology SeibergWitten.PlaneVortex
  StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.VortexLine

/-- A vortex that balances a shear has at most one zero, at the centre. -/
theorem natDegree_le_one {P : Polynomial ℂ} {u α : ℂ → ℂ} {c K : ℝ} (hc : 0 < c) (hP : P.Monic)
    (hu : Continuous u) (hα : ∀ z, α z = P.eval z * exp (u z))
    (h : ∀ z, c * ‖z‖ * (1 - ‖α z‖ ^ 2) ≤ 2 * ‖α z‖ * √(K * (1 - ‖α z‖ ^ 2))) :
    P.natDegree ≤ 1 ∧ (P.natDegree = 1 → α 0 = 0) := by
  have h2 := eq_X_pow hP fun a ha => by
    have h2 := h a
    have h3 : α a = 0 := by rw [hα, ha, zero_mul]
    rw [h3, norm_zero, mul_zero, zero_mul, zero_pow two_ne_zero, sub_zero, mul_one] at h2
    exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h2 hc)
  have h3 (z : ℂ) : α z = z ^ P.natDegree * exp (u z) := by
    conv_lhs => rw [hα, h2, Polynomial.eval_pow, Polynomial.eval_X]
  refine ⟨?_, fun h4 => by rw [h3, h4, pow_one, zero_mul]⟩
  by_contra! h4
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' h4
  rw [hn] at h3
  have h5 : Continuous α := by
    rw [funext h3]
    fun_prop
  have h6 : ∀ᶠ z : ℂ in 𝓝[≠] 0, c * (1 - ‖α z‖ ^ 2) ≤
      2 * (‖z‖ ^ (n + 1) * ‖exp (u z)‖) * √(K * (1 - ‖α z‖ ^ 2)) := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have h7 := h z
    have h8 : ‖α z‖ = ‖z‖ * (‖z‖ ^ (n + 1) * ‖exp (u z)‖) := by
      rw [h3, norm_mul, norm_pow]
      ring
    have h9 : 0 < ‖z‖ := norm_pos_iff.2 hz
    refine le_of_mul_le_mul_left ?_ h9
    nth_rw 2 [h8] at h7
    linarith
  have h7 := le_of_tendsto_of_tendsto
    (((by fun_prop : Continuous fun z => c * (1 - ‖α z‖ ^ 2)).tendsto 0).mono_left
      nhdsWithin_le_nhds)
    (((by fun_prop : Continuous fun z => 2 * (‖z‖ ^ (n + 1) * ‖exp (u z)‖) *
      √(K * (1 - ‖α z‖ ^ 2))).tendsto 0).mono_left nhdsWithin_le_nhds) h6
  rw [h3] at h7
  simp at h7
  linarith

variable {κ c : ℝ} {g : ℂ → ℝ}

/-- **Rigidity**: a near vortex that nearly balances a shear has winding number at most one, and is
near the radial vortex if this is one. -/
theorem exists_forall_sub_profile_le_of_shear (hκ : 0 < κ) (hg : IsProfile κ g) (hc : 0 < c)
    (K K' E r' : ℝ) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ∃ R ρ₀ : ℝ, 0 < R ∧ 0 < ρ₀ ∧ ∀ ρ, ρ₀ ≤ ρ → ∀ q α, IsNearVortex κ K ρ 0 R q α →
      ∫ z in ball 0 R, κ * (1 - ‖α z‖ ^ 2) ≤ E → ContinuousOn α (ball 0 (2 * r)) →
      (∀ z₀ ∈ ball (0 : ℂ) R, ∃ z ∈ ball z₀ R⁻¹, c * ‖z‖ * (1 - ‖α z‖ ^ 2) ≤
        2 * ‖α z‖ * √(K' * (1 - ‖α z‖ ^ 2 + R⁻¹)) + R⁻¹) →
      ∀ m : ℤ, 2 * Real.pi * m - 1 ≤ ∫ z, discCutoff r z * (κ * (1 - ‖α z‖ ^ 2)) →
        m ≤ 1 ∧ (m = 1 → ∀ z ∈ closedBall 0 r', |‖α z‖ - ‖profileSection g z‖| ≤ ε) := by
  obtain ⟨R, ρ₀, hR, hρ₀, h⟩ := exists_forall_isNearVortex hκ K E
    (P := fun R N => ContinuousOn N (ball 0 (2 * r)) → (∀ z₀ ∈ ball (0 : ℂ) R,
      ∃ z ∈ ball z₀ R⁻¹, c * ‖z‖ * (1 - N z ^ 2) ≤ 2 * N z * √(K' * (1 - N z ^ 2 + R⁻¹)) + R⁻¹) →
      ∀ m : ℤ, 2 * Real.pi * m - 1 ≤ ∫ z, discCutoff r z * (κ * (1 - N z ^ 2)) →
        m ≤ 1 ∧ (m = 1 → ∀ z ∈ closedBall (0 : ℂ) r', |N z - ‖profileSection g z‖| ≤ ε))
    fun R N q' α' hR h1 h2 h3 h4 => by
      by_contra! H
      have hR' : Tendsto (fun n => (R n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hR
      have hα' := h1.contDiff_section.continuous
      obtain ⟨P, u, hP, hu, hα, hI⟩ := h1.exists_eq_mul_exp hκ
      -- the balance in the limit
      have h5 := natDegree_le_one (K := K') hc hP hu.continuous hα fun z₀ => by
        choose! z hz hz' using fun n => (H n).2.1
        have h6 := hR.eventually_gt_atTop ‖z₀‖
        have h7 : Tendsto (fun n => z n z₀) atTop (𝓝 z₀) :=
          tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => dist_nonneg)
            (h6.mono fun n hn => (hz n z₀ (by simpa using hn)).le) hR')
        have h8 : Tendsto (fun n => N n (z n z₀)) atTop (𝓝 ‖α' z₀‖) :=
          (h4 (‖z₀‖ + 1)).tendsto_comp hα'.norm.continuousWithinAt (tendsto_nhdsWithin_iff.2
            ⟨h7, h7.eventually_mem (closedBall_mem_nhds_of_mem (by simp))⟩)
        have h9 := le_of_tendsto_of_tendsto ((h7.norm.const_mul c).mul ((h8.pow 2).const_sub 1))
          (((h8.const_mul 2).mul (((((h8.pow 2).const_sub 1).add hR').const_mul K').sqrt)).add hR')
          (h6.mono fun n hn => hz' n z₀ (by simpa using hn))
        simpa using h9
      obtain ⟨n, hn, hn'⟩ := ((eventually_le_degree hκ h1 hI hr (h4 (2 * r))).and
        (Metric.tendstoUniformlyOn_iff.1 (h4 r') ε hε)).exists
      obtain ⟨h6, -, m, hm, h7⟩ := H n
      have h8 : m ≤ P.natDegree := hn h6 m hm
      have h9 : P.natDegree ≤ 1 := h5.1
      obtain ⟨rfl, z, hz, hz'⟩ := h7 (by omega)
      have h10 : P.natDegree = 1 := by omega
      obtain ⟨-, θ, h11⟩ := hg.exists_eq hκ h1 h2 (h5.2 h10)
        (by rw [hI, h10]; push_cast; linarith [Real.pi_pos])
      have h12 := hn' z hz
      rw [h11, norm_mul, mul_comm I, norm_exp_ofReal_mul_I, one_mul, dist_comm, Real.dist_eq] at h12
      exact h12.not_gt hz'
  refine ⟨R, ρ₀, hR, hρ₀, fun ρ hρ q α h1 h2 h3 h4 m hm => ?_⟩
  have h5 := h ρ hρ 0 q α h1 h2
  simp only [zero_add] at h5
  exact h5 h3.norm h4 m hm

end SeibergWitten.VortexLine
