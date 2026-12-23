/-
Spinors wind once round a ray.
-/
import Canon.Lemmas.SeibergWitten.FlatRay.Field
import Canon.Lemmas.SeibergWitten.FlatRay.Phase
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The winding round a ray

The product of the two parts of a spinor which is near the field off a ray winds once round the ray.
If the second part has no zeros on one of the fibres, it does not wind, so the first one does.

## Main result

* `SeibergWitten.FlatRay.exists_phase_of_snd_ne_zero`
-/

open Complex Metric Set
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.FlatRay

variable {L R : ℝ} {k : ℝ → ℝ} {α β : ℂ × ℂ → ℂ}

/-- A function that has no zeros on one fibre and none off the ray has a logarithm off the ray. -/
private theorem exists_eq_exp {x₀ : ℂ} (hβ : ContDiffOn ℝ ∞ β (ball 0 L ×ˢ ball 0 R))
    (h : ∀ p ∈ ball (0 : ℂ) L ×ˢ ball (0 : ℂ) R, 1 / 2 < ‖p.2‖ → β p ≠ 0) (hx : x₀ ∈ ball 0 L)
    (h0 : ∀ z ∈ ball (0 : ℂ) R, β (x₀, z) ≠ 0) :
    ∃ J : ℂ × ℂ → ℂ, ∀ p ∈ ball (0 : ℂ) L ×ˢ ball (0 : ℂ) R, 1 / 2 < ‖p.2‖ →
      ContDiffAt ℝ ∞ J p ∧ β p = exp (J p) := by
  have hb {p : ℂ × ℂ} (hp : p ∈ ball (0 : ℂ) L ×ˢ ball (0 : ℂ) R) : ContDiffAt ℝ ∞ β p :=
    hβ.contDiffAt ((isOpen_ball.prod isOpen_ball).mem_nhds hp)
  obtain ⟨J₁, h1⟩ := exists_eq_mul_exp fun x : (ℂ × ℂ) × ℝ => β (x₀, x.2 • x.1.2)
  obtain ⟨J₂, h2⟩ := exists_eq_mul_exp fun x : (ℂ × ℂ) × ℝ => β (x₀ + x.2 • (x.1.1 - x₀), x.1.2)
  refine ⟨fun p => log (β (x₀, 0)) + J₁ p + J₂ p, fun p hp hp' => ?_⟩
  have hz (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : t • p.2 ∈ ball (0 : ℂ) R :=
    (convex_ball 0 R).smul_mem_of_zero_mem (mem_ball_self (pos_of_mem_ball hp.2)) hp.2 ht
  have hy (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : x₀ + t • (p.1 - x₀) ∈ ball (0 : ℂ) L :=
    (convex_ball 0 L).add_smul_sub_mem hx hp.1 ht
  obtain ⟨h3, h4⟩ := h1 p (fun t ht => (hb ⟨hx, hz t ht⟩).comp (p, t) (by fun_prop))
    fun t ht => h0 _ (hz t ht)
  obtain ⟨h5, h6⟩ := h2 p (fun t ht => (hb (p := (x₀ + t • (p.1 - x₀), p.2))
    ⟨hy t ht, hp.2⟩).comp (p, t) (by fun_prop)) fun t ht => h _ ⟨hy t ht, hp.2⟩ hp'
  refine ⟨(contDiffAt_const.add h3).add h5, ?_⟩
  simp only [one_smul, zero_smul, add_sub_cancel, add_zero] at h4 h6
  rw [exp_add, exp_add, exp_log (h0 0 (by simpa using hz 0 (by simp))), ← h4, ← h6]

/-- **A spinor winds once round a ray** if it is near the field off the ray, and if its second part
has no zeros on one of the fibres. -/
theorem exists_phase_of_snd_ne_zero {x₀ : ℂ} (hk : IsFlatProfile (1 / 100) L k)
    (hα : ContDiffOn ℝ ∞ α (ball 0 L ×ˢ ball 0 R)) (hβ : ContDiffOn ℝ ∞ β (ball 0 L ×ˢ ball 0 R))
    (h : ∀ p ∈ ball (0 : ℂ) L ×ˢ ball (0 : ℂ) R, 1 / 2 < ‖p.2‖ →
      ‖conj (α p) * β p - raySnd k p‖ ≤ ‖p.2‖ / 16) (hx : x₀ ∈ ball 0 L)
    (h0 : ∀ z ∈ ball (0 : ℂ) R, β (x₀, z) ≠ 0) :
    ∃ ξ : ℂ × ℂ → ℝ, ContDiffOn ℝ ∞ ξ {p ∈ ball 0 L ×ˢ ball 0 R | 1 / 2 < ‖p.2‖} ∧
      ∀ p ∈ ball (0 : ℂ) L ×ˢ ball (0 : ℂ) R, 1 / 2 < ‖p.2‖ →
        α p * ‖p.2‖ = ‖α p‖ * p.2 * exp (I * ξ p) := by
  -- the product of both parts
  let u (p : ℂ × ℂ) : ℂ := α p * conj (β p) / (I / 2 * p.2)
  have hu {p : ℂ × ℂ} (hp : p ∈ ball (0 : ℂ) L ×ˢ ball (0 : ℂ) R) (hp' : 1 / 2 < ‖p.2‖) :
      α p * conj (β p) = I / 2 * p.2 * u p ∧ u p ∈ slitPlane := by
    have h1 : I / 2 * p.2 ≠ 0 := by
      simpa using norm_pos_iff.1 (one_half_pos.trans hp')
    refine ⟨(mul_div_cancel₀ _ h1).symm, ?_⟩
    have h2 := hk.abs_iteratedDeriv_le _ ((abs_im_le_norm p.1).trans_lt
      (mem_ball_zero_iff.1 hp.1)) 1 (by norm_num)
    rw [iteratedDeriv_one] at h2
    have h3 : |deriv k p.1.im * p.2.re| ≤ 1 / 100 * ‖p.2‖ := by
      rw [abs_mul]
      exact mul_le_mul h2 (abs_re_le_norm p.2) (abs_nonneg _) (by norm_num)
    have h4 : α p * conj (β p) - I / 2 * p.2 = conj (conj (α p) * β p - raySnd k p) -
        I / 2 * (deriv k p.1.im * p.2.re : ℝ) := by
      simp [raySnd, map_ofNat]
      ring
    have h5 : ‖α p * conj (β p) - I / 2 * p.2‖ < ‖I / 2 * p.2‖ := by
      rw [h4]
      refine (norm_sub_le _ _).trans_lt ?_
      rw [norm_conj, norm_mul, norm_real, Real.norm_eq_abs, norm_mul]
      have := h p hp hp'
      have h6 : ‖I / 2‖ = 1 / 2 := by simp
      rw [h6]
      linarith
    have h6 : u p = 1 + (α p * conj (β p) - I / 2 * p.2) / (I / 2 * p.2) := by
      rw [sub_div, div_self h1, add_sub_cancel]
    rw [h6]
    refine mem_slitPlane_of_norm_lt_one ?_
    rwa [norm_div, div_lt_one (norm_pos_iff.2 h1)]
  have hβ0 (p) (hp : p ∈ ball (0 : ℂ) L ×ˢ ball (0 : ℂ) R) (hp' : 1 / 2 < ‖p.2‖) : β p ≠ 0 :=
    fun h1 => slitPlane_ne_zero (hu hp hp').2 (by simp [u, h1])
  obtain ⟨J, hJ⟩ := exists_eq_exp hβ hβ0 hx h0
  have hB : IsOpen (ball (0 : ℂ) L ×ˢ ball (0 : ℂ) R) := isOpen_ball.prod isOpen_ball
  refine ⟨fun p => Real.pi / 2 + (log (u p) - conj (J p)).im, fun p hp => ?_, fun p hp hp' => ?_⟩
  · have h1 : p.2 ≠ 0 := norm_pos_iff.1 (one_half_pos.trans hp.2)
    have h2 : ContDiffAt ℝ ∞ u p := by
      simp only [u, div_eq_mul_inv]
      exact ((hα.contDiffAt (hB.mem_nhds hp.1)).mul (conjCLE.contDiff.contDiffAt.comp p
        (hβ.contDiffAt (hB.mem_nhds hp.1)))).mul
          ((contDiffAt_const.mul contDiffAt_snd).inv (by simpa using h1))
    have h3 : ContDiffAt ℝ ∞ (fun p => log (u p)) p :=
      ((contDiffAt_log (hu hp.1 hp.2).2).restrict_scalars ℝ).comp p h2
    exact (contDiffAt_const.add (imCLM.contDiff.contDiffAt.comp p
      (h3.sub (conjCLE.contDiff.contDiffAt.comp p (hJ p hp.1 hp.2).1)))).contDiffWithinAt
  · obtain ⟨h1, h2⟩ := hu hp hp'
    have h3 : α p = I / 2 * p.2 * exp (log (u p) - conj (J p)) := by
      rw [exp_sub, exp_log (slitPlane_ne_zero h2), exp_conj, ← (hJ p hp hp').2, mul_div_assoc',
        ← h1, mul_div_cancel_right₀ _ (by simpa using hβ0 p hp hp')]
    have h4 (w : ℂ) : exp w = Real.exp w.re * exp (I * w.im) := by
      rw [ofReal_exp, ← exp_add, mul_comm I, re_add_im]
    have h5 : exp (I * (Real.pi / 2 : ℝ)) = I := by
      rw [mul_comm, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_two,
        Real.sin_pi_div_two, ofReal_zero, ofReal_one, zero_add, one_mul]
    rw [h3, ofReal_add, mul_add, exp_add, h5, norm_mul, norm_mul, norm_exp]
    nth_rw 1 [h4]
    push_cast
    simp
    ring

end SeibergWitten.FlatRay
