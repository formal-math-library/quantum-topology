/-
The squaring map of the plane has no continuous section over a circle around zero.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.Order.IntermediateValue

/-!
# Square roots on a circle

There is no continuous square root on a circle around zero
(`Published3.SquareSection.not_exists_sqrt`).  So a map that is the square of a complex coordinate
over a circle has no continuous section (`Published3.SquareSection.not_exists_section`).
-/

namespace Published3.SquareSection

open Set Topology Metric

/-- There is no continuous square root on a circle around zero. -/
theorem not_exists_sqrt {r : ℝ} (hr : 0 < r) :
    ¬ ∃ g : sphere (0 : ℂ) r → ℂ, Continuous g ∧ ∀ z, g z ^ 2 = z := by
  rintro ⟨g, hg, h⟩
  let c : ℝ → sphere (0 : ℂ) r := fun θ => ⟨r * Complex.exp (θ * Complex.I), by
    simp [Complex.norm_exp_ofReal_mul_I, abs_of_pos hr]⟩
  have hc : Continuous c := Continuous.subtype_mk (by fun_prop) _
  set f : ℝ → ℂ := fun θ => g (c θ) * Complex.exp (-(θ / 2) * Complex.I) with hf
  have hfc : Continuous f := (hg.comp hc).mul (by fun_prop)
  have hsq : ∀ θ, f θ ^ 2 = r := fun θ => by
    rw [hf]
    simp only
    rw [mul_pow, h, ← Complex.exp_nat_mul, mul_assoc, ← Complex.exp_add]
    simp only [Nat.cast_ofNat]
    rw [show (θ : ℂ) * Complex.I + 2 * (-(θ / 2) * Complex.I) = 0 by ring, Complex.exp_zero,
      mul_one]
  have hne : ∀ θ, (f θ).re ≠ 0 := fun θ h0 => by
    have h1 := congrArg Complex.re (hsq θ)
    rw [pow_two, Complex.mul_re, h0, Complex.ofReal_re] at h1
    nlinarith [mul_self_nonneg (f θ).im]
  have h2 : f (2 * Real.pi) = -f 0 := by
    have e1 : c (2 * Real.pi) = c 0 := Subtype.ext (by simp [c, Complex.exp_two_pi_mul_I])
    have e2 : Complex.exp (-(((2 * Real.pi : ℝ) : ℂ) / 2) * Complex.I) = -1 := by
      push_cast
      rw [mul_div_cancel_left₀ _ two_ne_zero, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
      norm_num
    simp only [hf]
    rw [e1, e2]
    simp
  have h3 : (f (2 * Real.pi)).re = -(f 0).re := by rw [h2, Complex.neg_re]
  have hre : Continuous fun θ => (f θ).re := Complex.continuous_re.comp hfc
  rcases lt_or_gt_of_ne (hne 0) with h0 | h0
  · obtain ⟨θ, hθ⟩ := mem_range_of_exists_le_of_exists_ge hre ⟨0, h0.le⟩
      ⟨2 * Real.pi, by rw [h3]; linarith⟩
    exact hne θ hθ
  · obtain ⟨θ, hθ⟩ := mem_range_of_exists_le_of_exists_ge hre
      ⟨2 * Real.pi, by rw [h3]; linarith⟩ ⟨0, h0.le⟩
    exact hne θ hθ

variable {M X : Type*} [TopologicalSpace M] [TopologicalSpace X] {p : M → X} {S : Set X}

/-- A map that is the square of a complex coordinate over a circle has no section over it. -/
theorem not_exists_section {r : ℝ} (hr : 0 < r) {c : sphere (0 : ℂ) r → X} (hc : Continuous c)
    (hcS : ∀ z, c z ∈ S) {k : M → ℂ} (hk : ContinuousOn k (p ⁻¹' range c))
    (hsq : ∀ y z, p y = c z → k y ^ 2 = z) :
    ¬ ∃ s : X → M, ContinuousOn s S ∧ ∀ x ∈ S, p (s x) = x := by
  rintro ⟨s, hs, hps⟩
  exact not_exists_sqrt hr ⟨fun z => k (s (c z)), hk.comp_continuous (hs.comp_continuous hc hcS)
    fun z => ⟨z, (hps _ (hcS z)).symm⟩, fun z => hsq _ z (hps _ (hcS z))⟩

/-- The small circles around zero lie in a given neighbourhood of zero. -/
theorem exists_circle {V : Set ℂ} (hV : V ∈ 𝓝 0) :
    ∃ r > 0, ∀ z : sphere (0 : ℂ) r, (z : ℂ) ∈ V ∧ (z : ℂ) ≠ 0 := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hV
  refine ⟨ε / 2, half_pos hε, fun ⟨z, hz⟩ => ⟨hball ?_, ?_⟩⟩
  · rw [mem_sphere_zero_iff_norm] at hz
    rw [mem_ball_zero_iff, hz]
    exact half_lt_self hε
  · rintro (rfl : z = 0)
    rw [mem_sphere_zero_iff_norm, norm_zero] at hz
    linarith

end Published3.SquareSection
