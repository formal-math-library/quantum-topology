/-
Clamps of the line, and transverse germs that extend to its diffeomorphisms.
-/
import Canon.Lemmas.Analysis.SmoothReparam
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Clamps of the line, and transverse germs that extend to its diffeomorphisms
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.KRel

/-- **A monotone clamp.**  For `δ > 0` there is a smooth function on the line with derivative
between `0` and `1` which is the identity on `[-δ / 2, δ / 2]`, takes its values in `[-δ, δ]`,
and is constant on each of the half-lines `[δ, ∞)` and `(-∞, -δ]`.  (The primitive of a bump
function.) -/
theorem exists_contDiff_monotone_clamp {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ t, 0 ≤ deriv ρ t) ∧ (∀ t, deriv ρ t ≤ 1) ∧
      (∀ t, |t| ≤ δ / 2 → ρ t = t) ∧ (∀ t, |ρ t| ≤ δ) ∧ (∀ t, δ ≤ t → ρ t = ρ δ) ∧
      ∀ t, t ≤ -δ → ρ t = ρ (-δ) := by
  let χ : ContDiffBump (0 : ℝ) := ⟨δ / 2, δ, by positivity, by linarith⟩
  set ρ : ℝ → ℝ := fun t => ∫ x in (0 : ℝ)..t, χ x with hρ
  have hd : ∀ t, HasDerivAt ρ (χ t) t := fun t =>
    (χ.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hderiv : deriv ρ = χ := funext fun t => (hd t).deriv
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun x => χ x) MeasureTheory.volume a b := fun a b =>
    χ.continuous.intervalIntegrable a b
  have hzero : ∀ a b : ℝ, δ ≤ a → δ ≤ b → ∫ x in a..b, χ x = 0 := by
    intro a b ha hb
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)), intervalIntegral.integral_zero]
    intro x hx
    have hx' : δ ≤ x := (le_min ha hb).trans hx.1
    exact χ.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact hx'.trans (le_abs_self x))
  have hzero' : ∀ a b : ℝ, a ≤ -δ → b ≤ -δ → ∫ x in a..b, χ x = 0 := by
    intro a b ha hb
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)), intervalIntegral.integral_zero]
    intro x hx
    have hx' : x ≤ -δ := hx.2.trans (max_le ha hb)
    exact χ.zero_of_le_dist (by
      rw [Real.dist_eq, sub_zero]
      exact (by linarith : δ ≤ -x).trans (neg_le_abs x))
  have habs : ∀ t, |ρ t| ≤ |t| := by
    intro t
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
      (f := fun x => χ x) (C := 1) fun x _ => by
        rw [Real.norm_eq_abs, abs_of_nonneg χ.nonneg]
        exact χ.le_one
    simpa using h
  have hright : ∀ t, δ ≤ t → ρ t = ρ δ := by
    intro t ht
    have h := intervalIntegral.integral_add_adjacent_intervals (hint 0 δ) (hint δ t)
    rw [hzero δ t le_rfl ht, add_zero] at h
    exact h.symm
  have hleft : ∀ t, t ≤ -δ → ρ t = ρ (-δ) := by
    intro t ht
    have h := intervalIntegral.integral_add_adjacent_intervals (hint 0 (-δ)) (hint (-δ) t)
    rw [hzero' (-δ) t le_rfl ht, add_zero] at h
    exact h.symm
  refine ⟨ρ, ?_, fun t => ?_, fun t => ?_, fun t ht => ?_, fun t => ?_, hright, hleft⟩
  · exact contDiff_infty_iff_deriv.2 ⟨fun t => (hd t).differentiableAt, hderiv ▸ χ.contDiff⟩
  · rw [hderiv]
    exact χ.nonneg
  · rw [hderiv]
    exact χ.le_one
  · show ∫ x in (0 : ℝ)..t, χ x = t
    rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ))]
    · simp
    · intro x hx
      refine χ.one_of_mem_closedBall ?_
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      refine le_trans ?_ ht
      rcases le_total 0 t with h0 | h0
      · rw [uIcc_of_le h0] at hx
        rw [abs_of_nonneg hx.1, abs_of_nonneg h0]
        exact hx.2
      · rw [uIcc_of_ge h0] at hx
        rw [abs_of_nonpos hx.2, abs_of_nonpos h0]
        linarith [hx.1]
  · rcases le_or_gt δ t with h1 | h1
    · rw [hright t h1]
      exact (habs δ).trans (by rw [abs_of_pos hδ])
    rcases le_or_gt t (-δ) with h2 | h2
    · rw [hleft t h2]
      exact (habs (-δ)).trans (by rw [abs_neg, abs_of_pos hδ])
    · exact (habs t).trans (abs_le.2 ⟨h2.le, h1.le⟩)

/-- A function which is smooth at the points of an interval about `s₀` and has nonvanishing
derivative there has a derivative of constant sign on the interval. -/
theorem deriv_mul_deriv_pos_of_forall_ne_zero {g : ℝ → ℝ} {s₀ δ : ℝ}
    (hg : ∀ s, |s - s₀| ≤ δ → ContDiffAt ℝ ∞ g s) (hd : ∀ s, |s - s₀| ≤ δ → deriv g s ≠ 0)
    {s : ℝ} (hs : |s - s₀| ≤ δ) : 0 < deriv g s₀ * deriv g s := by
  have hs₀ : |s₀ - s₀| ≤ δ := by simpa using (abs_nonneg _).trans hs
  by_contra hneg
  have hsub : ∀ t ∈ uIcc s₀ s, |t - s₀| ≤ δ := fun t ht =>
    (abs_sub_left_of_mem_uIcc ht).trans hs
  have hcont : ContinuousOn (fun t => deriv g s₀ * deriv g t) (uIcc s₀ s) := fun t ht =>
    (continuousAt_const.mul
      (((hg t (hsub t ht)).continuousAt_fderiv (by simp)).clm_apply
        (continuousAt_const (y := (1 : ℝ))))).continuousWithinAt
  have h0 : (0 : ℝ) ∈ uIcc (deriv g s₀ * deriv g s₀) (deriv g s₀ * deriv g s) :=
    mem_uIcc.2 (Or.inr ⟨not_lt.1 hneg, mul_self_nonneg _⟩)
  obtain ⟨t, ht, hFt⟩ := intermediate_value_uIcc hcont h0
  rcases mul_eq_zero.1 hFt with h | h
  · exact hd s₀ hs₀ h
  · exact hd t (hsub t ht) h

/-- **A transverse germ extends to a diffeomorphism of the line.**  Let `g` be smooth at the
points of `[s₀ - δ, s₀ + δ]`, with nonvanishing derivative there, and let `v` be its derivative
at `s₀`.  Then there is a smooth clamp `ρ` of the line into `[-δ, δ]`, the identity on
`[-δ / 2, δ / 2]`, such that `t ↦ g (s₀ + ρ t) + v (t - ρ t)`, which is `g (s₀ + t)` on
`[-δ / 2, δ / 2]`, is a diffeomorphism of the line: it has a smooth inverse. -/
theorem exists_clamp_contDiff_inverse {g : ℝ → ℝ} {s₀ δ : ℝ} (hδ : 0 < δ)
    (hg : ∀ s, |s - s₀| ≤ δ → ContDiffAt ℝ ∞ g s) (hd : ∀ s, |s - s₀| ≤ δ → deriv g s ≠ 0) :
    ∃ ρ G' : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ t, |t| ≤ δ / 2 → ρ t = t) ∧ (∀ t, |ρ t| ≤ δ) ∧
      ContDiff ℝ ∞ (fun t => g (s₀ + ρ t) + deriv g s₀ * (t - ρ t)) ∧ ContDiff ℝ ∞ G' ∧
      (∀ t, G' (g (s₀ + ρ t) + deriv g s₀ * (t - ρ t)) = t) ∧
      ∀ y, g (s₀ + ρ (G' y)) + deriv g s₀ * (G' y - ρ (G' y)) = y := by
  have hv : ∀ s, |s - s₀| ≤ δ → 0 < deriv g s₀ * deriv g s := fun s hs =>
    deriv_mul_deriv_pos_of_forall_ne_zero hg hd hs
  obtain ⟨ρ, hρ, hρ0, hρ1, hρid, hρδ, hright, hleft⟩ := exists_contDiff_monotone_clamp hδ
  set v : ℝ := deriv g s₀ with hvdef
  have hvv : 0 < v * v := hv s₀ (by simpa using hδ.le)
  have hv0 : v ≠ 0 := fun h => by simp [h] at hvv
  have hmem : ∀ t, |s₀ + ρ t - s₀| ≤ δ := fun t => by simpa using hρδ t
  have hsm : ContDiff ℝ ∞ fun t => g (s₀ + ρ t) :=
    contDiff_iff_contDiffAt.2 fun t =>
      ContDiffAt.comp t (hg _ (hmem t)) (contDiffAt_const.add hρ.contDiffAt)
  set G : ℝ → ℝ := fun t => g (s₀ + ρ t) + v * (t - ρ t) with hG
  have hGs : ContDiff ℝ ∞ G := hsm.add (contDiff_const.mul (contDiff_id.sub hρ))
  set φ : ℝ → ℝ := fun t => v * G t with hφ
  have hφs : ContDiff ℝ ∞ φ := contDiff_const.mul hGs
  have hd : ∀ t, 0 < deriv φ t := by
    intro t
    have h1 : HasDerivAt g (deriv g (s₀ + ρ t)) (s₀ + ρ t) :=
      ((hg _ (hmem t)).differentiableAt (by simp)).hasDerivAt
    have h2 : HasDerivAt ρ (deriv ρ t) t := (hρ.differentiable (by simp) t).hasDerivAt
    have h3 : HasDerivAt (fun t => g (s₀ + ρ t)) (deriv g (s₀ + ρ t) * deriv ρ t) t :=
      HasDerivAt.comp t h1 (h2.const_add s₀)
    have h4 : HasDerivAt φ
        (v * (deriv g (s₀ + ρ t) * deriv ρ t + v * (1 - deriv ρ t))) t :=
      (h3.add (((hasDerivAt_id t).sub h2).const_mul v)).const_mul v
    rw [h4.deriv]
    have h5 := hv _ (hmem t)
    have h6 := hρ0 t
    have h7 := hρ1 t
    have h8 : v * (deriv g (s₀ + ρ t) * deriv ρ t + v * (1 - deriv ρ t)) =
        v * deriv g (s₀ + ρ t) * deriv ρ t + v * v * (1 - deriv ρ t) := by ring
    rw [h8]
    rcases le_or_gt (deriv ρ t) (1 / 2) with h9 | h9
    · have h10 : 0 < v * v * (1 - deriv ρ t) := mul_pos hvv (by linarith)
      have h11 : 0 ≤ v * deriv g (s₀ + ρ t) * deriv ρ t := mul_nonneg h5.le h6
      linarith
    · have h10 : 0 ≤ v * v * (1 - deriv ρ t) := mul_nonneg hvv.le (by linarith)
      have h11 : 0 < v * deriv g (s₀ + ρ t) * deriv ρ t := mul_pos h5 (by linarith)
      linarith
  have htop : Filter.Tendsto φ Filter.atTop Filter.atTop :=
    SmoothReparam.tendsto_atTop_of_eq_affine (b := δ) (α := v * v)
      (β := v * (g (s₀ + ρ δ) - v * ρ δ)) hvv fun t ht => by
        simp only [hφ, hG, hright t ht]
        ring
  have hbot : Filter.Tendsto φ Filter.atBot Filter.atBot :=
    SmoothReparam.tendsto_atBot_of_eq_affine (a := -δ) (α := v * v)
      (β := v * (g (s₀ + ρ (-δ)) - v * ρ (-δ))) hvv fun t ht => by
        simp only [hφ, hG, hleft t ht]
        ring
  set Φ : ℝ ≃ₜ ℝ := SmoothReparam.homeomorph φ hφs hd htop hbot with hΦ
  have hΦa : ∀ t, Φ t = v * G t := fun t => rfl
  refine ⟨ρ, fun y => Φ.symm (v * y), hρ, hρid, hρδ, hGs,
    (SmoothReparam.contDiff_homeomorph_symm hφs hd htop hbot).comp
      (contDiff_const.mul contDiff_id), fun t => ?_, fun y => ?_⟩
  · show Φ.symm (v * G t) = t
    rw [← hΦa, Φ.symm_apply_apply]
  · show G (Φ.symm (v * y)) = y
    refine mul_left_cancel₀ hv0 ?_
    rw [← hΦa, Φ.apply_symm_apply]

end Skein.KRel
