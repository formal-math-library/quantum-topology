/-
The curvature of a solution with a large perturbation on a cylinder.
-/
import Canon.Lemmas.SeibergWitten.LargeField.CurvatureBarrier
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.SeibergWitten.LargeField.CurvatureBarrier.CurvatureExcessLeBarrier
import Canon.Lemmas.SeibergWitten.LargeField.CylinderCurvature.Basic

/-!
# The curvature of a solution on a cylinder

Let `(a, φ)` be a solution on a cylinder with the perturbation `r v - b` for large `r`.  If its
energy is at most a multiple of `r²`, its curvature is at most a multiple of `r`.  If moreover the
integral of `r (1 - |α|²)` near a time is bounded, the anti-self-dual part of the curvature is there
at most `r (1 - |α|²)` up to a multiple of `√r`.

## Main results

* `SeibergWitten.LargeField.exists_norm_antiSelfDual_le_of_integral_le`: the bound of the
  anti-self-dual part near a time.
* `SeibergWitten.LargeField.exists_norm_antiSelfDual_le`,
  `SeibergWitten.LargeField.exists_abs_starCurvature_path_le`: the same for all times, if the
  integrals of `r (1 - |α|²)` over all pieces of length one are bounded.
-/

open scoped Manifold ContDiff RealInnerProductSpace Matrix
open Set Quaternion Manifold MeasureTheory FurtherProofs.MonopoleKnot

noncomputable section

namespace SeibergWitten.LargeField

/-- A function of the time which is at least `W` at distance `δ` from the time `t₁` and small near
`t₁`. -/
theorem exists_time_barrier {r W : ℝ} (hr : 0 ≤ r) (hW : 0 ≤ W) (t₁ δ : ℝ) :
    ∃ x : ℝ → ℝ, ContDiff ℝ ∞ x ∧ (∀ t, 0 ≤ x t) ∧ (∀ t, deriv (deriv x) t ≤ r / 4 * x t) ∧
      (∀ t, δ ≤ |t - t₁| → W ≤ x t) ∧
      ∀ t, x t ≤ 2 * W * Real.exp (-(√r / 2 * (δ - |t - t₁|))) := by
  set E₁ : ℝ → ℝ := fun t => Real.exp (√r / 2 * (t - t₁ - δ))
  set E₂ : ℝ → ℝ := fun t => Real.exp (-(√r / 2 * (t - t₁ + δ)))
  have h (a b : ℝ) : deriv (fun t => a * E₁ t + b * E₂ t) =
      fun t => a * (√r / 2) * E₁ t + b * -(√r / 2) * E₂ t := by
    funext t
    have h1 := ((((hasDerivAt_id t).sub_const t₁).sub_const δ).const_mul (√r / 2)).exp
    have h2 := ((((hasDerivAt_id t).sub_const t₁).add_const δ).const_mul (√r / 2)).neg.exp
    refine ((h1.const_mul a).add (h2.const_mul b)).deriv.trans ?_
    simp only [id, Pi.neg_apply, E₁, E₂]
    ring
  have hE₁ (t : ℝ) : 0 < E₁ t := Real.exp_pos _
  have hE₂ (t : ℝ) : 0 < E₂ t := Real.exp_pos _
  refine ⟨fun t => W * E₁ t + W * E₂ t, by fun_prop, fun t => ?_, fun t => ?_, fun t ht => ?_,
    fun t => ?_⟩
  · have := hE₁ t
    have := hE₂ t
    positivity
  · rw [h, h]
    have h1 := Real.sq_sqrt hr
    refine le_of_eq ?_
    linear_combination (W * E₁ t + W * E₂ t) / 4 * h1
  · rcases le_abs.1 ht with h1 | h1
    · have h2 : 1 ≤ E₁ t := Real.one_le_exp (mul_nonneg (by positivity) (by linarith))
      linarith [mul_le_mul_of_nonneg_left h2 hW, mul_nonneg hW (hE₂ t).le]
    · have h2 : 1 ≤ E₂ t := Real.one_le_exp (by
        rw [← mul_neg]
        exact mul_nonneg (by positivity) (by linarith))
      linarith [mul_le_mul_of_nonneg_left h2 hW, mul_nonneg hW (hE₁ t).le]
  · have h1 : E₁ t ≤ Real.exp (-(√r / 2 * (δ - |t - t₁|))) := by
      rw [← mul_neg]
      simp only [E₁]
      gcongr
      linarith [le_abs_self (t - t₁)]
    have h2 : E₂ t ≤ Real.exp (-(√r / 2 * (δ - |t - t₁|))) := by
      simp only [E₂]
      gcongr
      linarith [neg_abs_le (t - t₁)]
    linarith [mul_le_mul_of_nonneg_left h1 hW, mul_le_mul_of_nonneg_left h2 hW]

/-- A multiple of `r` times an exponential function of the fourth root of `r` is small. -/
theorem mul_exp_le_one {D L r ρ : ℝ} (hL : 0 < L) (hr : 0 < r) (hρ0 : 0 ≤ ρ) (hρ : ρ ^ 2 * √r = L)
    (h : D * 20643840 / L ^ 4 ≤ r) : 2 * (D * r) * Real.exp (-(√r / 2 * ρ)) ≤ 1 := by
  have hq : √r ^ 2 = r := Real.sq_sqrt hr.le
  have h1 := Real.pow_div_factorial_le_exp (√r / 2 * ρ) (by positivity) 8
  have h2 : (√r / 2 * ρ) ^ 8 / (Nat.factorial 8 : ℝ) = r ^ 2 * L ^ 4 / 10321920 := by
    rw [← hρ, ← hq]
    norm_num [Nat.factorial]
    ring
  rw [h2] at h1
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
  refine le_trans ?_ h1
  rw [div_le_iff₀ (by positivity)] at h
  have h3 := mul_le_mul_of_nonneg_left h hr.le
  linarith

/-- A set of bounds which can be halved up to a constant contains small bounds. -/
theorem sInf_le_of_half_add_mem {S : Set ℝ} {c : ℝ} (hS : S.Nonempty) (h0 : ∀ M ∈ S, 0 ≤ M)
    (h : ∀ M ∈ S, M / 2 + c ∈ S) : sInf S ≤ 2 * c := by
  have h2 : 2 * (sInf S - c) ≤ sInf S := le_csInf hS fun M hM => by
    linarith [csInf_le ⟨0, h0⟩ (h M hM)]
  linarith

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v b : Y → Fin 3 → ℝ} [CompactSpace Y] [T2Space Y]
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
  (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)

variable [MeasurableSpace Y] [BorelSpace Y]

include hdir hn hv hv1 hb in
/-- **The local bound of the excess**: it is of the order of `√r` at a time if it is at most `D r`
everywhere and the integral of `r (1 - |α|²)` near this time is bounded. -/
theorem exists_curvatureExcess_le_of_integral_le {D : ℝ} (hD : 0 ≤ D) (E : ℝ) :
    ∃ κ, 0 < κ ∧ ∀ r, κ ≤ r → ∀ z B, IsPath he u v b r z → (∀ t y, ‖(z t).2 y‖ ≤ B) →
    (∀ t y, curvatureExcess he u v r z t y ≤ D * r) → ∀ t₀, ∫ t in (t₀ - 2)..(t₀ + 2), ∫ y,
      r * (1 - ‖alphaPath he u v z t y‖ ^ 2) ∂frameVolume e ≤ E → ∀ y,
        curvatureExcess he u v r z t₀ y ≤ κ * √r := by
  obtain ⟨l, hl, hN⟩ := exists_norm_sq_spinor_le (he := he) hdir hn hv hv1 hb
  obtain ⟨p, L, hp, hL, h⟩ := exists_curvatureExcess_le_eighth (he := he) hdir hn hv hv1 hb
    (E + l * (frameVolume e).real univ * 4)
  refine ⟨4 * p + 16 * D * L + D * 20643840 / L ^ 4, by positivity,
    fun r hr z B hz hB hw t₀ hE y => ?_⟩
  have p1 : 0 ≤ 16 * D * L := by positivity
  have p2 : 0 ≤ D * 20643840 / L ^ 4 := by positivity
  have hr0 : 0 < r := by linarith
  have hq0 : 0 < √r := Real.sqrt_pos.2 hr0
  obtain ⟨hρ1, h⟩ := h r (by linarith)
  have hρ2 : √(L / √r) ^ 2 * √r = L := by
    rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hq0.ne']
  set ρ := √(L / √r)
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have hf : Continuous fun q : ℝ × Y => r * (1 - ‖alphaPath he u v z q.1 q.2‖ ^ 2) :=
    continuous_const.mul (continuous_const.sub (isSmoothFunctionFamily_norm_sq
      (isSmoothFunctionFamily_alphaPath (he := he) hdir hv hz.smooth)).continuous)
  set C := 4 * p + 16 * D * L
  set S := {M : ℝ | 0 ≤ M ∧ ∀ t, |t - t₀| ≤ 2 → ∀ y,
    curvatureExcess he u v r z t y * (2 - |t - t₀|) ^ 2 ≤ M}
  have hS : S.Nonempty := ⟨D * r * 4, by positivity, fun t ht y => by
    have h1 : (2 - |t - t₀|) ^ 2 ≤ 4 := by nlinarith [abs_nonneg (t - t₀)]
    calc curvatureExcess he u v r z t y * (2 - |t - t₀|) ^ 2
        ≤ D * r * (2 - |t - t₀|) ^ 2 := by gcongr; exact hw t y
      _ ≤ D * r * 4 := by gcongr⟩
  have h1 (M : ℝ) (hM : M ∈ S) : M / 2 + C * √r ∈ S := by
    have hM0 := hM.1
    refine ⟨by positivity, fun t₁ ht₁ y => ?_⟩
    set d := 2 - |t₁ - t₀|
    have hd0 : 0 ≤ d := by simp only [d]; linarith
    have hd2 : d ≤ 2 := by simp only [d]; linarith [abs_nonneg (t₁ - t₀)]
    rcases le_or_gt d (4 * ρ) with hd | hd
    · have h2 : curvatureExcess he u v r z t₁ y * d ^ 2 ≤ D * r * (4 * ρ) ^ 2 := by
        calc curvatureExcess he u v r z t₁ y * d ^ 2 ≤ D * r * d ^ 2 := by gcongr; exact hw t₁ y
          _ ≤ D * r * (4 * ρ) ^ 2 := by gcongr
      have h3 : D * r * (4 * ρ) ^ 2 = 16 * D * L * √r := by
        rw [← hρ2]
        nth_rewrite 1 [← Real.sq_sqrt hr0.le]
        ring
      have h4 : 0 ≤ 4 * p * √r := by positivity
      simp only [C]
      linarith
    · have hd1 : 0 < d := by linarith
      obtain ⟨x, hx, hx0, hx2, hxW, hxe⟩ :=
        exists_time_barrier hr0.le (by positivity : 0 ≤ D * r) t₁ (d / 2)
      have key := h z B (D * r) (4 * M / d ^ 2) x hz hB (by positivity) hx hx0 hx2 hw
        (fun t y => ?_) t₁ (fun s hs => ?_) ?_ y
      · have h2 := mul_le_mul_of_nonneg_right key (sq_nonneg d)
        have h3 : (4 * M / d ^ 2 / 8 + p * √r) * d ^ 2 = M / 2 + p * √r * d ^ 2 := by
          field_simp
          ring
        have h4 : p * √r * d ^ 2 ≤ p * √r * 2 ^ 2 := by gcongr
        have h5 : 0 ≤ 16 * D * L * √r := by positivity
        simp only [C]
        linarith
      · rcases le_or_gt (d / 2) |t - t₁| with h2 | h2
        · exact le_max_of_le_right ((hw t y).trans (hxW t h2))
        · have h3 : |t - t₀| ≤ |t - t₁| + |t₁ - t₀| := abs_sub_le t t₁ t₀
          have h4 : d / 2 ≤ 2 - |t - t₀| := by simp only [d] at h2 ⊢; linarith
          refine le_max_of_le_left ((le_div_iff₀ (by positivity)).2 ?_)
          rcases le_total (curvatureExcess he u v r z t y) 0 with h5 | h5
          · linarith [mul_nonneg (neg_nonneg.2 h5) (sq_nonneg d)]
          · have h6 : curvatureExcess he u v r z t y * (d / 2) ^ 2 ≤
                curvatureExcess he u v r z t y * (2 - |t - t₀|) ^ 2 := by gcongr
            linarith [hM.2 t (by linarith) y]
      · have h2 : |s - t₁| ≤ ρ := abs_sub_le_iff.2 ⟨by linarith [hs.2], by linarith [hs.1]⟩
        refine (hxe s).trans (le_trans ?_ (mul_exp_le_one (D := D) hL hr0 hρ0 hρ2 (by linarith)))
        gcongr
        linarith
      · have h2 := abs_le.1 (show |t₁ - t₀| ≤ 2 - 4 * ρ by simp only [d] at hd; linarith)
        refine (integral_le_add_of_subset he (c := t₀ - 2) (d := t₀ + 2) (l := l) hf (by linarith)
          (by linarith) (by linarith) hl.le fun t y => ?_).trans (by linarith)
        have h3 := norm_sq_spinor_eq (he := he) (u := u) (z := z) hn hv1 t y
        have h4 := mul_le_mul_of_nonneg_left (hN r hr0 z B hz hB t y) hr0.le
        rw [mul_one_add, mul_div_cancel₀ _ hr0.ne', h3] at h4
        linarith [mul_nonneg hr0.le (sq_nonneg ‖betaPath he u v z t y‖)]
  have h3 := sInf_le_of_half_add_mem hS (fun M hM => hM.1) h1
  have h4 : curvatureExcess he u v r z t₀ y * 4 ≤ sInf S := le_csInf hS fun M hM => by
    have h5 := hM.2 t₀ (by simp) y
    norm_num at h5
    linarith
  have h5 : 0 ≤ D * 20643840 / L ^ 4 * √r := by positivity
  have h6 : 0 ≤ C * √r := by positivity
  linarith

omit [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] in
include hn hv1 hb in
/-- The excess is bounded by the curvature along the slices and by the spinor. -/
theorem exists_curvatureExcess_le_add : ∃ K, 0 ≤ K ∧ ∀ r, 1 ≤ r → ∀ z, IsPath he u v b r z →
    ∀ t y F, (∀ k, |MonopoleFloer.starCurvature he u (z t).1 y k| ≤ F) →
      curvatureExcess he u v r z t y ≤ 4 * F + K * r * (1 + ‖(z t).2 y‖ ^ 2) := by
  obtain ⟨K, hK, hbK⟩ := exists_norm_le_of_continuous fun _ : Unit => hb.continuous
  refine ⟨2 * K + 6, by positivity, fun r hr z hz t y F hF => ?_⟩
  have h1 (k : Fin 3) : |antiSelfDual he u (fun t => (z t).1) t y k| ≤
      2 * F + r * (‖(z t).2 y‖ ^ 2 + 1) + K := by
    have h2 := abs_le.1 (abs_deriv_add_starCurvature_le hn hv1 (by linarith) (hz.isPathAt t y) k)
    have h3 := abs_le.1 (hF k)
    have h4 := hbK () y
    rw [antiSelfDual]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have h2 := curvatureExcess_le_of_abs_le (v := v) hn hv1 hr h1
  have h3 : K ≤ K * r := le_mul_of_one_le_right hK hr
  have h4 : 0 ≤ K * r * ‖(z t).2 y‖ ^ 2 := by positivity
  linarith

include hdir hn hv hv1 hb in
/-- **The bound of the excess** is of the order of `√r`. -/
theorem exists_curvatureExcess_le (E : ℝ) : ∃ κ, 0 < κ ∧ ∀ r, κ ≤ r → ∀ z B,
    IsPath he u v b r z → (∀ t y, ‖(z t).2 y‖ ≤ B) →
    (∀ t y k, |MonopoleFloer.starCurvature he u (z t).1 y k| ≤ B) →
    (∀ s, ∫ t in s..(s + 1), ∫ y, r * (1 - ‖alphaPath he u v z t y‖ ^ 2) ∂frameVolume e ≤ E) →
    ∀ t y, curvatureExcess he u v r z t y ≤ κ * √r := by
  obtain ⟨l, hl, hN⟩ := exists_norm_sq_spinor_le (he := he) hdir hn hv hv1 hb
  obtain ⟨K, hK, hwK⟩ := exists_curvatureExcess_le_add (he := he) hn hv1 hb
  obtain ⟨κ, L, hκ, hL, h⟩ := exists_curvatureExcess_le_eighth (he := he) hdir hn hv hv1 hb
    (E + l * (frameVolume e).real univ)
  refine ⟨2 * κ + 1, by positivity, fun r hr z B hz hB hF hE t y => ?_⟩
  have hr0 : 0 < r := by linarith
  obtain ⟨hρ, h⟩ := h r (by linarith)
  have hρ0 := Real.sqrt_nonneg (L / √r)
  have hf : Continuous fun q : ℝ × Y => r * (1 - ‖alphaPath he u v z q.1 q.2‖ ^ 2) :=
    continuous_const.mul (continuous_const.sub (isSmoothFunctionFamily_norm_sq
      (isSmoothFunctionFamily_alphaPath (he := he) hdir hv hz.smooth)).continuous)
  set S := {M : ℝ | 0 ≤ M ∧ ∀ t y, curvatureExcess he u v r z t y ≤ M}
  have hS : S.Nonempty := ⟨4 * |B| + K * r * (1 + B ^ 2), by positivity, fun t y => by
    refine (hwK r (by linarith) z hz t y |B| fun k => (hF t y k).trans (le_abs_self B)).trans ?_
    gcongr
    exact hB t y⟩
  have h1 : sInf S ≤ 2 * (κ * √r) := sInf_le_of_half_add_mem hS (fun M hM => hM.1) fun M hM => by
    refine ⟨by linarith [hM.1, mul_nonneg hκ.le (Real.sqrt_nonneg r)], fun t y => ?_⟩
    refine (h z B M M (fun _ => 0) hz hB hM.1 contDiff_const (fun _ => le_rfl) (by simp) hM.2
      (fun t y => le_max_of_le_left (hM.2 t y)) t (fun _ _ => zero_le_one) ?_ y).trans
        (by linarith [hM.1])
    refine (integral_le_add_of_subset he (c := t - √(L / √r)) (d := t - √(L / √r) + 1) (l := l) hf
      le_rfl (by linarith) (by linarith) hl.le fun t y => ?_).trans
        (by linarith [hE (t - √(L / √r))])
    have h3 := norm_sq_spinor_eq (he := he) (u := u) (z := z) hn hv1 t y
    have h4 := mul_le_mul_of_nonneg_left (hN r hr0 z B hz hB t y) hr0.le
    rw [mul_one_add, mul_div_cancel₀ _ hr0.ne', h3] at h4
    linarith [mul_nonneg hr0.le (sq_nonneg ‖betaPath he u v z t y‖)]
  have h2 : curvatureExcess he u v r z t y ≤ sInf S := le_csInf hS fun M hM => hM.2 t y
  linarith [Real.sqrt_nonneg r]

include hdir hn hv hv1 hb in
/-- **The anti-self-dual curvature of a solution** on a cylinder. -/
theorem exists_norm_antiSelfDual_le (E : ℝ) : ∃ κ, 0 < κ ∧ ∀ r, κ ≤ r → ∀ z B,
    IsPath he u v b r z → (∀ t y, ‖(z t).2 y‖ ≤ B) →
    (∀ t y k, |MonopoleFloer.starCurvature he u (z t).1 y k| ≤ B) →
    (∀ s, ∫ t in s..(s + 1), ∫ y, r * (1 - ‖alphaPath he u v z t y‖ ^ 2) ∂frameVolume e ≤ E) →
    ∀ t y, ‖imQ (antiSelfDual he u (fun t => (z t).1) t y)‖ ≤
      (r + κ * √r) * (1 - ‖alphaPath he u v z t y‖ ^ 2) + κ := by
  obtain ⟨l, hl, hN⟩ := exists_norm_sq_spinor_le (he := he) hdir hn hv hv1 hb
  obtain ⟨p, hp, h₁⟩ := exists_curvatureExcess_le_barrier (he := he) hdir hn hv hv1 hb
  obtain ⟨q, hq, h₂⟩ := exists_curvatureExcess_le (he := he) hdir hn hv hv1 hb E
  refine ⟨2 * (3 * q + 1 + 3 * q * p + p) + 4 * l ^ 2 + q + 1, by positivity,
    fun r hr z B hz hB hF hE t y => ?_⟩
  have hr1 : 1 ≤ r := by linarith [sq_nonneg l, mul_pos hq hp]
  have hr0 : 0 < r := by linarith
  have h2 := h₂ r (by linarith [sq_nonneg l, mul_pos hq hp]) z B hz hB hF hE
  have h3 := h₁ r (by linarith [sq_nonneg l, mul_pos hq hp]) z B (q * √r) (q * √r) (fun _ => 0) hz
    hB (by positivity) contDiff_const (fun _ => le_rfl) (by simp) h2
    (fun t y => le_max_of_le_left (h2 t y)) t y
  have h4 : ‖imQ (antiSelfDual he u (fun t => (z t).1) t y)‖ ≤
      smoothNorm (fun t y => imQ (antiSelfDual he u (fun t => (z t).1) t y)) t y :=
    Real.le_sqrt_of_sq_le (by linarith)
  refine h4.trans ?_
  rw [curvatureExcess] at h3
  have h5 : 0 ≤ 2 * r * ‖betaPath he u v z t y‖ ^ 2 := by positivity
  have h6 : -(l / r) ≤ 1 - ‖alphaPath he u v z t y‖ ^ 2 := by
    have h1 := norm_sq_spinor_eq (he := he) (u := u) (z := z) hn hv1 t y
    linarith [hN r hr0 z B hz hB t y, sq_nonneg ‖betaPath he u v z t y‖]
  have hS2 : √r ^ 2 = r := Real.sq_sqrt hr0.le
  have hS1 : 1 ≤ √r := Real.one_le_sqrt.2 hr1
  have hSl : 2 * l ≤ √r := Real.le_sqrt_of_sq_le (by linarith [mul_pos hq hp])
  have h7 : √r * (l / r) ≤ 1 / 2 := by
    rw [mul_div_assoc', div_le_iff₀ hr0]
    linarith [mul_le_mul_of_nonneg_left hSl (Real.sqrt_nonneg r)]
  have h8 : √r * (p / r) ≤ p := by
    rw [mul_div_assoc', div_le_iff₀ hr0]
    have : √r ≤ r := (le_self_pow₀ hS1 two_ne_zero).trans_eq hS2
    linarith [mul_le_mul_of_nonneg_right this hp.le]
  have h9 := mul_le_mul_of_nonneg_left h6 (Real.sqrt_nonneg r)
  have h10 := mul_le_mul_of_nonneg_left h8 hq.le
  have h11 : -(1 / 2) ≤ √r * (1 - ‖alphaPath he u v z t y‖ ^ 2) := by linarith
  have h12 := mul_le_mul_of_nonneg_left h11
    (by positivity : 0 ≤ 3 * q + 1 + 6 * q * p + 2 * p + 4 * l ^ 2 + q + 1)
  linarith [sq_nonneg l]

include hdir hn hv hv1 hb in
/-- **The curvature along the slices** of a solution on a cylinder, if the integral of
`r (1 - |α|²)` is bounded. -/
theorem exists_abs_starCurvature_path_le (E : ℝ) : ∃ κ, 0 < κ ∧ ∀ r, κ ≤ r → ∀ z B,
    IsPath he u v b r z → (∀ t y, ‖(z t).2 y‖ ≤ B) →
    (∀ t y k, |MonopoleFloer.starCurvature he u (z t).1 y k| ≤ B) →
    (∀ s, ∫ t in s..(s + 1), ∫ y, r * (1 - ‖alphaPath he u v z t y‖ ^ 2) ∂frameVolume e ≤ E) →
    ∀ t y k, |MonopoleFloer.starCurvature he u (z t).1 y k| ≤ κ * r := by
  obtain ⟨p, hp, h₁⟩ := exists_abs_starCurvature_le_add (he := he) hdir hn hv hv1 hb
  obtain ⟨q, hq, h₂⟩ := exists_curvatureExcess_le (he := he) hdir hn hv hv1 hb E
  refine ⟨p + q + 1, by positivity, fun r hr z B hz hB hF hE t y k => ?_⟩
  have h3 := h₂ r (by linarith) z B hz hB hF hE t y
  have h4 : q * √r ≤ q * r := by
    gcongr
    exact (le_self_pow₀ (Real.one_le_sqrt.2 (by linarith)) two_ne_zero).trans_eq
      (Real.sq_sqrt (by linarith))
  linarith [h₁ r (by linarith) z B hz hB t y k]

include hdir hn hv hv1 hb in
/-- **The anti-self-dual curvature of a solution** at a time `t₀`, if the integral of
`r (1 - |α|²)` near this time is bounded. -/
theorem exists_norm_antiSelfDual_le_of_integral_le {D : ℝ} (hD : 0 ≤ D) (E : ℝ) :
    ∃ κ, 0 < κ ∧ ∀ r, κ ≤ r → ∀ z B, IsPath he u v b r z → (∀ t y, ‖(z t).2 y‖ ≤ B) →
    (∀ t y k, |MonopoleFloer.starCurvature he u (z t).1 y k| ≤ D * r) → ∀ t₀,
    ∫ t in (t₀ - 2)..(t₀ + 2), ∫ y, r * (1 - ‖alphaPath he u v z t y‖ ^ 2) ∂frameVolume e ≤ E →
    ∀ y, ‖imQ (antiSelfDual he u (fun t => (z t).1) t₀ y)‖ ≤
      r * (1 - ‖alphaPath he u v z t₀ y‖ ^ 2) + κ * √r := by
  obtain ⟨l, hl, hN⟩ := exists_norm_sq_spinor_le (he := he) hdir hn hv hv1 hb
  obtain ⟨K, hK, hwK⟩ := exists_curvatureExcess_le_add (he := he) hn hv1 hb
  obtain ⟨q, hq, h⟩ := exists_curvatureExcess_le_of_integral_le (he := he) hdir hn hv hv1 hb
    (by positivity : 0 ≤ 4 * D + 3 * K) E
  refine ⟨q + l + 1, by positivity, fun r hr z B hz hB hF t₀ hE y => ?_⟩
  have hr0 : 0 < r := by linarith
  have h1 (t : ℝ) (y : Y) : curvatureExcess he u v r z t y ≤ (4 * D + 3 * K) * r := by
    have h2 := hwK r (by linarith) z hz t y (D * r) (hF t y)
    have h3 : l / r ≤ 1 := (div_le_one hr0).2 (by linarith)
    have h4 := mul_le_mul_of_nonneg_left ((hN r hr0 z B hz hB t y).trans (add_le_add le_rfl h3))
      (by positivity : 0 ≤ K * r)
    linarith
  have h2 := h r (by linarith) z B hz hB h1 t₀ hE y
  have h3 : ‖imQ (antiSelfDual he u (fun t => (z t).1) t₀ y)‖ ≤
      smoothNorm (fun t y => imQ (antiSelfDual he u (fun t => (z t).1) t y)) t₀ y :=
    Real.le_sqrt_of_sq_le (by linarith)
  rw [curvatureExcess] at h2
  have h4 : 0 ≤ 2 * r * ‖betaPath he u v z t₀ y‖ ^ 2 := by positivity
  have h5 : 0 ≤ √r * ‖alphaPath he u v z t₀ y‖ ^ 2 := by positivity
  have h6 : 0 ≤ l * √r := by positivity
  linarith

end SeibergWitten.LargeField
