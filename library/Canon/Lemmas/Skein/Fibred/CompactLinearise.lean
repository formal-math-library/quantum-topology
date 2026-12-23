/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Fibred.CompactIsotopy

/-!
# Linearising a map of `ℝ³` near a point by a compactly supported isotopy

A smooth map `ϑ` defined near the origin of `ℝ³`, which fixes the origin and whose derivative
there is the identity, is undone on a small ball by a compactly supported isotopy: for every
small `r > 0` some compactly supported isotopy ends at a map which carries `r⁻¹ ϑ (r x)` to `x`
for all `x` of norm at most `6`.

## Main results

* `Skein.Fibred.exists_contDiff_eqOn_closedBall`: a map which is smooth on a neighbourhood of
  the origin agrees on a small closed ball with a map which is smooth everywhere.
* `Skein.Fibred.exists_isCompactIsotopy_linearise_of_contDiff`: linearisation of a map which is
  smooth everywhere.
* `Skein.Fibred.exists_isCompactIsotopy_linearise`: linearisation of a map which is smooth near
  the origin.
-/

open Set Function Metric
open scoped ContDiff Topology NNReal

noncomputable section

namespace Skein.Fibred

open BallStandard

/-- A map which is smooth on an open neighbourhood `V` of the origin of `ℝ³` agrees, on some
closed ball around the origin which is contained in `V`, with a map which is smooth
everywhere. -/
theorem exists_contDiff_eqOn_closedBall {ϑ : E3 → E3} {V : Set E3} (hV : IsOpen V)
    (h0V : (0 : E3) ∈ V) (hϑ : ContDiffOn ℝ ∞ ϑ V) :
    ∃ ρ > 0, ∃ Θ : E3 → E3, ContDiff ℝ ∞ Θ ∧ closedBall (0 : E3) ρ ⊆ V ∧
      ∀ x ∈ closedBall (0 : E3) ρ, Θ x = ϑ x := by
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.1 hV 0 h0V
  let b : ContDiffBump (0 : E3) := ⟨ε / 3, ε / 2, by positivity, by linarith⟩
  have hbV : closedBall (0 : E3) (ε / 2) ⊆ V :=
    (closedBall_subset_ball (by linarith)).trans hεV
  refine ⟨ε / 3, by positivity, fun x => b x • ϑ x, ?_, ?_, ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun x => ?_
    by_cases hx : x ∈ V
    · exact b.contDiff.contDiffAt.smul (hϑ.contDiffAt (hV.mem_nhds hx))
    · have hx' : ε / 2 < ‖x‖ := by
        by_contra hcon
        exact hx (hbV (by simpa using not_lt.1 hcon))
      have hopen : IsOpen {y : E3 | ε / 2 < ‖y‖} := isOpen_lt continuous_const continuous_norm
      have h1 : (fun y => b y • ϑ y) =ᶠ[𝓝 x] fun _ => (0 : E3) := by
        filter_upwards [hopen.mem_nhds hx'] with y hy
        have : b y = 0 := b.zero_of_le_dist (by
          rw [dist_zero_right]
          exact le_of_lt hy)
        show b y • ϑ y = 0
        rw [this, zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq h1
  · exact (closedBall_subset_closedBall (by linarith)).trans hbV
  · intro x hx
    show b x • ϑ x = ϑ x
    rw [b.one_of_mem_closedBall hx, one_smul]

/-- **Linearisation of a smooth map.**  Let `Θ` be a smooth map of `ℝ³` with `Θ 0 = 0` and
derivative the identity at the origin.  For every small `r > 0` some compactly supported isotopy
ends at a map which carries `r⁻¹ Θ (r x)` to `x` for all `x` of norm at most `6`. -/
theorem exists_isCompactIsotopy_linearise_of_contDiff {Θ : E3 → E3} (hΘ : ContDiff ℝ ∞ Θ)
    (h0 : Θ 0 = 0) (hd : HasFDerivAt Θ (ContinuousLinearMap.id ℝ E3) 0) :
    ∃ r₀ > 0, ∀ r : ℝ, 0 < r → r ≤ r₀ → ∃ (D : ℝ → E3 → E3) (K : Set E3),
      IsCompactIsotopy D K ∧ ∀ x : E3, ‖x‖ ≤ 6 → D 1 (r⁻¹ • Θ (r • x)) = x := by
  have hΘd : Differentiable ℝ Θ := hΘ.differentiable (by simp)
  have hf0 : fderiv ℝ Θ 0 = ContinuousLinearMap.id ℝ E3 := hd.fderiv
  -- the cut-off
  let χ : ContDiffBump (0 : E3) := ⟨6, 12, by norm_num, by norm_num⟩
  have hχs : ContDiff ℝ ∞ (χ : E3 → ℝ) := χ.contDiff
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E3) 13).exists_bound_of_continuousOn
    ((hχs.continuous_fderiv (by simp)).continuousOn)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (mem_closedBall_self (by norm_num)))
  -- smallness
  set ε : ℝ := 1 / (2 * (1 + 13 * C)) with hε
  have hεpos : 0 < ε := by positivity
  have hεle : ε + C * (13 * ε) ≤ 1 / 2 := by
    rw [hε]
    have h1 : (0 : ℝ) < 1 + 13 * C := by positivity
    have h2 : 1 / (2 * (1 + 13 * C)) + C * (13 * (1 / (2 * (1 + 13 * C)))) = 1 / 2 := by
      field_simp
    exact h2.le
  have hcont : ContinuousAt (fderiv ℝ Θ) 0 := (hΘ.continuous_fderiv (by simp)).continuousAt
  obtain ⟨δ, hδ, hδΘ⟩ := Metric.continuousAt_iff.1 hcont ε hεpos
  refine ⟨δ / 14, by positivity, fun r hr hr₀ => ?_⟩
  -- the rescaled map and its derivative
  let ψ : E3 → E3 := fun x => r⁻¹ • Θ (r • x)
  have hψs : ContDiff ℝ ∞ ψ := (hΘ.comp (contDiff_const_smul r)).const_smul r⁻¹
  have hψd : ∀ x, HasFDerivAt ψ (fderiv ℝ Θ (r • x)) x := by
    intro x
    have h1 : HasFDerivAt (fun x : E3 => r • x) (r • ContinuousLinearMap.id ℝ E3) x :=
      (hasFDerivAt_id x).const_smul r
    have h2 : HasFDerivAt (fun x : E3 => Θ (r • x))
        ((fderiv ℝ Θ (r • x)).comp (r • ContinuousLinearMap.id ℝ E3)) x :=
      (hΘd (r • x)).hasFDerivAt.comp x h1
    have h3 := h2.const_smul r⁻¹
    refine h3.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, map_smul, smul_smul]
    rw [inv_mul_cancel₀ hr.ne', one_smul]
  let h : E3 → E3 := fun x => ψ x - x
  have hhs : ContDiff ℝ ∞ h := hψs.sub contDiff_id
  have hhd : ∀ x, fderiv ℝ h x = fderiv ℝ Θ (r • x) - fderiv ℝ Θ 0 := by
    intro x
    rw [hf0]
    exact ((hψd x).sub (hasFDerivAt_id x)).fderiv
  have hhbound : ∀ x : E3, ‖x‖ ≤ 13 → ‖fderiv ℝ h x‖ ≤ ε := by
    intro x hx
    have h1 : dist (r • x) 0 < δ := by
      rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      have : r * ‖x‖ ≤ δ / 14 * 13 := mul_le_mul hr₀ hx (norm_nonneg _) (by positivity)
      linarith
    have h2 := hδΘ h1
    rw [dist_eq_norm] at h2
    rw [hhd]
    exact h2.le
  have hh0 : h 0 = 0 := by
    show r⁻¹ • Θ (r • (0 : E3)) - 0 = 0
    simp [h0]
  have hhnorm : ∀ x : E3, ‖x‖ ≤ 13 → ‖h x‖ ≤ 13 * ε := by
    intro x hx
    have h1 := (convex_closedBall (0 : E3) 13).norm_image_sub_le_of_norm_fderiv_le (f := h)
      (fun y _ => (hhs.differentiable (by simp)) y)
      (fun y hy => hhbound y (by simpa using hy)) (mem_closedBall_self (by norm_num))
      (show x ∈ closedBall (0 : E3) 13 by simpa using hx)
    rw [hh0, sub_zero, sub_zero] at h1
    calc ‖h x‖ ≤ ε * ‖x‖ := h1
      _ ≤ ε * 13 := mul_le_mul_of_nonneg_left hx hεpos.le
      _ = 13 * ε := mul_comm _ _
  -- the perturbation of the identity
  let g : E3 → E3 := fun x => χ x • h x
  have hgs : ContDiff ℝ ∞ g := hχs.smul hhs
  have hgd : Differentiable ℝ g := hgs.differentiable (by simp)
  have hg0 : ∀ x : E3, 12 ≤ ‖x‖ → g x = 0 := by
    intro x hx
    have : χ x = 0 := χ.zero_of_le_dist (by
      rw [dist_zero_right]
      exact hx)
    show χ x • h x = 0
    rw [this, zero_smul]
  have hg' : ∀ x, ‖fderiv ℝ g x‖ ≤ 1 / 2 := by
    intro x
    by_cases hx : ‖x‖ ≤ 13
    · have h1 : fderiv ℝ g x = χ x • fderiv ℝ h x + (fderiv ℝ χ x).smulRight (h x) :=
        fderiv_fun_smul (hχs.differentiable (by simp) x) (hhs.differentiable (by simp) x)
      rw [h1]
      have h2 : ‖χ x • fderiv ℝ h x‖ ≤ ε := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg χ.nonneg]
        calc χ x * ‖fderiv ℝ h x‖ ≤ 1 * ε :=
              mul_le_mul χ.le_one (hhbound x hx) (norm_nonneg _) zero_le_one
          _ = ε := one_mul _
      have h3 : ‖(fderiv ℝ χ x).smulRight (h x)‖ ≤ C * (13 * ε) := by
        rw [ContinuousLinearMap.norm_smulRight_apply]
        exact mul_le_mul (hC x (by simpa using hx)) (hhnorm x hx) (norm_nonneg _) hC0
      exact (norm_add_le _ _).trans ((add_le_add h2 h3).trans hεle)
    · rw [not_le] at hx
      have h1 : g =ᶠ[𝓝 x] fun _ => (0 : E3) := by
        have hopen : IsOpen {y : E3 | 12 < ‖y‖} := isOpen_lt continuous_const continuous_norm
        filter_upwards [hopen.mem_nhds (show (12 : ℝ) < ‖x‖ by linarith)] with y hy
        exact hg0 y (le_of_lt hy)
      rw [h1.fderiv_eq, fderiv_const_apply, norm_zero]
      norm_num
  have hnn : ∀ x, ‖fderiv ℝ g x‖₊ ≤ (1 / 2 : ℝ≥0) := by
    intro x
    rw [← NNReal.coe_le_coe]
    simpa using hg' x
  have hlip : LipschitzWith (1 / 2 : ℝ≥0) g := lipschitzWith_of_nnnorm_fderiv_le hgd hnn
  -- the isotopy
  let H : ℝ → E3 → E3 := fun s x => x + Real.smoothTransition s • g x
  have hHs : ContDiff ℝ ∞ fun z : ℝ × E3 => H z.1 z.2 := by
    have h1 : ContDiff ℝ ∞ fun z : ℝ × E3 => g z.2 := hgs.comp contDiff_snd
    have h2 : ContDiff ℝ ∞ fun z : ℝ × E3 => Real.smoothTransition z.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    exact contDiff_snd.add (h2.smul h1)
  have hH0 : ∀ x, H 0 x = x := by
    intro x
    show x + Real.smoothTransition 0 • g x = x
    rw [Real.smoothTransition.zero, zero_smul, add_zero]
  have hinj : ∀ s, Injective (H s) := by
    intro s y y' hyy
    have hu0 : 0 ≤ Real.smoothTransition s := Real.smoothTransition.nonneg s
    have hu1 : Real.smoothTransition s ≤ 1 := Real.smoothTransition.le_one s
    have h' : y + Real.smoothTransition s • g y = y' + Real.smoothTransition s • g y' := hyy
    have h1 : y - y' = Real.smoothTransition s • (g y' - g y) := by
      rw [smul_sub]
      have := sub_eq_zero.2 h'
      rw [← sub_eq_zero]
      rw [← this]
      abel
    have h2 : ‖y - y'‖ ≤ 1 / 2 * ‖y - y'‖ := by
      have h3 := hlip.dist_le_mul y' y
      rw [dist_eq_norm, dist_eq_norm, ← norm_neg (y' - y), neg_sub] at h3
      calc ‖y - y'‖ = |Real.smoothTransition s| * ‖g y' - g y‖ := by
            rw [h1, norm_smul, Real.norm_eq_abs]
        _ ≤ 1 * ‖g y' - g y‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          rw [abs_of_nonneg hu0]
          exact hu1
        _ ≤ 1 / 2 * ‖y - y'‖ := by
          rw [one_mul]
          simpa using h3
    have h4 : ‖y - y'‖ = 0 := by
      have := norm_nonneg (y - y')
      linarith
    exact sub_eq_zero.1 (norm_eq_zero.1 h4)
  have hder : ∀ s x, Injective (fderiv ℝ (H s) x) := by
    intro s x
    have hu0 : 0 ≤ Real.smoothTransition s := Real.smoothTransition.nonneg s
    have hu1 : Real.smoothTransition s ≤ 1 := Real.smoothTransition.le_one s
    have hf : fderiv ℝ (H s) x =
        ContinuousLinearMap.id ℝ E3 + Real.smoothTransition s • fderiv ℝ g x :=
      ((hasFDerivAt_id x).add
        ((hgd x).hasFDerivAt.const_smul (Real.smoothTransition s))).fderiv
    rw [hf]
    refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    have hw' : w + Real.smoothTransition s • fderiv ℝ g x w = 0 := by simpa using hw
    have h1 : ‖w‖ ≤ 1 / 2 * ‖w‖ := by
      have h2 : w = -(Real.smoothTransition s • fderiv ℝ g x w) :=
        eq_neg_of_add_eq_zero_left hw'
      calc ‖w‖ = |Real.smoothTransition s| * ‖fderiv ℝ g x w‖ := by
            conv_lhs => rw [h2]
            rw [norm_neg, norm_smul, Real.norm_eq_abs]
        _ ≤ 1 * ‖fderiv ℝ g x w‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          rw [abs_of_nonneg hu0]
          exact hu1
        _ ≤ 1 / 2 * ‖w‖ := by
          rw [one_mul]
          exact ((fderiv ℝ g x).le_opNorm w).trans
            (mul_le_mul_of_nonneg_right (hg' x) (norm_nonneg _))
    have h3 : ‖w‖ = 0 := by
      have := norm_nonneg w
      linarith
    exact norm_eq_zero.1 h3
  have hsupp : ∀ s x, x ∉ closedBall (0 : E3) 12 → H s x = x := by
    intro s x hx
    have hx' : (12 : ℝ) ≤ ‖x‖ := by
      have : ¬ ‖x‖ ≤ 12 := by simpa using hx
      exact le_of_lt (not_le.1 this)
    show x + Real.smoothTransition s • g x = x
    rw [hg0 x hx', smul_zero, add_zero]
  have hH : IsCompactIsotopy H (closedBall (0 : E3) 12) :=
    isCompactIsotopy_of_injective hHs hH0 hinj hder (isCompact_closedBall _ _) hsupp
  refine ⟨fun s => invFun (H s), closedBall (0 : E3) 12, hH.symm, fun x hx => ?_⟩
  have hχ1 : χ x = 1 := χ.one_of_mem_closedBall (by simpa using hx)
  have e : r⁻¹ • Θ (r • x) = H 1 x := by
    show ψ x = x + Real.smoothTransition 1 • (χ x • (ψ x - x))
    rw [Real.smoothTransition.one, hχ1, one_smul, one_smul, add_sub_cancel]
  show invFun (H 1) (r⁻¹ • Θ (r • x)) = x
  rw [e]
  exact leftInverse_invFun (hinj 1) x

/-- (E-P2) **Linearisation.**  Let `ϑ` be smooth near the origin of `ℝ³`, with `ϑ 0 = 0` and
derivative the identity at the origin.  For every small `r > 0` some compactly supported isotopy
ends at a map which carries `r⁻¹ ϑ (r x)` to `x` for all `x` of norm at most `6`. -/
theorem exists_isCompactIsotopy_linearise {ϑ : E3 → E3} {V : Set E3} (hV : IsOpen V)
    (h0V : (0 : E3) ∈ V) (hϑ : ContDiffOn ℝ ∞ ϑ V) (h0 : ϑ 0 = 0)
    (hd : HasFDerivAt ϑ (ContinuousLinearMap.id ℝ E3) 0) :
    ∃ r₀ > 0, ∀ r : ℝ, 0 < r → r ≤ r₀ → ∃ (D : ℝ → E3 → E3) (K : Set E3),
      IsCompactIsotopy D K ∧ ∀ x : E3, ‖x‖ ≤ 6 → r • x ∈ V ∧ D 1 (r⁻¹ • ϑ (r • x)) = x := by
  obtain ⟨ρ, hρ, Θ, hΘ, hρV, hΘϑ⟩ := exists_contDiff_eqOn_closedBall hV h0V hϑ
  have hΘ0 : Θ 0 = 0 := by rw [hΘϑ 0 (mem_closedBall_self hρ.le), h0]
  have hΘd : HasFDerivAt Θ (ContinuousLinearMap.id ℝ E3) 0 := by
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [closedBall_mem_nhds (0 : E3) hρ] with x hx using hΘϑ x hx
  obtain ⟨r₁, hr₁, hlin⟩ := exists_isCompactIsotopy_linearise_of_contDiff hΘ hΘ0 hΘd
  refine ⟨min r₁ (ρ / 6), lt_min hr₁ (by positivity), fun r hr hr₀ => ?_⟩
  obtain ⟨D, K, hDK, hD⟩ := hlin r hr (hr₀.trans (min_le_left _ _))
  refine ⟨D, K, hDK, fun x hx => ?_⟩
  have hrx : r • x ∈ closedBall (0 : E3) ρ := by
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    have h1 : r * ‖x‖ ≤ ρ / 6 * 6 :=
      mul_le_mul (hr₀.trans (min_le_right _ _)) hx (norm_nonneg _) (by positivity)
    linarith
  refine ⟨hρV hrx, ?_⟩
  rw [← hΘϑ _ hrx]
  exact hD x hx

end Skein.Fibred
