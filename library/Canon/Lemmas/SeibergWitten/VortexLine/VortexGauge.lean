/-
Changes of gauge that bring a solution in a tube near the radial vortex.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.Phase
import Canon.Lemmas.SeibergWitten.VortexLine.RadialGauge

/-!
# Gauges near the radial vortex

A change of gauge brings the connection in the plane near that of the radial vortex if its covariant
derivatives are small, for the difference of the two connections. Two such changes of gauge that are
near each other are glued by a function with values between zero and one.

## Main definition

* `SeibergWitten.VortexLine.IsVortexGauge`: the changes of gauge.

## Main results

* `SeibergWitten.VortexLine.IsVortexGauge.glue`: gluing.
* `SeibergWitten.VortexLine.IsVortexGauge.norm_plane_le`,
  `SeibergWitten.VortexLine.IsVortexGauge.norm_line_le`: the connection after the change of gauge.
-/

open Complex SeibergWitten.PlaneVortex StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff Topology

noncomputable section

namespace SeibergWitten.VortexLine

variable {t : ℝ} {g : ℂ → ℝ} {ν : ℝ → ℝ} {μ : ℝ → ℂ} {s : ℝ → ℂ → ℝ} {q : ℝ → ℂ → ℂ}
  {δ B : ℝ} {c c' : ℝ × ℂ → ℂ} {z : ℂ}

theorem norm_flow_le_mul_norm (ν : ℝ) (μ z : ℂ) : ‖flow ν μ z‖ ≤ (‖ν‖ + ‖μ‖) * ‖z‖ := by
  rw [flow, add_mul]
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_mul, norm_mul, norm_mul, norm_I, one_mul, norm_conj, norm_real]

/-- At the given point the change of gauge `c` brings the connection in the plane near that of the
radial vortex, and the connection along the line is bounded. -/
structure IsVortexGauge (g : ℂ → ℝ) (ν : ℝ → ℝ) (μ : ℝ → ℂ) (s : ℝ → ℂ → ℝ) (q : ℝ → ℂ → ℂ)
    (δ B : ℝ) (c : ℝ × ℂ → ℂ) (t : ℝ) (z : ℂ) : Prop where
  contDiffAt : ContDiffAt ℝ ∞ c (t, z)
  norm_eq_one : ‖c (t, z)‖ = 1
  norm_fderiv_plane_le (w : ℂ) (hw : ‖w‖ = 1) : ‖fderiv ℝ c (t, z) (0, w) +
    I * (conj w * (q t z - realConnection g z)).re * c (t, z)‖ ≤ δ
  norm_fderiv_line_le : ‖fderiv ℝ c (t, z) (1, flow (ν t) (μ t) z) + I * s t z * c (t, z)‖ ≤ B

namespace IsVortexGauge

variable (h : IsVortexGauge g ν μ s q δ B c t z)
include h

theorem mono {δ' B' : ℝ} (hδ : δ ≤ δ') (hB : B ≤ B') : IsVortexGauge g ν μ s q δ' B' c t z :=
  ⟨h.contDiffAt, h.norm_eq_one, fun w hw => (h.norm_fderiv_plane_le w hw).trans hδ,
    h.norm_fderiv_line_le.trans hB⟩

theorem congr_of_eventuallyEq (h' : c' =ᶠ[𝓝 (t, z)] c) : IsVortexGauge g ν μ s q δ B c' t z where
  contDiffAt := h.contDiffAt.congr_of_eventuallyEq h'
  norm_eq_one := by rw [h'.eq_of_nhds, h.norm_eq_one]
  norm_fderiv_plane_le w hw := by
    rw [h'.eq_of_nhds, h'.fderiv_eq]
    exact h.norm_fderiv_plane_le w hw
  norm_fderiv_line_le := by
    rw [h'.eq_of_nhds, h'.fderiv_eq]
    exact h.norm_fderiv_line_le

/-- **Gluing** of changes of gauge. -/
theorem glue (h' : IsVortexGauge g ν μ s q δ B c' t z) {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχ0 : 0 ≤ χ z) (hχ1 : χ z ≤ 1) {ε L : ℝ} (hε : ‖c (t, z) - c' (t, z)‖ ≤ ε) (hε' : ε ≤ 1 / 2)
    (hL : ‖fderiv ℝ χ z‖ ≤ L) : IsVortexGauge g ν μ s q (2 * (δ + L * ε))
      (2 * (B + L * ‖flow (ν t) (μ t) z‖ * ε)) (fun p => ((1 - χ p.2) * c p + χ p.2 * c' p) /
        ‖(1 - χ p.2) * c p + χ p.2 * c' p‖) t z := by
  have hχs : ContDiffAt ℝ ∞ (fun p : ℝ × ℂ => χ p.2) (t, z) :=
    (hχ.comp contDiff_snd).contDiffAt
  have hχc : ContDiffAt ℝ ∞ (fun p : ℝ × ℂ => (χ p.2 : ℂ)) (t, z) :=
    ofRealCLM.contDiff.contDiffAt.comp (t, z) hχs
  have hχd (v : ℝ × ℂ) : ‖fderiv ℝ (fun p : ℝ × ℂ => χ p.2) (t, z) v‖ ≤ L * ‖v.2‖ := by
    have h1 : HasFDerivAt (fun p : ℝ × ℂ => χ p.2) _ (t, z) := HasFDerivAt.comp (f := Prod.snd)
      (t, z) (hχ.differentiable (by simp) z).hasFDerivAt hasFDerivAt_snd
    rw [h1.fderiv]
    exact ((fderiv ℝ χ z).le_opNorm v.2).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hε
  have hglue {v : ℝ × ℂ} {A δ : ℝ} := norm_fderiv_glue_le (χ := fun p : ℝ × ℂ => χ p.2)
    (v := v) (A := A) (δ := δ) (h.contDiffAt.differentiableAt (by simp))
      (h'.contDiffAt.differentiableAt (by simp)) (hχs.differentiableAt (by simp)) h.norm_eq_one
        hχ0 hχ1 hε hε'
  have hn : (1 - χ z) * c (t, z) + χ z * c' (t, z) ≠ 0 :=
    norm_pos_iff.1 (one_half_pos.trans_le (hglue (v := 0) (A := 0) (δ := 0) (by simp) (by simp)).1)
  refine ⟨contDiffAt_phase (((contDiffAt_const.sub hχc).mul h.contDiffAt).add
    (hχc.mul h'.contDiffAt)) hn, ?_, fun w hw => (hglue (h.norm_fderiv_plane_le w hw)
      (h'.norm_fderiv_plane_le w hw)).2.trans ?_, (hglue h.norm_fderiv_line_le
        h'.norm_fderiv_line_le).2.trans ?_⟩
  · rw [norm_div, norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hn)]
  · have h1 := hχd (0, w)
    rw [hw, mul_one] at h1
    gcongr
  · have h1 := hχd (1, flow (ν t) (μ t) z)
    gcongr

/-- The sum of the derivative of the change of gauge and of the difference of the connections. -/
theorem norm_wirtingerBar_add_le : ‖2 * wirtingerBar (fun w => c (t, w)) z +
    I * (q t z - realConnection g z) * c (t, z)‖ ≤ 2 * δ := by
  have h1 (w : ℂ) : fderiv ℝ (fun w => c (t, w)) z w = fderiv ℝ c (t, z) (0, w) :=
    (fderiv_apply_pair (f := fun t w => c (t, w))
      (h.contDiffAt.differentiableAt (by simp)) w).1.symm
  set x : ℂ := q t z - realConnection g z with hx
  have h2 : 2 * wirtingerBar (fun w => c (t, w)) z + I * x * c (t, z) =
      (fderiv ℝ c (t, z) (0, 1) + I * (conj 1 * x).re * c (t, z)) +
        I * (fderiv ℝ c (t, z) (0, I) + I * (conj I * x).re * c (t, z)) := by
    rw [wirtingerBar, h1, h1]
    simp only [map_one, one_mul, conj_I, neg_mul, neg_re, I_mul_re, neg_neg]
    linear_combination (-I * c (t, z)) * re_add_im x
  rw [h2, two_mul]
  refine (norm_add_le _ _).trans (add_le_add (h.norm_fderiv_plane_le 1 norm_one) ?_)
  rw [norm_mul, norm_I, one_mul]
  exact h.norm_fderiv_plane_le I norm_I

omit h in
/-- The connection in the plane after the change of gauge. -/
theorem norm_plane_le {c : ℝ → ℂ → ℂ}
    (h : IsVortexGauge g ν μ s q δ B (fun p => c p.1 p.2) t z) :
    ‖q t z - 2 * I * conj (c t z) * wirtingerBar (c t) z - realConnection g z‖ ≤ 2 * δ := by
  have h1 : c t z * conj (c t z) = 1 := by rw [mul_conj', h.norm_eq_one]; norm_num
  have h2 : q t z - 2 * I * conj (c t z) * wirtingerBar (c t) z - realConnection g z =
      -I * conj (c t z) * (2 * wirtingerBar (c t) z +
        I * (q t z - realConnection g z) * c t z) := by
    linear_combination (-(q t z - realConnection g z)) * h1 +
      (q t z - realConnection g z) * c t z * conj (c t z) * I_mul_I
  rw [h2, norm_mul, norm_mul, norm_neg, norm_I, one_mul, norm_conj, h.norm_eq_one, one_mul]
  exact h.norm_wirtingerBar_add_le

omit h in
/-- The connection along the line after the change of gauge. -/
theorem norm_line_le {c : ℝ → ℂ → ℂ}
    (h : IsVortexGauge g ν μ s q δ B (fun p => c p.1 p.2) t z) :
    ‖s t z - I * conj (c t z) * (deriv (fun t' => c t' z) t +
      fderiv ℝ (c t) z (flow (ν t) (μ t) z))‖ ≤ B := by
  have h1 : c t z * conj (c t z) = 1 := by rw [mul_conj', h.norm_eq_one]; norm_num
  rw [← (fderiv_apply_pair (f := c) (h.contDiffAt.differentiableAt (by simp)) _).2]
  have h2 : s t z - I * conj (c t z) * fderiv ℝ (fun p : ℝ × ℂ => c p.1 p.2) (t, z)
        (1, flow (ν t) (μ t) z) = -I * conj (c t z) * (fderiv ℝ (fun p : ℝ × ℂ => c p.1 p.2) (t, z)
          (1, flow (ν t) (μ t) z) + I * s t z * c t z) := by
    linear_combination (-(s t z : ℂ)) * h1 + s t z * c t z * conj (c t z) * I_mul_I
  rw [h2, norm_mul, norm_mul, norm_neg, norm_I, one_mul, norm_conj, h.norm_eq_one, one_mul]
  exact h.norm_fderiv_line_le

end IsVortexGauge

end SeibergWitten.VortexLine
