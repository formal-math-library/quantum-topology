/-
The dome form on the solid tori of a node and of its edges.
-/
import Canon.Lemmas.Manifold3.KKT.Universality.Node.Dome

/-!
# The dome form on the solid tori

The dome is absent on the solid torus of the next slot, over which its core passes; the step
across the dome on its own solid torus is `meridianStep`, a function of the disc coordinate alone.
-/

open Set Filter Topology Clasper
open scoped ContDiff

noncomputable section

namespace Manifold3.KKT.Node

/-- The height of the rim under a point of the standard solid torus is that of the core. -/
theorem rimHeight_stdTube (t : ℝ) {w : ℂ} (hw : -40 < w.re) :
    rimHeight (stdTube (t, w)).2 = -(Real.sin (3 * t) / 4) := by
  have hR : 0 < 2 + w.re / 20 := by linarith
  rw [rimHeight, stdTube_snd_sub_one, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_of_nonneg hR.le, mul_pow, ← Complex.exp_nat_mul,
    ← Complex.ofReal_pow, Complex.im_ofReal_mul]
  rw [show ((3 : ℕ) : ℂ) * ((t : ℂ) * Complex.I) = ((3 * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_im]
  field_simp
  rw [neg_inj, div_eq_iff (by linarith : (2 * 20 + w.re : ℝ) ≠ 0)]
  ring

/-- The step on its own solid torus: a function of the disc coordinate alone. -/
def meridianStep (w : ℂ) : ℝ := Real.smoothTransition ((8 * (w.im / w.re) + 1) / 2)

/-- The coordinates of a point in polar form about `1`. -/
theorem exists_polar (ζ : ℂ) : ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧ ζ.re = 1 + ‖ζ - 1‖ * c ∧
    ζ.im = ‖ζ - 1‖ * s := by
  refine ⟨Real.cos (ζ - 1).arg, Real.sin (ζ - 1).arg, Real.cos_sq_add_sin_sq _, ?_, ?_⟩
  · rw [Complex.norm_mul_cos_arg]
    simp
  · rw [Complex.norm_mul_sin_arg]
    simp

/-- The rim height in polar form. -/
theorem rimHeight_of_polar {ζ : ℂ} {ρ c s : ℝ} (hρ : 0 < ρ) (e : c ^ 2 + s ^ 2 = 1)
    (hre : ζ.re = 1 + ρ * c) (him : ζ.im = ρ * s) :
    rimHeight ζ = -(3 * s - 4 * s ^ 3) / 4 := by
  have h1 : (ζ - 1).re = ρ * c := by simp [hre]
  have h2 : (ζ - 1).im = ρ * s := by simp [him]
  have hn : ‖ζ - 1‖ = ρ := by
    rw [Complex.norm_def, Complex.normSq_apply, h1, h2,
      show ρ * c * (ρ * c) + ρ * s * (ρ * s) = ρ ^ 2 by linear_combination ρ ^ 2 * e]
    exact Real.sqrt_sq hρ.le
  have h3 : ((ζ - 1) ^ 3).im = ρ ^ 3 * (3 * s - 4 * s ^ 3) := by
    rw [show (ζ - 1) ^ 3 = (ζ - 1) * (ζ - 1) * (ζ - 1) by ring, Complex.mul_im, Complex.mul_im,
      Complex.mul_re, h1, h2]
    linear_combination (3 * ρ ^ 3 * s) * e
  rw [rimHeight, h3, hn]
  field_simp

/-- **The solid torus of the next slot is below the dome.** -/
theorem offDome_slotRot_one_stdTube {T : ℝ} (hT : 1 / 2 ≤ T) (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    OffDome T (slotRot 1 (stdTube (t, w))) := by
  intro hd
  by_contra hle
  have hn : |(slotRot 1 (stdTube (t, w))).1 - domeHeight T (slotRot 1 (stdTube (t, w))).2| ≤
      1 / 80 := (not_lt.1 hle).trans (domeWidth_mem hd).2
  set ζ := (slotRot 1 (stdTube (t, w))).2 with hζ
  have h1 : (slotRot 1 (stdTube (t, w))).1 = -(Real.sin (3 * t) / 4) - w.im / 20 :=
    (stdTube_coords t w).1
  have him := abs_le.1 ((Complex.abs_im_le_norm w).trans hw)
  have hs := Real.sin_le_one (3 * t)
  have hs' := Real.neg_one_le_sin (3 * t)
  rw [h1, abs_le] at hn
  rcases le_total ‖ζ - 1‖ (19 / 10) with hr | hr
  · rw [domeHeight_of_le hr] at hn
    linarith
  obtain ⟨c, s, e1, hre, him'⟩ := exists_polar ζ
  obtain ⟨hρ1, hρ2, -⟩ := stdTube_radius_mem (hw.trans one_le_two)
  obtain ⟨-, b2, b3⟩ := stdTube_coords t w
  have hR : 1 + ‖ζ - 1‖ * c = -(1 + (2 + w.re / 20) * Real.cos t) / 2 -
      Real.sqrt 3 / 2 * ((2 + w.re / 20) * Real.sin t) := by
    rw [← hre, hζ, show (slotRot 1 (stdTube (t, w))).2 = slotDir 1 * (stdTube (t, w)).2 from rfl,
      slotDir_eq_cases, Complex.mul_re, b2, b3]
    simp
    ring
  have hI : ‖ζ - 1‖ * s = Real.sqrt 3 / 2 * (1 + (2 + w.re / 20) * Real.cos t) -
      (2 + w.re / 20) * Real.sin t / 2 := by
    rw [← him', hζ, show (slotRot 1 (stdTube (t, w))).2 = slotDir 1 * (stdTube (t, w)).2 from rfl,
      slotDir_eq_cases, Complex.mul_im, b2, b3]
    simp
    ring
  have hr3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr0 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have k1 := node_core e1 (Real.cos_sq_add_sin_sq t) hr3 hr0 hr (hd.le.trans (by norm_num))
    hρ1 hρ2 hR hI
  have k2 := node_core' e1 (Real.cos_sq_add_sin_sq t) hr3 hr0 hr (hd.le.trans (by norm_num))
    hρ1 hρ2 hR hI
  have hrim := rimHeight_of_polar (ζ := ζ) (by linarith) e1 hre him'
  have hge := rimHeight_le_domeHeight (show (2 : ℝ) / 5 ≤ T by linarith) ζ
  rw [Real.sin_three_mul] at hn
  linarith

end Manifold3.KKT.Node
