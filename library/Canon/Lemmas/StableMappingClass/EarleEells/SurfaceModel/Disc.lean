/-
The closed half plane as the disc of the band model without a point of its last arc.
-/
import Canon.Lemmas.StableMappingClass.EarleEells.SurfaceModel.Rose
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The half plane and the disc

The closed upper half plane is mapped injectively into the closed unit disc, the line running
linearly along the circle except outside the interval which holds the gates, and the open half
plane onto the open disc: the Cayley map after a stretch of the line.

## Main definitions and results

* `StableMappingClass.EarleEells.discPoint`.
* `StableMappingClass.EarleEells.discPoint_ofReal`: the linear part.
* `StableMappingClass.EarleEells.exists_discPoint_eq`: the open disc is covered.
-/

open Set Filter Function Topology
open scoped Real

noncomputable section

namespace StableMappingClass.EarleEells

open Surface.BandModel

variable {g n : ℕ}

variable (g n) in
/-- The nearest point of the interval which holds the gates. -/
def clampLine (x : ℝ) : ℝ := max 0 (min ((8 * (g + n) : ℕ) - 1 : ℝ) x)

variable (g n) in
/-- The stretch of the line. -/
def stretchLine (x : ℝ) : ℝ :=
  Real.tan ((step (g + n) * (clampLine g n x + 1 / 2) - π) / 2) + (x - clampLine g n x)

variable (g n) in
/-- The point of the disc of a point of the closed upper half plane. -/
def discPoint (x v : ℝ) : ℂ :=
  (Circle.exp (-(step (g + n) / 2)) : ℂ) *
    ((⟨stretchLine g n x, v⟩ - Complex.I) / (⟨stretchLine g n x, v⟩ + Complex.I))

/-- The circle has eight arcs at least. -/
theorem eight_le_length (hG : 0 < g + n) : (8 : ℝ) ≤ ((8 * (g + n) : ℕ) : ℝ) := by
  exact_mod_cast (by omega : 8 ≤ 8 * (g + n))

/-- The angles of the stretch stay in the domain of the tangent. -/
theorem clampLine_angle_mem (hG : 0 < g + n) (x : ℝ) :
    (step (g + n) * (clampLine g n x + 1 / 2) - π) / 2 ∈ Ioo (-(π / 2)) (π / 2) := by
  have hs := step_pos hG
  have h8 := step_mul hG
  have h := eight_le_length hG
  push_cast at h8 h
  have h1 : 0 ≤ clampLine g n x := le_max_left _ _
  have h2 : clampLine g n x ≤ 8 * (g + n : ℝ) - 1 := by
    refine max_le (by linarith) ((min_le_left _ _).trans_eq ?_)
    push_cast
    ring
  constructor <;> nlinarith

/-- The stretch is continuous. -/
theorem continuous_stretchLine (hG : 0 < g + n) : Continuous (stretchLine g n) := by
  have hc : Continuous (clampLine g n) := continuous_const.max (continuous_const.min continuous_id)
  refine (Real.continuousOn_tan_Ioo.comp_continuous (by fun_prop) ?_).add (continuous_id.sub hc)
  exact clampLine_angle_mem hG

/-- The stretch is strictly increasing. -/
theorem strictMono_stretchLine (hG : 0 < g + n) : StrictMono (stretchLine g n) := by
  intro x y h
  have hs := step_pos hG
  have h1 : clampLine g n x ≤ clampLine g n y := max_le_max le_rfl (min_le_min le_rfl h.le)
  have h2 : x - clampLine g n x ≤ y - clampLine g n y := by
    simp only [clampLine]
    rcases le_total x ((8 * (g + n) : ℕ) - 1 : ℝ) with ha | ha <;>
      rcases le_total y ((8 * (g + n) : ℕ) - 1 : ℝ) with hb | hb <;>
      simp only [min_eq_right, min_eq_left, ha, hb, max_def] <;> split_ifs <;> linarith
  rcases h1.eq_or_lt with he | hlt
  · simp only [stretchLine, he]
    linarith
  · refine add_lt_add_of_lt_of_le (Real.strictMonoOn_tan (clampLine_angle_mem hG x)
      (clampLine_angle_mem hG y) ?_) h2
    nlinarith

/-- The stretch is onto. -/
theorem surjective_stretchLine (hG : 0 < g + n) : Surjective (stretchLine g n) := by
  have h8 := eight_le_length hG
  set M : ℝ := (8 * (g + n) : ℕ) - 1
  refine (continuous_stretchLine hG).surjective ?_ ?_
  · refine (tendsto_atTop_add_const_left _ (stretchLine g n M - M) tendsto_id).congr' ?_
    filter_upwards [eventually_ge_atTop M] with x hx
    have e : ∀ y, M ≤ y → clampLine g n y = M := fun y hy => by
      rw [clampLine, min_eq_left hy, max_eq_right (by linarith)]
    simp only [stretchLine, e x hx, e M le_rfl, id]
    ring
  · refine (tendsto_atBot_add_const_left _ (stretchLine g n 0) tendsto_id).congr' ?_
    filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
    have e : ∀ y : ℝ, y ≤ 0 → clampLine g n y = 0 := fun y hy => by
      rw [clampLine, max_eq_left ((min_le_right _ _).trans hy)]
    simp only [stretchLine, e x hx, e 0 le_rfl, id]
    ring

/-- The denominator does not vanish. -/
theorem mk_add_I_ne_zero (x : ℝ) {v : ℝ} (hv : 0 ≤ v) : (⟨x, v⟩ : ℂ) + Complex.I ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this
  linarith

/-- The map is continuous on the closed upper half plane. -/
theorem continuous_discPoint_comp (hG : 0 < g + n) {X : Type*} [TopologicalSpace X]
    {x v : X → ℝ} (hx : Continuous x) (hv : Continuous v) :
    Continuous fun a => discPoint g n (x a) (max 0 (v a)) := by
  have hz : Continuous fun a => (⟨stretchLine g n (x a), max 0 (v a)⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous.comp
      (((continuous_stretchLine hG).comp hx).prodMk (continuous_const.max hv))
  exact continuous_const.mul ((hz.sub continuous_const).div₀ (hz.add continuous_const)
    fun a => mk_add_I_ne_zero _ (le_max_left _ _))

/-- The map is injective on the closed upper half plane. -/
theorem eq_of_discPoint_eq (hG : 0 < g + n) {x x' v v' : ℝ} (hv : 0 ≤ v) (hv' : 0 ≤ v')
    (h : discPoint g n x v = discPoint g n x' v') : x = x' ∧ v = v' := by
  have h1 := mk_add_I_ne_zero (stretchLine g n x) hv
  have h2 := mk_add_I_ne_zero (stretchLine g n x') hv'
  have h' := mul_left_cancel₀ (Circle.coe_ne_zero _) h
  rw [div_eq_div_iff h1 h2] at h'
  have e : (2 * Complex.I) * ((⟨stretchLine g n x, v⟩ : ℂ) - ⟨stretchLine g n x', v'⟩) = 0 := by
    linear_combination h'
  rcases mul_eq_zero.1 e with e | e
  · exact absurd e (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  · rw [sub_eq_zero, Complex.ext_iff] at e
    exact ⟨(strictMono_stretchLine hG).injective e.1, e.2⟩

/-- The image lies in the closed disc. -/
theorem norm_discPoint_le {x v : ℝ} (hv : 0 ≤ v) : ‖discPoint g n x v‖ ≤ 1 := by
  rw [discPoint, norm_mul, Circle.norm_coe, one_mul, norm_div,
    div_le_one (norm_pos_iff.2 (mk_add_I_ne_zero _ hv))]
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im]
  nlinarith

/-- On the interval which holds the gates the line runs linearly along the circle. -/
theorem discPoint_ofReal (hG : 0 < g + n) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) ((8 * (g + n) : ℕ) - 1)) :
    (discPoint g n x 0, (0 : ℝ)) = circlePoint g n x := by
  have hc : clampLine g n x = x := by rw [clampLine, min_eq_right hx.2, max_eq_right hx.1]
  set a := (step (g + n) * (x + 1 / 2) - π) / 2 with ha
  have hcos : Real.cos a ≠ 0 := by
    have := clampLine_angle_mem hG x
    rw [hc, ← ha] at this
    exact (Real.cos_pos_of_mem_Ioo this).ne'
  have hf : stretchLine g n x = Real.tan a := by rw [stretchLine, hc, sub_self, add_zero]
  have key : ((⟨Real.tan a, 0⟩ : ℂ) - Complex.I) / ((⟨Real.tan a, 0⟩ : ℂ) + Complex.I) =
      (Circle.exp (2 * a + π) : ℂ) := by
    rw [div_eq_iff (mk_add_I_ne_zero _ le_rfl), Complex.ext_iff]
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.I_re, Complex.I_im, Real.cos_add_pi, Real.sin_add_pi,
      Real.tan_eq_sin_div_cos, Real.cos_two_mul, Real.sin_two_mul]
    have := Real.sin_sq_add_cos_sq a
    constructor <;> field_simp
    · ring
    · linear_combination 2 * this
  refine Prod.ext ?_ rfl
  change discPoint g n x 0 = (Circle.exp (step (g + n) * x) : ℂ)
  rw [discPoint, hf, key, ← Circle.coe_mul, ← Circle.exp_add, ha]
  congr 2
  ring

/-- The open disc comes from the open half plane. -/
theorem exists_discPoint_eq (hG : 0 < g + n) {w : ℂ} (hw : ‖w‖ < 1) :
    ∃ x v, 0 < v ∧ discPoint g n x v = w := by
  set c : ℂ := (Circle.exp (-(step (g + n) / 2)) : ℂ)
  have hc : c ≠ 0 := Circle.coe_ne_zero _
  set u := w / c with hu
  have hu1 : ‖u‖ < 1 := by rwa [hu, norm_div, Circle.norm_coe, div_one]
  have h1 : (1 : ℂ) - u ≠ 0 := sub_ne_zero.2 fun e => by simp [← e] at hu1
  set W := Complex.I * (1 + u) / (1 - u) with hW
  obtain ⟨x, hx⟩ := surjective_stretchLine hG W.re
  refine ⟨x, W.im, ?_, ?_⟩
  · have hn : 0 < Complex.normSq (1 - u) := Complex.normSq_pos.2 h1
    have hsq : ‖u‖ ^ 2 < 1 := by nlinarith [norm_nonneg u]
    rw [Complex.sq_norm, Complex.normSq_apply] at hsq
    rw [hW, Complex.div_im]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.add_re,
      Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    rw [← sub_div]
    exact div_pos (by nlinarith) hn
  · rw [discPoint, hx, Complex.eta]
    have hWI : W + Complex.I = 2 * Complex.I / (1 - u) := by rw [hW]; field_simp; ring
    have hWm : W - Complex.I = 2 * Complex.I * u / (1 - u) := by rw [hW]; field_simp; ring
    rw [hWI, hWm]
    rw [div_div_div_cancel_right₀ h1, mul_div_cancel_left₀ _
      (mul_ne_zero two_ne_zero Complex.I_ne_zero)]
    exact mul_div_cancel₀ _ hc

end StableMappingClass.EarleEells
