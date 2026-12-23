/-
A half-plane opened to the plane.
-/
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The unfolded half-plane

The Cayley transform `z ↦ 2 (z + i) / (1 + i z)` carries the closed unit disc without `i` to the
closed upper half-plane, and the half-plane `Im z < 1` to `Im w > -2`. A stretching of the lower
part opens the latter to the whole plane.

## Main definitions

* `SkeinsOnBranes.Torus.unfold`: the map of the half-plane `Im z < 1` onto the plane.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace SkeinsOnBranes.Torus

/-- The half-line `y > -2` stretched to the line, without a change where `y ≥ 0`. -/
def stretch (y : ℝ) : ℝ :=
  y - expNegInvGlue (-y) / (2 + y)

theorem stretch_of_nonneg {y : ℝ} (hy : 0 ≤ y) : stretch y = y := by
  rw [stretch, expNegInvGlue.zero_of_nonpos (neg_nonpos.2 hy), zero_div, sub_zero]

theorem contDiffAt_stretch {y : ℝ} (hy : -2 < y) : ContDiffAt ℝ ∞ stretch y :=
  contDiffAt_id.sub (((expNegInvGlue.contDiff (n := ⊤)).comp contDiff_neg).contDiffAt.div
    (contDiffAt_const.add contDiffAt_id) (by linarith : 0 < 2 + y).ne')

theorem deriv_stretch_pos {y : ℝ} (hy : -2 < y) : 0 < deriv stretch y := by
  let h (y : ℝ) : ℝ := -(expNegInvGlue (-y) / (2 + y))
  have hm : MonotoneOn h (Ioi (-2)) := fun a ha b hb hab => by
    have ha' : 0 < 2 + a := by linarith [mem_Ioi.1 ha]
    exact neg_le_neg (div_le_div₀ (expNegInvGlue.nonneg _) (expNegInvGlue.monotone (neg_le_neg hab))
      ha' (by linarith))
  have h1 := hm.derivWithin_nonneg (x := y)
  rw [derivWithin_of_isOpen isOpen_Ioi hy] at h1
  have h2 : DifferentiableAt ℝ h y := by
    have h3 := (contDiffAt_stretch hy).differentiableAt (by simp)
    exact (h3.sub_const y |>.sub (differentiableAt_id.sub_const y)).congr_of_eventuallyEq
      (Eventually.of_forall fun z => by simp [h, stretch])
  have h4 : HasDerivAt stretch (1 + deriv h y) y :=
    ((hasDerivAt_id y).add h2.hasDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun z => by simp [h, stretch, sub_eq_add_neg])
  rw [h4.deriv]
  linarith

theorem strictMonoOn_stretch : StrictMonoOn stretch (Ioi (-2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi _)
    (fun y hy => (contDiffAt_stretch hy).continuousAt.continuousWithinAt) fun y hy => ?_
  rw [interior_Ioi] at hy
  exact deriv_stretch_pos hy

theorem hasDerivAt_stretch_of_nonneg {y : ℝ} (hy : 0 ≤ y) : HasDerivAt stretch 1 y := by
  have h1 := ((contDiffAt_stretch (show -2 < y by linarith)).differentiableAt (by simp)).hasDerivAt
  have h2 : HasDerivWithinAt stretch 1 (Ici y) y :=
    (hasDerivWithinAt_id y _).congr (fun z hz => stretch_of_nonneg (hy.trans hz))
      (stretch_of_nonneg hy)
  rwa [(uniqueDiffOn_Ici y y self_mem_Ici).eq_deriv _ h1.hasDerivWithinAt h2] at h1

theorem exists_stretch_eq (t : ℝ) : ∃ y, -2 < y ∧ stretch y = t := by
  rcases le_or_gt 0 t with ht | ht
  · exact ⟨t, by linarith, stretch_of_nonneg ht⟩
  · let c := expNegInvGlue 1
    have hc : 0 < c := expNegInvGlue.pos_of_pos one_pos
    let ε := min 1 (c / -t)
    have hε : 0 < ε := lt_min one_pos (div_pos hc (neg_pos.2 ht))
    have hε1 : ε ≤ 1 := min_le_left _ _
    have hlow : stretch (-2 + ε) ≤ t := by
      have h1 : c ≤ expNegInvGlue (-(-2 + ε)) := expNegInvGlue.monotone (by linarith)
      have h2 : -t * ε ≤ c := by
        have := mul_le_mul_of_nonneg_left (min_le_right 1 (c / -t)) (neg_pos.2 ht).le
        rwa [mul_div_cancel₀ _ (neg_pos.2 ht).ne'] at this
      have h3 : -t ≤ expNegInvGlue (-(-2 + ε)) / ε := (le_div_iff₀ hε).2 (h2.trans h1)
      rw [stretch, show 2 + (-2 + ε) = ε by ring]
      linarith
    obtain ⟨y, hy, hyt⟩ := intermediate_value_Icc (show -2 + ε ≤ 0 by linarith)
      (f := stretch)
      (fun y hy => (contDiffAt_stretch (by linarith [hy.1])).continuousAt.continuousWithinAt)
      (show t ∈ Icc _ _ from ⟨hlow, by rw [stretch_of_nonneg le_rfl]; exact ht.le⟩)
    exact ⟨y, by linarith [hy.1], hyt⟩

/-- The Cayley transform of the closed unit disc without `i` onto the closed upper half-plane, scaled
by two: `-i` goes to `0`, `0` to `2 i` and `i` to infinity. -/
def cay (z : ℂ) : ℂ :=
  2 * (z + Complex.I) / (1 + Complex.I * z)

/-- Its inverse. -/
def cayInv (w : ℂ) : ℂ :=
  Complex.I * (w - 2 * Complex.I) / (w + 2 * Complex.I)

theorem one_add_ne_zero {z : ℂ} (hz : z ≠ Complex.I) : 1 + Complex.I * z ≠ 0 := fun h => hz <| by
  linear_combination -Complex.I * h + z * Complex.I_sq

theorem cayInv_cay {z : ℂ} (hz : z ≠ Complex.I) : cayInv (cay z) = z := by
  have h := one_add_ne_zero hz
  have h1 : cay z + 2 * Complex.I = 4 * Complex.I / (1 + Complex.I * z) := by
    rw [cay, eq_div_iff h, add_mul, div_mul_cancel₀ _ h]
    linear_combination 2 * z * Complex.I_sq
  have h2 : cay z - 2 * Complex.I = 4 * z / (1 + Complex.I * z) := by
    rw [cay, eq_div_iff h, sub_mul, div_mul_cancel₀ _ h]
    linear_combination -2 * z * Complex.I_sq
  rw [cayInv, h1, h2]
  field_simp

theorem cay_cayInv {w : ℂ} (hw : w + 2 * Complex.I ≠ 0) :
    cayInv w ≠ Complex.I ∧ cay (cayInv w) = w := by
  have h1 : 1 + Complex.I * cayInv w = 4 * Complex.I / (w + 2 * Complex.I) := by
    rw [cayInv, eq_div_iff hw, add_mul, mul_assoc, div_mul_cancel₀ _ hw]
    linear_combination (w - 2 * Complex.I) * Complex.I_sq
  have h2 : cayInv w + Complex.I = 2 * Complex.I * w / (w + 2 * Complex.I) := by
    rw [cayInv, eq_div_iff hw, add_mul, div_mul_cancel₀ _ hw]
    ring
  have h3 : 1 + Complex.I * cayInv w ≠ 0 := by
    rw [h1]
    simp [hw]
  refine ⟨fun h => h3 ?_, ?_⟩
  · rw [h, Complex.I_mul_I]
    ring
  · rw [cay, h1, h2]
    field_simp
    ring

theorem im_cay (z : ℂ) : (cay z).im = 2 * (1 - ‖z‖ ^ 2) / ‖1 + Complex.I * z‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm, cay, Complex.div_im, ← sub_div]
  simp [Complex.normSq_apply]
  ring

theorem im_cay_add_two {z : ℂ} (hz : z ≠ Complex.I) :
    (cay z).im + 2 = 4 * (1 - z.im) / ‖1 + Complex.I * z‖ ^ 2 := by
  have h := pow_pos (norm_pos_iff.2 (one_add_ne_zero hz)) 2
  rw [im_cay, eq_div_iff h.ne', add_mul, div_mul_cancel₀ _ h.ne', Complex.sq_norm, Complex.sq_norm]
  simp [Complex.normSq_apply]
  ring

theorem ne_I_of_im_lt {z : ℂ} (hz : z.im < 1) : z ≠ Complex.I := fun h => by
  rw [h, Complex.I_im] at hz
  exact lt_irrefl 1 hz

theorem neg_two_lt_im_cay {z : ℂ} (hz : z.im < 1) : -2 < (cay z).im := by
  have h := im_cay_add_two (ne_I_of_im_lt hz)
  have h1 : 0 < 4 * (1 - z.im) / ‖1 + Complex.I * z‖ ^ 2 :=
    div_pos (by linarith) (pow_pos (norm_pos_iff.2 (one_add_ne_zero (ne_I_of_im_lt hz))) 2)
  linarith

theorem im_cayInv_lt {w : ℂ} (hw : -2 < w.im) : (cayInv w).im < 1 := by
  have hw' : w + 2 * Complex.I ≠ 0 := fun h => by
    have := congrArg Complex.im h
    simp at this
    linarith
  obtain ⟨h1, h2⟩ := cay_cayInv hw'
  have h3 := im_cay_add_two h1
  rw [h2] at h3
  by_contra h
  have h4 : 4 * (1 - (cayInv w).im) / ‖1 + Complex.I * cayInv w‖ ^ 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.1 h]) (sq_nonneg _)
  linarith

theorem hasDerivAt_cay {z : ℂ} (hz : z ≠ Complex.I) :
    HasDerivAt cay (4 / (1 + Complex.I * z) ^ 2) z := by
  refine ((((hasDerivAt_id z).add_const Complex.I).const_mul 2).div
    (((hasDerivAt_id z).const_mul Complex.I).const_add 1) (one_add_ne_zero hz)).congr_deriv ?_
  simp only [id]
  congr 1
  linear_combination -2 * Complex.I_sq

/-- The map of the half-plane `Im z < 1` onto the plane. -/
def unfold (z : ℂ) : ℂ :=
  ⟨(cay z).re, stretch (cay z).im⟩

theorem unfold_of_nonneg {z : ℂ} (hz : 0 ≤ (cay z).im) : unfold z = cay z :=
  Complex.ext rfl (stretch_of_nonneg hz)

/-- On the closed disc the map is the Cayley transform. -/
theorem unfold_of_norm_le {z : ℂ} (hz : ‖z‖ ≤ 1) : unfold z = cay z := by
  refine unfold_of_nonneg ?_
  rw [im_cay]
  have : ‖z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg z) hz
  exact div_nonneg (by linarith) (sq_nonneg _)

theorem injOn_unfold : InjOn unfold {z | z.im < 1} := by
  intro z hz w hw h
  obtain ⟨h0, h2⟩ := Complex.ext_iff.1 h
  have h1 : cay z = cay w := Complex.ext h0
    (strictMonoOn_stretch.injOn (neg_two_lt_im_cay hz) (neg_two_lt_im_cay hw) h2)
  rw [← cayInv_cay (ne_I_of_im_lt hz), h1, cayInv_cay (ne_I_of_im_lt hw)]

theorem exists_unfold_eq (w : ℂ) : ∃ z : ℂ, z.im < 1 ∧ unfold z = w := by
  obtain ⟨y, hy, hyw⟩ := exists_stretch_eq w.im
  have hw : (⟨w.re, y⟩ : ℂ) + 2 * Complex.I ≠ 0 := fun h => by
    have := congrArg Complex.im h
    simp at this
    linarith
  refine ⟨cayInv ⟨w.re, y⟩, im_cayInv_lt hy, ?_⟩
  rw [unfold, (cay_cayInv hw).2]
  exact Complex.ext rfl hyw

/-- The circle goes to the real line. -/
theorem im_unfold_eq_zero_iff {z : ℂ} (hz : z.im < 1) : (unfold z).im = 0 ↔ ‖z‖ = 1 := by
  have h0 : stretch 0 = 0 := stretch_of_nonneg le_rfl
  have h1 : (unfold z).im = 0 ↔ (cay z).im = 0 := by
    constructor
    · intro h
      exact strictMonoOn_stretch.injOn (neg_two_lt_im_cay hz) (show (-2 : ℝ) < 0 by norm_num)
        ((show stretch (cay z).im = 0 from h).trans h0.symm)
    · intro h
      show stretch (cay z).im = 0
      rw [h, h0]
  have h2 := pow_ne_zero 2 (norm_ne_zero_iff.2 (one_add_ne_zero (ne_I_of_im_lt hz)))
  rw [h1, im_cay, div_eq_zero_iff, or_iff_left h2]
  constructor
  · intro h
    nlinarith [norm_nonneg z]
  · intro h
    rw [h]
    norm_num

theorem contDiffAt_cay {z : ℂ} (hz : z ≠ Complex.I) : ContDiffAt ℝ ∞ cay z :=
  ContDiffAt.restrict_scalars ℝ (𝕜' := ℂ) <|
    (contDiffAt_const.mul (contDiffAt_id.add contDiffAt_const)).div
    (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)) (one_add_ne_zero hz)

theorem unfold_eq : unfold = fun z => ((cay z).re : ℂ) + (stretch (cay z).im : ℂ) * Complex.I :=
  funext fun _ => Complex.ext (by simp [unfold]) (by simp [unfold])

theorem contDiffAt_unfold {z : ℂ} (hz : z.im < 1) : ContDiffAt ℝ ∞ unfold z := by
  have h := contDiffAt_cay (ne_I_of_im_lt hz)
  rw [unfold_eq]
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp z
      (Complex.reCLM.contDiff.contDiffAt.comp z h)).add
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp z
      ((contDiffAt_stretch (neg_two_lt_im_cay hz)).comp z
      (Complex.imCLM.contDiff.contDiffAt.comp z h))).mul contDiffAt_const)

/-- The derivative of the map. -/
theorem fderiv_unfold {z : ℂ} (hz : z.im < 1) (v : ℂ) :
    fderiv ℝ unfold z v = ⟨(4 / (1 + Complex.I * z) ^ 2 * v).re,
      deriv stretch (cay z).im * (4 / (1 + Complex.I * z) ^ 2 * v).im⟩ := by
  have h1 := (hasDerivAt_cay (ne_I_of_im_lt hz)).hasFDerivAt.restrictScalars ℝ
  have h2 := ((contDiffAt_stretch (neg_two_lt_im_cay hz)).differentiableAt (by simp)).hasDerivAt
  have h3 := Complex.ofRealCLM.hasFDerivAt.comp z (Complex.reCLM.hasFDerivAt.comp z h1)
  have h4 := Complex.ofRealCLM.hasFDerivAt.comp z
    (h2.comp_hasFDerivAt z (Complex.imCLM.hasFDerivAt.comp z h1))
  rw [unfold_eq]
  refine (DFunLike.congr_fun (HasFDerivAt.fderiv (h3.add (h4.mul_const Complex.I))) v).trans ?_
  apply Complex.ext <;> simp <;> ring

theorem injective_fderiv_unfold {z : ℂ} (hz : z.im < 1) :
    Function.Injective (fderiv ℝ unfold z) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  rw [fderiv_unfold hz] at hv
  have h1 := congrArg Complex.re hv
  have h2 := (mul_eq_zero.1 (congrArg Complex.im hv)).resolve_left
    (deriv_stretch_pos (neg_two_lt_im_cay hz)).ne'
  have h3 : 4 / (1 + Complex.I * z) ^ 2 * v = 0 := Complex.ext h1 h2
  refine (mul_eq_zero.1 h3).resolve_left (div_ne_zero (by norm_num)
    (pow_ne_zero 2 (one_add_ne_zero (ne_I_of_im_lt hz))))

/-- At `-i` the derivative is the identity. -/
theorem fderiv_unfold_base (v : ℂ) : fderiv ℝ unfold (-Complex.I) v = v := by
  have h1 : 1 + Complex.I * -Complex.I = 2 := by
    rw [mul_neg, Complex.I_mul_I]
    norm_num
  have h2 : cay (-Complex.I) = 0 := by simp [cay]
  rw [fderiv_unfold (by simp), h1, h2, Complex.zero_im, (hasDerivAt_stretch_of_nonneg le_rfl).deriv]
  norm_num

end SkeinsOnBranes.Torus
