import Canon.Other.Proofs.Manifold.SolidTorus
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-!
# A half disc with a hole, doubled, is a torus less a disc

The half disc of radius `2/5` in the upper half plane less the disc of radius `1/20` about
`3/10 i` is parametrised by the direction from that point and the share of the way out to the
outer boundary. The second coordinate of a torus turns that share into two copies, glued along
the inner circle and the diameter, and the semicircle becomes the circle of a disc.

## Main results

* `Canon.BaseEmbedding.exists_handleMap`: the disc in the torus and the folding map.
-/

noncomputable section

open Set Metric Complex
open scoped Real

namespace Canon.BaseEmbedding

/-- The half disc less a hole. -/
def halfHandle : Set ℂ :=
  {z | 0 ≤ z.im ∧ ‖z‖ ≤ 2 / 5 ∧ 1 / 20 ≤ ‖z - ⟨0, 3 / 10⟩‖}

/-- The straight part and the inner circle of the boundary of the half disc less a hole. -/
def halfHandleRim : Set ℂ := {z | z.im = 0 ∨ ‖z - ⟨0, 3 / 10⟩‖ = 1 / 20}

/-- The distance from `3/10 i` to the circle of radius `2/5` about the origin in a direction. -/
private def reach (w : ℂ) : ℝ := -(3 / 10) * w.im + √((3 / 10) ^ 2 * w.im ^ 2 + 7 / 100)

/-- The inverse of the distance from `3/10 i` to the boundary of the half disc in a direction. -/
private def gaugeInv (w : ℂ) : ℝ := max (reach w)⁻¹ (-w.im / (3 / 10))

private theorem abs_lt_sqrt (w : ℂ) :
    |3 / 10 * w.im| < √((3 / 10) ^ 2 * w.im ^ 2 + 7 / 100) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith [mul_pow (3 / 10 : ℝ) w.im 2])

private theorem reach_pos (w : ℂ) : 0 < reach w := by
  unfold reach
  linarith [abs_lt_sqrt w, le_abs_self (3 / 10 * w.im)]

private theorem gaugeInv_pos (w : ℂ) : 0 < gaugeInv w :=
  (inv_pos.2 (reach_pos w)).trans_le (le_max_left _ _)

private theorem continuous_gaugeInv : Continuous gaugeInv := by
  have : Continuous reach := by unfold reach; fun_prop
  exact (this.inv₀ fun w => (reach_pos w).ne').max (by fun_prop)

private theorem sq_norm_add_mul {w : ℂ} (hw : ‖w‖ = 1) (t : ℝ) :
    ‖(⟨0, 3 / 10⟩ : ℂ) + t * w‖ ^ 2 = (t + 3 / 10 * w.im) ^ 2 + (3 / 10) ^ 2 * (1 - w.im ^ 2) := by
  have h : w.re ^ 2 + w.im ^ 2 = 1 := by
    rw [← one_pow (M := ℝ) 2, ← hw, Complex.sq_norm, Complex.normSq_apply]; ring
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [add_re, mul_re, ofReal_re, ofReal_im, add_im, mul_im]
  linear_combination (t ^ 2) * h

/-- In a direction the half disc reaches as far as the gauge allows. -/
private theorem mem_iff_mul_gaugeInv {w : ℂ} (hw : ‖w‖ = 1) {t : ℝ} (ht : 0 ≤ t) :
    ((0 ≤ (⟨0, 3 / 10⟩ + t * w : ℂ).im ∧ ‖(⟨0, 3 / 10⟩ : ℂ) + t * w‖ ≤ 2 / 5) ↔
        t * gaugeInv w ≤ 1) ∧
      ((⟨0, 3 / 10⟩ + t * w : ℂ).im = 0 ↔ t * (-w.im / (3 / 10)) = 1) ∧
      (‖(⟨0, 3 / 10⟩ : ℂ) + t * w‖ = 2 / 5 ↔ t * (reach w)⁻¹ = 1) := by
  set s := √((3 / 10) ^ 2 * w.im ^ 2 + 7 / 100) with hs
  have hs2 : s ^ 2 = (3 / 10) ^ 2 * w.im ^ 2 + 7 / 100 := Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hlow : 0 ≤ t + 3 / 10 * w.im + s := by
    linarith [abs_lt_sqrt w, neg_abs_le (3 / 10 * w.im)]
  have him : (⟨0, 3 / 10⟩ + t * w : ℂ).im = 3 / 10 * (1 - t * (-w.im / (3 / 10))) := by
    simp; ring
  have hnorm : ‖(⟨0, 3 / 10⟩ : ℂ) + t * w‖ ^ 2 - (2 / 5) ^ 2 =
      (t - reach w) * (t + 3 / 10 * w.im + s) := by
    rw [sq_norm_add_mul hw, reach, ← hs]
    linear_combination hs2
  have hr : t * (reach w)⁻¹ = t / reach w := (div_eq_mul_inv t _).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [gaugeInv, mul_max_of_nonneg _ _ ht, max_le_iff, hr, div_le_one (reach_pos w),
      ← sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2 / 5), him,
      mul_nonneg_iff_right_nonneg_of_pos (by norm_num), sub_nonneg]
    refine ⟨fun h => ⟨not_lt.1 fun hc => ?_, h.1⟩, fun h => ⟨h.2, ?_⟩⟩
    · have hp : 0 < t + 3 / 10 * w.im + s := by
        have : reach w + 3 / 10 * w.im + s = 2 * s := by rw [reach, ← hs]; ring
        linarith
      nlinarith [h.2, mul_pos (sub_pos.2 hc) hp]
    · linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h.1) hlow]
  · rw [him]
    constructor <;> intro h <;> linarith
  · rw [hr, div_eq_one_iff_eq (reach_pos w).ne', ← sq_eq_sq₀ (norm_nonneg _) (by norm_num),
      ← sub_eq_zero, hnorm, mul_eq_zero, sub_eq_zero]
    refine ⟨fun h => h.elim id fun h => ?_, Or.inl⟩
    have : reach w + 3 / 10 * w.im + s = 2 * s := by rw [reach, ← hs]; ring
    have : 0 < s := Real.sqrt_pos.2 (by positivity)
    rw [reach, ← hs]
    linarith [abs_lt_sqrt w, neg_abs_le (3 / 10 * w.im)]

/-- The boundary of the half disc is at least `1/10` away. -/
private theorem gaugeInv_le {w : ℂ} (hw : ‖w‖ = 1) : gaugeInv w ≤ 10 := by
  have h1 : |w.im| ≤ 1 := hw ▸ abs_im_le_norm w
  obtain ⟨hl, hu⟩ := abs_le.1 h1
  refine max_le ?_ (by linarith)
  rw [inv_le_comm₀ (reach_pos w) (by norm_num), reach]
  have : (3 / 10 * w.im + 1 / 10) ^ 2 ≤ (3 / 10) ^ 2 * w.im ^ 2 + 7 / 100 := by nlinarith
  linarith [(le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.le.trans (Real.sqrt_le_sqrt this))]

/-- The angle of the upper end of the semicircle. -/
private def cornerAngle : ℝ := Real.arccos (-(3 / 5))

private theorem cornerAngle_mem : cornerAngle ∈ Ioo (π / 2) π :=
  ⟨not_le.1 fun h => by linarith [Real.arccos_le_pi_div_two.1 h],
    Real.arccos_lt_pi.2 (by norm_num)⟩

/-- The share of the second coordinate taken by the half disc over a direction. -/
private def top (w : ℂ) : ℝ :=
  1 - √(max 0 (1 - (Real.arccos w.im / cornerAngle) ^ 2)) / 4

private theorem top_mem (w : ℂ) : 3 / 4 ≤ top w ∧ top w ≤ 1 := by
  have h0 := Real.sqrt_nonneg (max 0 (1 - (Real.arccos w.im / cornerAngle) ^ 2))
  have h1 : √(max 0 (1 - (Real.arccos w.im / cornerAngle) ^ 2)) ≤ 1 :=
    Real.sqrt_le_one.2 (max_le zero_le_one (sub_le_self _ (sq_nonneg _)))
  constructor <;> unfold top <;> linarith

private theorem continuous_top : Continuous top := by
  unfold top
  exact continuous_const.sub ((continuous_const.max (continuous_const.sub
    (((Real.continuous_arccos.comp continuous_im).div_const _).pow 2))).sqrt.div_const _)

/-- Over the semicircle the share is less than one, and elsewhere one. -/
private theorem top_eq_one_iff {w : ℂ} (hw : ‖w‖ = 1) : top w = 1 ↔ w.im ≤ -(3 / 5) := by
  have hd := cornerAngle_mem
  have hd0 : 0 < cornerAngle := by linarith [hd.1, Real.pi_pos]
  obtain ⟨hl, hu⟩ := abs_le.1 (hw ▸ abs_im_le_norm w)
  rw [← Real.strictAntiOn_arccos.le_iff_ge
      (⟨by norm_num, by norm_num⟩ : (-(3 / 5) : ℝ) ∈ Icc (-1) 1)
    ⟨hl, hu⟩, top, sub_eq_self, div_eq_zero_iff, or_iff_left (by norm_num : ¬(4 : ℝ) = 0),
    Real.sqrt_eq_zero (le_max_left _ _), max_eq_left_iff, sub_nonpos,
    one_le_sq_iff₀ (div_nonneg (Real.arccos_nonneg _) hd0.le), one_le_div hd0]
  rfl

/-- The height of a point of the circle, from zero at `1` to one at `-1`. -/
private def height (φ : Circle) : ℝ := Real.arccos (φ : ℂ).re / π

private theorem height_exp {a : ℝ} (h : |a| ≤ π) : height (Circle.exp a) = |a| / π := by
  rw [height, Circle.coe_exp, exp_ofReal_mul_I_re, ← Real.cos_abs,
    Real.arccos_cos (abs_nonneg _) h]

private theorem height_mem (φ : Circle) : 0 ≤ height φ ∧ height φ ≤ 1 :=
  ⟨div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le,
    div_le_one_of_le₀ (Real.arccos_le_pi _) Real.pi_pos.le⟩

private theorem height_eq_iff_im {φ : Circle} :
    (φ : ℂ).im = 0 ↔ height φ = 0 ∨ height φ = 1 := by
  have hn : (φ : ℂ).re ^ 2 + (φ : ℂ).im ^ 2 = 1 := by
    have := Circle.normSq_coe φ
    rw [normSq_apply] at this
    linarith
  have hl : -1 ≤ (φ : ℂ).re := by nlinarith [sq_nonneg (φ : ℂ).im]
  have hu : (φ : ℂ).re ≤ 1 := by nlinarith [sq_nonneg (φ : ℂ).im]
  rw [height, div_eq_zero_iff, or_iff_left Real.pi_ne_zero, div_eq_one_iff_eq Real.pi_ne_zero,
    Real.arccos_eq_zero, Real.arccos_eq_pi]
  refine ⟨fun h => ?_, ?_⟩
  · rcases sq_eq_one_iff.1 (show (φ : ℂ).re ^ 2 = 1 by nlinarith) with h | h <;> simp [h]
  · rintro (h | h) <;> nlinarith [sq_nonneg (φ : ℂ).im]

/-- The angle of a point of the plane for the disc in the torus. -/
private def discAngle (x : ℝ) : ℝ :=
  (π - cornerAngle) / 2 * x + (3 * cornerAngle - π) / 2 * max (-1) (min 1 x)

private theorem discAngle_spec :
    StrictMono discAngle ∧ (∀ x, |x| ≤ 1 → discAngle x = cornerAngle * x) ∧
      ∀ x, |x| ≤ 2 → |discAngle x| < π := by
  obtain ⟨h1, h2⟩ := cornerAngle_mem
  have hpi := Real.pi_pos
  refine ⟨fun a b hab => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · have hm : max (-1) (min 1 a) ≤ max (-1) (min 1 b) :=
      max_le_max le_rfl (min_le_min le_rfl hab.le)
    unfold discAngle
    nlinarith [mul_le_mul_of_nonneg_left hm (by linarith : 0 ≤ (3 * cornerAngle - π) / 2)]
  · obtain ⟨hl, hu⟩ := abs_le.1 hx
    rw [discAngle, min_eq_right hu, max_eq_right hl]
    ring
  · obtain ⟨hl, hu⟩ := abs_le.1 hx
    have hm1 : max (-1) (min 1 x) ≤ 1 := max_le (by norm_num) (min_le_left _ _)
    have hm2 : -1 ≤ max (-1) (min 1 x) := le_max_left _ _
    rw [abs_lt, discAngle]
    constructor <;> nlinarith

/-- The disc in the torus. -/
private def handleDisc (z : ℂ) : Torus :=
  (Circle.exp (π / 2 + discAngle z.re), Circle.exp (π * (1 + z.im / 4)))

private theorem handleDisc_data {z : ℂ} (hz : ‖z‖ ≤ 2) :
    Real.arccos ((handleDisc z).1 : ℂ).im = |discAngle z.re| ∧
      height (handleDisc z).2 = 1 - |z.im| / 4 := by
  have hx : |z.re| ≤ 2 := (abs_re_le_norm z).trans hz
  have hy : |z.im| ≤ 2 := (abs_im_le_norm z).trans hz
  constructor
  · rw [handleDisc, Circle.coe_exp, exp_ofReal_mul_I_im, add_comm, Real.sin_add_pi_div_two,
      ← Real.cos_abs, Real.arccos_cos (abs_nonneg _) (discAngle_spec.2.2 _ hx).le]
  · rw [height, handleDisc, Circle.coe_exp, exp_ofReal_mul_I_re,
      show π * (1 + z.im / 4) = π * (z.im / 4) + π by ring, Real.cos_add_pi, Real.arccos_neg,
      ← Real.cos_abs, Real.arccos_cos (abs_nonneg _) ?_, abs_mul, abs_of_pos Real.pi_pos, abs_div]
    · field_simp; norm_num; ring
    · rw [abs_mul, abs_of_pos Real.pi_pos, abs_div]
      norm_num
      nlinarith [Real.pi_pos]

private theorem injOn_handleDisc : InjOn handleDisc (closedBall 0 2) := fun a ha b hb e => by
  rw [mem_closedBall_zero_iff] at ha hb
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 e
  have key : ∀ z : ℂ, ‖z‖ ≤ 2 → π / 2 + discAngle z.re ∈ Ioc (π / 2 - π) (π / 2 + π) ∧
      π * (1 + z.im / 4) ∈ Ioc 0 (2 * π) := fun z hz => by
    have := abs_lt.1 (discAngle_spec.2.2 _ ((abs_re_le_norm z).trans hz))
    have := abs_le.1 ((abs_im_le_norm z).trans hz)
    refine ⟨⟨by linarith, by linarith⟩, ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩⟩
  refine Complex.ext (discAngle_spec.1.injective (add_left_cancel
    (Circle.exp_injOn_Ioc (by linarith) (key a ha).1 (key b hb).1 h1))) ?_
  have := mul_left_cancel₀ Real.pi_ne_zero
    (Circle.exp_injOn_Ioc (by linarith) (key a ha).2 (key b hb).2 h2)
  linarith

private theorem continuous_handleDisc : Continuous handleDisc := by
  have : Continuous discAngle := by unfold discAngle; fun_prop
  unfold handleDisc
  fun_prop

/-- Where the share is exceeded is the open disc, and where it is met over the semicircle the
circle. -/
private theorem handleDisc_image :
    handleDisc '' ball 0 1 = {t | top t.1 < height t.2} ∧
      handleDisc '' sphere 0 1 = {t : Torus | height t.2 = top t.1 ∧ -(3 / 5) ≤ (t.1 : ℂ).im} := by
  obtain ⟨hd1, hd2⟩ := cornerAngle_mem
  have hd0 : 0 < cornerAngle := by linarith [Real.pi_pos]
  have hfwd : ∀ z : ℂ, ‖z‖ ≤ 1 → top (handleDisc z).1 = 1 - √(max 0 (1 - z.re ^ 2)) / 4 ∧
      height (handleDisc z).2 = 1 - |z.im| / 4 := fun z hz => by
    obtain ⟨h1, h2⟩ := handleDisc_data (hz.trans one_le_two)
    refine ⟨?_, h2⟩
    rw [top, h1, discAngle_spec.2.1 _ ((abs_re_le_norm z).trans hz), abs_mul, abs_of_pos hd0,
      mul_div_cancel_left₀ _ hd0.ne', sq_abs]
  have hbwd : ∀ t : Torus, Real.arccos (t.1 : ℂ).im ≤ cornerAngle →
      ∃ z : ℂ, |z.re| ≤ 1 ∧ handleDisc z = t ∧
        top t.1 = 1 - √(max 0 (1 - z.re ^ 2)) / 4 ∧ height t.2 = 1 - |z.im| / 4 := by
    intro t ht
    set θ := arg ((t.1 * Circle.exp (-(π / 2)) : Circle) : ℂ)
    set ψ := arg ((t.2 * Circle.exp (-π) : Circle) : ℂ)
    have e1 : Circle.exp (π / 2 + θ) = t.1 := by
      rw [Circle.exp_add, Circle.exp_arg, mul_left_comm, ← Circle.exp_add, add_neg_cancel,
        Circle.exp_zero, mul_one]
    have e2 : Circle.exp (π * (1 + 4 * ψ / π / 4)) = t.2 := by
      rw [show π * (1 + 4 * ψ / π / 4) = π + ψ by field_simp, Circle.exp_add, Circle.exp_arg,
        mul_left_comm, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero, mul_one]
    have hθ : Real.arccos (t.1 : ℂ).im = |θ| := by
      rw [← e1, Circle.coe_exp, exp_ofReal_mul_I_im, add_comm, Real.sin_add_pi_div_two,
        ← Real.cos_abs, Real.arccos_cos (abs_nonneg _) (abs_arg_le_pi _)]
    have hψ : height t.2 = 1 - |ψ| / π := by
      rw [← e2, show π * (1 + 4 * ψ / π / 4) = ψ + π by field_simp; ring, height, Circle.coe_exp,
        exp_ofReal_mul_I_re, Real.cos_add_pi, Real.arccos_neg, ← Real.cos_abs,
        Real.arccos_cos (abs_nonneg _) (abs_arg_le_pi _)]
      field_simp
      rfl
    have hx : |θ / cornerAngle| ≤ 1 := by
      rw [abs_div, abs_of_pos hd0, div_le_one hd0, ← hθ]
      exact ht
    refine ⟨⟨θ / cornerAngle, 4 * ψ / π⟩, hx, Prod.ext ?_ e2, ?_, ?_⟩
    · show Circle.exp (π / 2 + discAngle (θ / cornerAngle)) = t.1
      rw [discAngle_spec.2.1 _ hx, mul_div_cancel₀ _ hd0.ne', e1]
    · rw [top, hθ, div_pow, sq_abs, ← div_pow]
    · rw [hψ, abs_div, abs_mul, abs_of_pos Real.pi_pos]
      norm_num
      ring
  have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [Complex.sq_norm, normSq_apply]; ring
  refine ⟨ext fun t => ⟨?_, fun (ht : top t.1 < height t.2) => ?_⟩,
    ext fun t => ⟨?_, fun ⟨ht, him⟩ => ?_⟩⟩
  · rintro ⟨z, hz, rfl⟩
    rw [mem_ball_zero_iff] at hz
    obtain ⟨h1, h2⟩ := hfwd z hz.le
    show top _ < height _
    rw [h1, h2]
    have : |z.im| < √(max 0 (1 - z.re ^ 2)) := by
      rw [Real.lt_sqrt (abs_nonneg _), sq_abs]
      exact lt_of_lt_of_le (by nlinarith [hsq z, norm_nonneg z]) (le_max_right _ _)
    linarith
  · have hlt : top t.1 < 1 := ht.trans_le (height_mem _).2
    have him : -(3 / 5) < (t.1 : ℂ).im := not_le.1 fun h =>
      hlt.ne ((top_eq_one_iff (Circle.norm_coe t.1)).2 h)
    obtain ⟨z, hx, hz, h1, h2⟩ := hbwd t (Real.arccos_le_arccos him.le)
    refine ⟨z, mem_ball_zero_iff.2 ?_, hz⟩
    rw [h1, h2] at ht
    have h3 : |z.im| < √(max 0 (1 - z.re ^ 2)) := by linarith
    rw [Real.lt_sqrt (abs_nonneg _), sq_abs] at h3
    rcases max_cases 0 (1 - z.re ^ 2) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at h3
    · nlinarith [sq_nonneg z.im]
    · nlinarith [hsq z, norm_nonneg z]
  · rintro ⟨z, hz, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hz
    have hx : |z.re| ≤ 1 := (abs_re_le_norm z).trans hz.le
    obtain ⟨h1, h2⟩ := hfwd z hz.le
    refine ⟨?_, ?_⟩
    · have h := hsq z
      rw [hz] at h
      rw [h1, h2, show 1 - z.re ^ 2 = z.im ^ 2 by linarith, max_eq_right (sq_nonneg _),
        Real.sqrt_sq_eq_abs]
    · have him := abs_le.1 ((abs_im_le_norm _).trans (Circle.norm_coe (handleDisc z).1).le)
      rw [← Real.strictAntiOn_arccos.le_iff_ge him
        (⟨by norm_num, by norm_num⟩ : (-(3 / 5) : ℝ) ∈ Icc (-1) 1),
        (handleDisc_data (hz.le.trans one_le_two)).1, discAngle_spec.2.1 _ hx, abs_mul,
        abs_of_pos hd0]
      exact mul_le_of_le_one_right hd0.le hx
  · obtain ⟨z, hx, hz, h1, h2⟩ := hbwd t (Real.arccos_le_arccos him)
    refine ⟨z, mem_sphere_zero_iff_norm.2 ?_, hz⟩
    rw [h1, h2] at ht
    have hx2 : 0 ≤ 1 - z.re ^ 2 := sub_nonneg.2 ((sq_le_one_iff_abs_le_one _).2 hx)
    have h3 : |z.im| = √(1 - z.re ^ 2) := by
      rw [max_eq_right hx2] at ht
      linarith
    have h4 : z.im ^ 2 = 1 - z.re ^ 2 := by rw [← sq_abs, h3, Real.sq_sqrt hx2]
    refine (sq_eq_sq₀ (norm_nonneg z) zero_le_one).1 ?_
    rw [hsq, h4]
    ring

/-- A disc in the torus and a map of the rest onto the half disc less a hole: it folds along the
second coordinate, is two to one off the folds, which lie over the straight part and the inner
circle, and takes the circle of the disc to the semicircle. -/
theorem exists_handleMap :
    ∃ (d : ℂ → Torus) (Z : Torus → ℂ), ContinuousOn d (closedBall 0 2) ∧
      InjOn d (closedBall 0 2) ∧ ContinuousOn Z (d '' ball 0 1)ᶜ ∧
      MapsTo Z (d '' ball 0 1)ᶜ halfHandle ∧
      (∀ p ∈ halfHandle, ∀ b : Bool, ∃ t ∈ (d '' ball 0 1)ᶜ, Z t = p ∧
        if b then 0 ≤ (t.2 : ℂ).im else (t.2 : ℂ).im ≤ 0) ∧
      (∀ t ∈ (d '' ball 0 1)ᶜ, ∀ t' ∈ (d '' ball 0 1)ᶜ, Z t = Z t' →
        t.1 = t'.1 ∧ (t.2 : ℂ).re = (t'.2 : ℂ).re) ∧
      (∀ t ∈ (d '' ball 0 1)ᶜ, ((t.2 : ℂ).im = 0 ↔ Z t ∈ halfHandleRim)) ∧
      (∀ t ∈ (d '' ball 0 1)ᶜ, ‖Z t‖ = 2 / 5 ↔ t ∈ d '' sphere 0 1) := by
  obtain ⟨hball, hsphere⟩ := handleDisc_image
  set T : Set Torus := (handleDisc '' ball 0 1)ᶜ
  have hT : ∀ t : Torus, t ∈ T ↔ height t.2 ≤ top t.1 := fun t => by
    simp [T, hball]
  set s : Torus → ℝ := fun t => height t.2 / top t.1 with hs
  set r : Torus → ℝ := fun t => 1 / 20 + s t * ((gaugeInv t.1)⁻¹ - 1 / 20) with hr
  set Z : Torus → ℂ := fun t => ⟨0, 3 / 10⟩ + r t * (t.1 : ℂ) with hZ
  have htop : ∀ w, 0 < top w := fun w => by linarith [(top_mem w).1]
  have hG : ∀ w : Circle, 1 / 20 < (gaugeInv (w : ℂ))⁻¹ := fun w => by
    have := gaugeInv_le (Circle.norm_coe w)
    rw [lt_inv_comm₀ (by norm_num) (gaugeInv_pos _)]
    linarith
  have hs01 : ∀ t ∈ T, 0 ≤ s t ∧ s t ≤ 1 := fun t ht =>
    ⟨div_nonneg (height_mem _).1 (htop _).le, (div_le_one (htop _)).2 ((hT t).1 ht)⟩
  have hr1 : ∀ t ∈ T, 1 / 20 ≤ r t ∧ r t * gaugeInv (t.1 : ℂ) ≤ 1 := fun t ht => by
    obtain ⟨h0, h1⟩ := hs01 t ht
    have := hG t.1
    refine ⟨by simp only [hr]; nlinarith, ?_⟩
    rw [← le_div_iff₀ (gaugeInv_pos _), one_div]
    simp only [hr]
    nlinarith
  have hfull : ∀ t ∈ T, r t * gaugeInv (t.1 : ℂ) = 1 ↔ height t.2 = top t.1 := fun t ht => by
    have := hG t.1
    rw [← eq_div_iff (gaugeInv_pos _).ne', one_div, ← div_eq_one_iff_eq (htop _).ne']
    refine ⟨fun h => ?_, fun h => by simp [hr, hs, h]⟩
    simp only [hr] at h
    nlinarith
  have hdist : ∀ t ∈ T, ‖Z t - ⟨0, 3 / 10⟩‖ = r t := fun t ht => by
    rw [hZ, add_sub_cancel_left, norm_mul, norm_real, Circle.norm_coe, mul_one,
      Real.norm_of_nonneg (le_trans (by norm_num) (hr1 t ht).1)]
  refine ⟨handleDisc, Z, continuous_handleDisc.continuousOn, injOn_handleDisc, ?_, fun t ht => ?_,
    fun p hp b => ?_, fun t ht t' ht' e => ?_, fun t ht => ?_,
    fun t ht => ⟨fun e => ?_, fun hs' => ?_⟩⟩
  · have hw : Continuous fun t : Torus => (t.1 : ℂ) := continuous_subtype_val.comp continuous_fst
    have hh : Continuous fun t : Torus => height t.2 :=
      (Real.continuous_arccos.comp (continuous_re.comp
        (continuous_subtype_val.comp continuous_snd))).div_const _
    exact (continuous_const.add ((continuous_ofReal.comp (continuous_const.add
      ((hh.div (continuous_top.comp hw) fun t => (htop _).ne').mul
        (((continuous_gaugeInv.comp hw).inv₀ fun t => (gaugeInv_pos _).ne').sub
          continuous_const)))).mul hw)).continuousOn
  · obtain ⟨h1, h2⟩ := hr1 t ht
    obtain ⟨him, hn⟩ := (mem_iff_mul_gaugeInv (Circle.norm_coe t.1)
      (le_trans (by norm_num) h1)).1.2 h2
    exact ⟨him, hn, (hdist t ht).symm ▸ h1⟩
  · obtain ⟨him, hn, hc⟩ := hp
    set u := p - ⟨0, 3 / 10⟩
    have hu : 0 < ‖u‖ := lt_of_lt_of_le (by norm_num) hc
    let w : Circle := ⟨u / (‖u‖ : ℂ), mem_sphere_zero_iff_norm.2 (by simp [hu.ne'])⟩
    have hp' : p = ⟨0, 3 / 10⟩ + (‖u‖ : ℂ) * (w : ℂ) := by
      show p = _ + (‖u‖ : ℂ) * (u / (‖u‖ : ℂ))
      rw [mul_div_cancel₀ _ (by simp [hu.ne'])]
      simp [u]
    have hle := (mem_iff_mul_gaugeInv (Circle.norm_coe w) hu.le).1.1 (hp' ▸ ⟨him, hn⟩)
    have hGw := hG w
    set c := (‖u‖ - 1 / 20) / ((gaugeInv (w : ℂ))⁻¹ - 1 / 20)
    have hc0 : 0 ≤ c := div_nonneg (sub_nonneg.2 hc) (by linarith)
    have hc1 : c ≤ 1 := by
      rw [div_le_one (by linarith)]
      have := (le_div_iff₀ (gaugeInv_pos (w : ℂ))).2 hle
      rw [one_div] at this
      linarith
    have htw := top_mem (w : ℂ)
    have ha : 0 ≤ c * top w ∧ c * top w ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    have hpa : |π * (c * top w)| ≤ π := by
      rw [abs_mul, abs_of_pos Real.pi_pos, abs_of_nonneg ha.1]
      nlinarith [Real.pi_pos]
    set φ := if b then Circle.exp (π * (c * top w)) else Circle.exp (-(π * (c * top w))) with hφ
    have hh : height φ = c * top w := by
      rw [hφ]
      split_ifs <;>
        rw [height_exp (by simpa using hpa)] <;>
        simp [abs_mul, abs_of_pos Real.pi_pos, abs_of_nonneg ha.1, Real.pi_ne_zero]
    have ht : (w, φ) ∈ T := (hT _).2 (by rw [hh]; nlinarith)
    have hsin : 0 ≤ Real.sin (π * (c * top w)) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos]) (le_of_abs_le hpa)
    refine ⟨(w, φ), ht, ?_, ?_⟩
    · have : r (w, φ) = ‖u‖ := by
        simp only [hr, hs, hh, mul_div_assoc, div_self (htop _).ne', mul_one, c]
        rw [div_mul_cancel₀ _ (by linarith)]
        ring
      simp only [hZ, this, ← hp']
    · simp only [hφ]
      cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;>
        rw [Circle.coe_exp, exp_ofReal_mul_I_im] <;>
        simp [hsin]
  · have hrr : r t = r t' := by rw [← hdist t ht, ← hdist t' ht', e]
    have hw : t.1 = t'.1 := by
      have : (r t : ℂ) ≠ 0 := ofReal_ne_zero.2 (lt_of_lt_of_le (by norm_num) (hr1 t ht).1).ne'
      simp only [hZ, ← hrr] at e
      exact Subtype.ext (mul_left_cancel₀ this (add_left_cancel e))
    refine ⟨hw, ?_⟩
    simp only [hr, ← hw] at hrr
    have hsame : s t = s t' := by nlinarith [hG t.1]
    simp only [hs, ← hw] at hsame
    rw [div_left_inj' (htop _).ne', height, height, div_left_inj' Real.pi_ne_zero] at hsame
    have := fun φ : Circle => abs_le.1 ((abs_re_le_norm (φ : ℂ)).trans (Circle.norm_coe φ).le)
    exact (Real.arccos_inj (this _).1 (this _).2 (this _).1 (this _).2).1 hsame
  · obtain ⟨h1, h2⟩ := hr1 t ht
    obtain ⟨-, hedge, -⟩ := mem_iff_mul_gaugeInv (Circle.norm_coe t.1) (t := r t) (by linarith)
    have hmax : r t * (-(t.1 : ℂ).im / (3 / 10)) ≤ r t * gaugeInv (t.1 : ℂ) :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith)
    rw [height_eq_iff_im, halfHandleRim, mem_ofPred_eq, hdist t ht,
      show (Z t).im = (⟨0, 3 / 10⟩ + r t * (t.1 : ℂ) : ℂ).im from rfl, hedge]
    have hh := height_mem t.2
    have hle := (hT t).1 ht
    constructor
    · rintro (h0 | h0)
      · exact Or.inr (by simp [hr, hs, h0])
      · left
        have htp : top (t.1 : ℂ) = 1 := le_antisymm (top_mem _).2 (h0 ▸ hle)
        have hfl := (hfull t ht).2 (h0.trans htp.symm)
        have him := (top_eq_one_iff (Circle.norm_coe t.1)).1 htp
        -- below the corners the straight part is the nearer
        refine le_antisymm (hmax.trans hfl.le) ?_
        rw [← hfl]
        refine mul_le_mul_of_nonneg_left (max_le ?_ le_rfl) (by linarith)
        rw [inv_le_iff_one_le_mul₀ (reach_pos _)]
        have hs' : 8 / 25 ≤ √((3 / 10) ^ 2 * (t.1 : ℂ).im ^ 2 + 7 / 100) :=
          Real.le_sqrt_of_sq_le (by nlinarith)
        have hC : 1 / 2 ≤ reach (t.1 : ℂ) := by rw [reach]; linarith
        have ha : 2 ≤ -(t.1 : ℂ).im / (3 / 10) := by linarith
        nlinarith [mul_le_mul ha hC (by norm_num) (by linarith)]
    · rintro (h0 | h0)
      · have hfl : r t * gaugeInv (t.1 : ℂ) = 1 := le_antisymm h2 (h0 ▸ hmax)
        have hht := (hfull t ht).1 hfl
        have hm : gaugeInv (t.1 : ℂ) = -(t.1 : ℂ).im / (3 / 10) :=
          mul_left_cancel₀ (by linarith : r t ≠ 0) (hfl.trans h0.symm)
        right
        rw [hht, top_eq_one_iff (Circle.norm_coe t.1)]
        have hle' : (reach (t.1 : ℂ))⁻¹ ≤ -(t.1 : ℂ).im / (3 / 10) := hm ▸ le_max_left _ _
        rw [inv_le_iff_one_le_mul₀ (reach_pos _)] at hle'
        by_contra hgt
        rw [not_le] at hgt
        rcases le_or_gt 0 (t.1 : ℂ).im with hy | hy
        · nlinarith [reach_pos (t.1 : ℂ)]
        · have hs' : √((3 / 10) ^ 2 * (t.1 : ℂ).im ^ 2 + 7 / 100) < 8 / 25 :=
            (Real.sqrt_lt' (by norm_num)).2 (by nlinarith)
          have hC : reach (t.1 : ℂ) < 1 / 2 := by rw [reach]; linarith
          have ha : -(t.1 : ℂ).im / (3 / 10) < 2 := by linarith
          nlinarith [mul_lt_mul'' ha hC (by linarith) (reach_pos _).le]
      · left
        have := hG t.1
        simp only [hr] at h0
        have : s t = 0 := by nlinarith
        simpa [hs, (htop _).ne'] using this
  · obtain ⟨h1, h2⟩ := hr1 t ht
    have he := (mem_iff_mul_gaugeInv (Circle.norm_coe t.1) (t := r t) (by linarith)).2.2.1 e
    have hfl : r t * gaugeInv (t.1 : ℂ) = 1 :=
      le_antisymm h2 (he ▸ mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith))
    have hm : gaugeInv (t.1 : ℂ) = (reach (t.1 : ℂ))⁻¹ :=
      mul_left_cancel₀ (by linarith : r t ≠ 0) (hfl.trans he.symm)
    refine hsphere.symm.subset ⟨(hfull t ht).1 hfl, ?_⟩
    have hle' : -(t.1 : ℂ).im / (3 / 10) ≤ (reach (t.1 : ℂ))⁻¹ := hm ▸ le_max_right _ _
    rw [← one_div, le_div_iff₀ (reach_pos _)] at hle'
    by_contra hlt
    rw [not_le] at hlt
    have hs' : 8 / 25 < √((3 / 10) ^ 2 * (t.1 : ℂ).im ^ 2 + 7 / 100) :=
      Real.lt_sqrt_of_sq_lt (by nlinarith)
    have hC : 1 / 2 < reach (t.1 : ℂ) := by rw [reach]; linarith
    have ha : 2 < -(t.1 : ℂ).im / (3 / 10) := by linarith
    nlinarith [mul_lt_mul'' ha hC (by norm_num) (by norm_num)]
  · obtain ⟨hht, him⟩ := hsphere.subset hs'
    obtain ⟨h1, h2⟩ := hr1 t ht
    rw [(mem_iff_mul_gaugeInv (Circle.norm_coe t.1) (t := r t) (by linarith)).2.2]
    have hfl := (hfull t ht).2 hht
    have hm : -(t.1 : ℂ).im / (3 / 10) ≤ (reach (t.1 : ℂ))⁻¹ := by
      rcases le_or_gt 0 (t.1 : ℂ).im with hy | hy
      · exact le_trans (by linarith) (inv_nonneg.2 (reach_pos _).le)
      · have hs' : √((3 / 10) ^ 2 * (t.1 : ℂ).im ^ 2 + 7 / 100) ≤ 8 / 25 :=
          (Real.sqrt_le_left (by norm_num)).2 (by nlinarith)
        have hC : reach (t.1 : ℂ) ≤ 1 / 2 := by rw [reach]; linarith
        have ha : -(t.1 : ℂ).im / (3 / 10) ≤ 2 := by linarith
        rw [← one_div, le_div_iff₀ (reach_pos _)]
        nlinarith [mul_le_mul ha hC (reach_pos _).le zero_le_two]
    rwa [gaugeInv, max_eq_left hm] at hfl

end Canon.BaseEmbedding
