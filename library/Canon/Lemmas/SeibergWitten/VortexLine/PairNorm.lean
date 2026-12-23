/-
The lengths of the quaternions of a pair of a connection and a spinor.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.TubeMode

/-!
# The lengths of pairs of quaternions

We bound the connection and the spinor by the pair of quaternions that stands for them, and drop the
multiplier of gauge fixing from it.

## Main definition

* `SeibergWitten.VortexLine.dropMultiplier`: the pair without the multiplier.

## Main results

* `SeibergWitten.VortexLine.norm_pairValue_fst_sq`: the lengths of the two quaternions.
* `SeibergWitten.VortexLine.norm_le_extendedSection`: bounds of the connection and the spinor.
-/

open Complex MonopoleFloer FurtherProofs.MonopoleKnot
open scoped Quaternion

noncomputable section

namespace SeibergWitten.VortexLine

theorem norm_pairValue_le_add (x y : EuclideanSpace ℂ (Fin 2)) :
    ‖pairValue x y‖ ≤ ‖x‖ + ‖y‖ := by
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [norm_pairValue_sq]
  nlinarith [norm_nonneg x, norm_nonneg y]

/-- The norms of the two quaternions of a pair. -/
theorem norm_pairValue_fst_sq (x y : EuclideanSpace ℂ (Fin 2)) :
    ‖(pairValue x y).fst‖ ^ 2 = ‖x 0‖ ^ 2 + ‖y 0‖ ^ 2 ∧
      ‖(pairValue x y).snd‖ ^ 2 = ‖x 1‖ ^ 2 + ‖y 1‖ ^ 2 := by
  have h (q : ℍ[ℝ]) : ‖q‖ ^ 2 = q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  rw [h, h]
  simp only [pairValue_components, Complex.sq_norm, normSq_apply]
  constructor <;> ring

theorem norm_pairValue_fst_le (x y : EuclideanSpace ℂ (Fin 2)) :
    ‖(pairValue x y).fst‖ ≤ ‖x 0‖ + ‖y 0‖ ∧ ‖(pairValue x y).snd‖ ≤ ‖x 1‖ + ‖y 1‖ ∧
      ‖x 1‖ ≤ ‖(pairValue x y).snd‖ := by
  obtain ⟨h1, h2⟩ := norm_pairValue_fst_sq x y
  refine ⟨?_, ?_, ?_⟩ <;> refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  · rw [h1]
    nlinarith [norm_nonneg (x 0), norm_nonneg (y 0)]
  · rw [h2]
    nlinarith [norm_nonneg (x 1), norm_nonneg (y 1)]
  · rw [h2]
    nlinarith [norm_nonneg (y 1)]

/-- The connection and the spinor are bounded by the section. -/
theorem norm_le_extendedSection {Y : Type*} (w : Extended Y) (y : Y) :
    ‖w.2.1 y‖ ≤ 2 * ‖(extendedSection w y).fst‖ ∧ ‖w.2.2 y‖ = ‖(extendedSection w y).snd‖ := by
  refine ⟨(pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_, rfl⟩
  have h (q : ℍ[ℝ]) : |q.imI| ≤ ‖q‖ ∧ |q.imJ| ≤ ‖q‖ ∧ |q.imK| ≤ ‖q‖ := by
    have h1 : ‖q‖ ^ 2 = q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by
      rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    refine ⟨?_, ?_, ?_⟩ <;> refine abs_le_of_sq_le_sq ?_ (norm_nonneg q) <;> rw [h1] <;>
      nlinarith [sq_nonneg q.re, sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]
  obtain ⟨h1, h2, h3⟩ := h (extendedSection w y).fst
  rw [extendedSection_apply] at h1 h2 h3 ⊢
  rw [Real.norm_eq_abs]
  fin_cases k
  · simp [imQ_imI, abs_mul] at h1 ⊢
    linarith
  · simp [imQ_imJ, abs_mul] at h2 ⊢
    linarith
  · simp [imQ_imK, abs_mul] at h3 ⊢
    linarith

/-- The pair of quaternions without the multiplier of gauge fixing. -/
def dropMultiplier : SpinorPair →L[ℝ] SpinorPair := LinearMap.toContinuousLinearMap
  { toFun := fun V => WithLp.toLp 2 (V.fst.im, V.snd)
    map_add' := fun V W => pair_ext (by ext <;> simp) rfl
    map_smul' := fun c V => pair_ext (by ext <;> simp) rfl }

theorem dropMultiplier_apply (V : SpinorPair) :
    dropMultiplier V = WithLp.toLp 2 (V.fst.im, V.snd) := rfl

theorem extendedSection_snd {Y : Type*} (w : Extended Y) (y : Y) :
    extendedSection (0, w.2) y = dropMultiplier (extendedSection w y) := by
  rw [dropMultiplier_apply]
  refine pair_ext ?_ rfl
  ext <;> simp [extendedSection_apply, imQ_re]

theorem norm_dropMultiplier_le (V : SpinorPair) : ‖dropMultiplier V‖ ≤ ‖V‖ := by
  have h (q : ℍ[ℝ]) : ‖q‖ ^ 2 = q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  refine abs_le_of_sq_le_sq' ?_ (norm_nonneg V) |>.2
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, dropMultiplier_apply]
  change ‖V.fst.im‖ ^ 2 + ‖V.snd‖ ^ 2 ≤ _
  rw [h, h V.fst, Quaternion.re_im, Quaternion.imI_im, Quaternion.imJ_im, Quaternion.imK_im]
  nlinarith [sq_nonneg V.fst.re]

theorem dropMultiplier_pairValue {x y : EuclideanSpace ℂ (Fin 2)} (h : (y 0).re = 0) :
    dropMultiplier (pairValue x y) = pairValue x y := by
  rw [dropMultiplier_apply]
  refine pair_ext ?_ rfl
  ext <;> simp [pairValue_components, h]

end SeibergWitten.VortexLine
