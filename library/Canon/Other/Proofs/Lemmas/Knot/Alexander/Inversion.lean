import Canon.Other.Proofs.Lemmas.Knot.Alexander.Roundable
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# Inversion at the south pole and turns of the round sphere

The inversion at the south pole exchanges the round sphere less the pole with the horizontal plane,
and the ball with the upper half space. Some linear diffeomorphism that keeps the sphere takes a
given point of it to the south pole.

## Main definitions

* `Canon.Alexander.south`, `Canon.Alexander.southInversion`
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.Alexander

/-- The south pole of the round sphere. -/
def south : ℂ × ℝ := (0, -1)

/-- The inversion in the sphere about the south pole of square radius two; the pole goes to
itself. -/
def southInversion (p : ℂ × ℝ) : ℂ × ℝ :=
  ((2 / sqNorm (p - south)) • p.1, 2 * (p.2 + 1) / sqNorm (p - south) - 1)

/-- The square norm vanishes only at the origin. -/
lemma sqNorm_pos {p : ℂ × ℝ} (hp : p ≠ 0) : 0 < sqNorm p := by
  by_contra h
  have h' : ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ 0 := not_lt.1 h
  refine hp (Prod.ext (norm_eq_zero.1 ?_) ?_)
  · exact pow_eq_zero_iff two_ne_zero |>.1
      (le_antisymm (by linarith [sq_nonneg p.2]) (sq_nonneg _))
  · exact pow_eq_zero_iff two_ne_zero |>.1
      (le_antisymm (by linarith [sq_nonneg ‖p.1‖]) (sq_nonneg _))

/-- Off the pole the denominator of the inversion is positive. -/
lemma sqNorm_sub_south_pos {p : ℂ × ℝ} (hp : p ≠ south) : 0 < sqNorm (p - south) :=
  sqNorm_pos (sub_ne_zero.2 hp)

/-- The denominator of the inversion in coordinates. -/
lemma sqNorm_sub_south (p : ℂ × ℝ) : sqNorm (p - south) = ‖p.1‖ ^ 2 + (p.2 + 1) ^ 2 := by
  simp [sqNorm, south]

/-- The inversion is smooth off the pole. -/
lemma contDiffAt_southInversion {p : ℂ × ℝ} (hp : p ≠ south) :
    ContDiffAt ℝ ∞ southInversion p := by
  have hd : ContDiffAt ℝ ∞ (fun q : ℂ × ℝ => sqNorm (q - south)) p :=
    (contDiff_sqNorm.comp (contDiff_id.sub contDiff_const)).contDiffAt
  have h0 := (sqNorm_sub_south_pos hp).ne'
  exact ((contDiffAt_const.div hd h0).smul contDiffAt_fst).prodMk
    (((contDiffAt_const.mul (contDiffAt_snd.add contDiffAt_const)).div hd h0).sub contDiffAt_const)

/-- Inverting moves the pole to itself. -/
@[simp] lemma southInversion_south : southInversion south = south := by
  simp [southInversion, south, sqNorm]

/-- The product of the square distances to the pole of a point and its image is four. -/
lemma sqNorm_southInversion_sub {p : ℂ × ℝ} (hp : p ≠ south) :
    sqNorm (southInversion p - south) = 4 / sqNorm (p - south) := by
  have h := sqNorm_sub_south_pos hp
  rw [sqNorm_sub_south] at h
  rw [sqNorm_sub_south, southInversion]
  simp only [norm_smul, Real.norm_eq_abs, sub_add_cancel, sqNorm_sub_south, mul_pow, sq_abs,
    div_pow]
  field_simp
  ring

/-- Off the pole nothing goes to the pole. -/
lemma southInversion_ne_south {p : ℂ × ℝ} (hp : p ≠ south) : southInversion p ≠ south := fun h => by
  have := sqNorm_southInversion_sub hp
  rw [h, sub_self] at this
  have h0 : sqNorm (0 : ℂ × ℝ) = 0 := by simp [sqNorm]
  rw [h0] at this
  exact (div_pos four_pos (sqNorm_sub_south_pos hp)).ne this

/-- The inversion is an involution. -/
lemma southInversion_southInversion (p : ℂ × ℝ) : southInversion (southInversion p) = p := by
  rcases eq_or_ne p south with rfl | hp
  · simp
  have hD := (sqNorm_sub_south_pos hp).ne'
  unfold southInversion at *
  have h := sqNorm_southInversion_sub hp
  unfold southInversion at h
  rw [h]
  refine Prod.ext ?_ ?_
  · simp only [smul_smul]
    rw [show 2 / (4 / sqNorm (p - south)) * (2 / sqNorm (p - south)) = 1 by field_simp; ring,
      one_smul]
  · simp only [sub_add_cancel]
    field_simp
    ring

/-- The height of the image measures how far inside the sphere the point is. -/
lemma southInversion_snd {p : ℂ × ℝ} (hp : p ≠ south) :
    (southInversion p).2 = (1 - sqNorm p) / sqNorm (p - south) := by
  have h := (sqNorm_sub_south_pos hp).ne'
  rw [sqNorm_sub_south] at h
  simp only [southInversion, sqNorm_sub_south]
  rw [div_sub_one h, sqNorm]
  congr 1
  ring

/-- The sphere goes to the horizontal plane. -/
lemma southInversion_snd_eq_zero_iff {p : ℂ × ℝ} (hp : p ≠ south) :
    (southInversion p).2 = 0 ↔ sqNorm p = 1 := by
  rw [southInversion_snd hp, div_eq_zero_iff, sub_eq_zero]
  simp [(sqNorm_sub_south_pos hp).ne', eq_comm]

/-- The ball goes to the upper half space. -/
lemma southInversion_snd_pos_iff {p : ℂ × ℝ} (hp : p ≠ south) :
    0 < (southInversion p).2 ↔ sqNorm p < 1 := by
  rw [southInversion_snd hp, div_pos_iff_of_pos_right (sqNorm_sub_south_pos hp), sub_pos]

/-- A linear diffeomorphism that keeps the square norm takes a given point of the sphere to the
south pole. -/
theorem exists_turn_to_south {w : ℂ × ℝ} (hw : sqNorm w = 1) :
    ∃ R : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), (∀ p, sqNorm (R p) = sqNorm p) ∧ R w = south := by
  let e : WithLp 2 (ℂ × ℝ) ≃L[ℝ] ℂ × ℝ := WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℝ
  have he : ∀ u, sqNorm (e u) = ‖u‖ ^ 2 := fun u => by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp [sqNorm, e]
  have hn : ‖e.symm w‖ = ‖e.symm south‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (e.symm w)), ← Real.sqrt_sq (norm_nonneg (e.symm south)),
      ← he, ← he, e.apply_symm_apply, e.apply_symm_apply, hw]
    simp [sqNorm, south]
  let ρ := (ℝ ∙ (e.symm w - e.symm south))ᗮ.reflection
  refine ⟨((e.symm.trans ρ.toContinuousLinearEquiv).trans e).toDiffeomorph, fun p => ?_, ?_⟩
  · show sqNorm (e (ρ (e.symm p))) = sqNorm p
    rw [he, LinearIsometryEquiv.norm_map, ← he, e.apply_symm_apply]
  · show e (ρ (e.symm w)) = south
    rw [Submodule.reflection_sub hn, e.apply_symm_apply]

end Canon.Alexander

end
