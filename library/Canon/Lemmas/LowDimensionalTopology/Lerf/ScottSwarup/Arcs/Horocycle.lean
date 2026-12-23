/-
Horocycles at orbit points of a matrix group.
-/
import Canon.Lemmas.LowDimensionalTopology.Lerf.ScottSwarup.Core.ParabolaModel
import Canon.Lemmas.Teichmuller.Moebius
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Vectors as horocycles

A vector `v` of the plane is a horocycle of the hyperbolic plane, and the squared length of
`A v` says how deep the point `A⁻¹ i` lies in it.  If every point of the segment from `i` to an
orbit point is near the orbit, then a short image of `v` forces a much shorter one.

## Main definitions and results

* `LowDimensionalTopology.Lerf.PlaneVec.act`, `sqNorm`, `det₂`, `matNorm`: the algebra.
* `LowDimensionalTopology.Lerf.PlaneVec.exists_short_image`: the key estimate.
-/

open scoped MatrixGroups UpperHalfPlane

noncomputable section

namespace LowDimensionalTopology.Lerf.PlaneVec

/-- A matrix applied to a vector. -/
def act (A : SL(2, ℝ)) (v : ℝ × ℝ) : ℝ × ℝ :=
  (A 0 0 * v.1 + A 0 1 * v.2, A 1 0 * v.1 + A 1 1 * v.2)

/-- The squared length. -/
def sqNorm (v : ℝ × ℝ) : ℝ := v.1 ^ 2 + v.2 ^ 2

/-- The area of two vectors. -/
def det₂ (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

/-- The sum of the squares of the entries. -/
def matNorm (A : SL(2, ℝ)) : ℝ := A 0 0 ^ 2 + A 0 1 ^ 2 + A 1 0 ^ 2 + A 1 1 ^ 2

theorem act_mul (A B : SL(2, ℝ)) (v : ℝ × ℝ) : act (A * B) v = act A (act B v) := by
  refine Prod.ext ?_ ?_ <;>
    simp only [act, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem act_one (v : ℝ × ℝ) : act 1 v = v := by simp [act]

theorem act_neg (A : SL(2, ℝ)) (v : ℝ × ℝ) : act (-A) v = -act A v := by
  refine Prod.ext ?_ ?_ <;>
    simp only [act, Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, Prod.fst_neg,
      Prod.snd_neg] <;> ring

theorem act_smul (A : SL(2, ℝ)) (t : ℝ) (v : ℝ × ℝ) : act A (t • v) = t • act A v := by
  refine Prod.ext ?_ ?_ <;> simp only [act, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

theorem act_add (A : SL(2, ℝ)) (u v : ℝ × ℝ) : act A (u + v) = act A u + act A v := by
  refine Prod.ext ?_ ?_ <;> simp only [act, Prod.fst_add, Prod.snd_add] <;> ring

theorem det₂_act (A : SL(2, ℝ)) (u v : ℝ × ℝ) : det₂ (act A u) (act A v) = det₂ u v := by
  simp only [det₂, act]
  linear_combination (u.1 * v.2 - u.2 * v.1) * Teichmuller.sl2_det A

theorem sqNorm_nonneg (v : ℝ × ℝ) : 0 ≤ sqNorm v := by unfold sqNorm; positivity

theorem sqNorm_eq_zero {v : ℝ × ℝ} : sqNorm v = 0 ↔ v = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [h, sqNorm]⟩
  unfold sqNorm at h
  refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_zero, Prod.snd_zero] <;>
    nlinarith [sq_nonneg v.1, sq_nonneg v.2]

theorem sqNorm_smul (t : ℝ) (v : ℝ × ℝ) : sqNorm (t • v) = t ^ 2 * sqNorm v := by
  simp only [sqNorm, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

theorem sqNorm_neg (v : ℝ × ℝ) : sqNorm (-v) = sqNorm v := by simp [sqNorm]

theorem sqNorm_le_two_mul (u v : ℝ × ℝ) : sqNorm u ≤ 2 * sqNorm (u + v) + 2 * sqNorm v := by
  simp only [sqNorm, Prod.fst_add, Prod.snd_add]
  nlinarith [sq_nonneg (u.1 + 2 * v.1), sq_nonneg (u.2 + 2 * v.2)]

theorem det₂_sq_le (u v : ℝ × ℝ) : det₂ u v ^ 2 ≤ sqNorm u * sqNorm v := by
  simp only [det₂, sqNorm]
  nlinarith [sq_nonneg (u.1 * v.1 + u.2 * v.2)]

theorem sqNorm_act_le (A : SL(2, ℝ)) (v : ℝ × ℝ) : sqNorm (act A v) ≤ matNorm A * sqNorm v := by
  simp only [sqNorm, act, matNorm]
  nlinarith [sq_nonneg (A 0 0 * v.2 - A 0 1 * v.1), sq_nonneg (A 1 0 * v.2 - A 1 1 * v.1)]

theorem two_le_matNorm (A : SL(2, ℝ)) : 2 ≤ matNorm A := by
  simp only [matNorm]
  nlinarith [Teichmuller.sl2_det A, sq_nonneg (A 0 0 - A 1 1), sq_nonneg (A 0 1 + A 1 0)]

/-- The point in which the horocycles have the depths given by `A`. -/
def point (A : SL(2, ℝ)) : ℍ := A⁻¹ • UpperHalfPlane.I

theorem point_coords (A : SL(2, ℝ)) :
    0 < A 0 0 ^ 2 + A 1 0 ^ 2 ∧
      (point A).re = -(A 0 0 * A 0 1 + A 1 0 * A 1 1) / (A 0 0 ^ 2 + A 1 0 ^ 2) ∧
      (point A).re ^ 2 + (point A).im ^ 2 =
        (A 0 1 ^ 2 + A 1 1 ^ 2) / (A 0 0 ^ 2 + A 1 0 ^ 2) ∧
      (point A).im * (A 0 0 ^ 2 + A 1 0 ^ 2) = 1 := by
  have hinv : ((A⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = !![A 1 1, -A 0 1; -A 1 0, A 0 0] := by
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  obtain ⟨hd, hre, hN⟩ := parabolaPoint_smul A⁻¹ UpperHalfPlane.I
  simp only [hinv, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, UpperHalfPlane.I_re, UpperHalfPlane.I_im,
    mul_zero, zero_add, mul_one, one_pow, neg_sq] at hd hre hN
  have hpos : 0 < A 0 0 ^ 2 + A 1 0 ^ 2 := hd
  refine ⟨hpos, ?_, ?_, ?_⟩
  · show (A⁻¹ • UpperHalfPlane.I).re = _
    rw [hre]; ring
  · show (A⁻¹ • UpperHalfPlane.I).re ^ 2 + (A⁻¹ • UpperHalfPlane.I).im ^ 2 = _
    rw [hN]
  · set D := A 0 0 ^ 2 + A 1 0 ^ 2 with hD
    have h1 : ((point A).im * D) ^ 2 = 1 := by
      have e2 : (point A).re ^ 2 + (point A).im ^ 2 = (A 1 1 ^ 2 + A 0 1 ^ 2) / D := by
        show (A⁻¹ • UpperHalfPlane.I).re ^ 2 + (A⁻¹ • UpperHalfPlane.I).im ^ 2 = _
        rw [hN]; ring
      have e1 : (point A).re = -(A 0 0 * A 0 1 + A 1 0 * A 1 1) / D := by
        show (A⁻¹ • UpperHalfPlane.I).re = _
        rw [hre]; ring
      rw [e1, div_pow] at e2
      field_simp at e2
      rw [mul_pow]
      linear_combination e2 + (A 0 0 * A 1 1 - A 0 1 * A 1 0 + 1) * Teichmuller.sl2_det A
    nlinarith [mul_pos (point A).im_pos hpos]

/-- The depth of a point in the horocycle of a vector, times its height. -/
def height (z : ℍ) (v : ℝ × ℝ) : ℝ := (v.1 - z.re * v.2) ^ 2 + (z.im * v.2) ^ 2

theorem height_point (A : SL(2, ℝ)) (v : ℝ × ℝ) :
    height (point A) v = (point A).im * sqNorm (act A v) := by
  obtain ⟨hD, hre, hN, him⟩ := point_coords A
  have h : height (point A) v = v.1 ^ 2 - 2 * (point A).re * v.1 * v.2 +
      ((point A).re ^ 2 + (point A).im ^ 2) * v.2 ^ 2 := by unfold height; ring
  rw [h, hN, hre, show (point A).im = 1 / (A 0 0 ^ 2 + A 1 0 ^ 2) from
      eq_one_div_of_mul_eq_one_left him]
  simp only [sqNorm, act]
  field_simp
  ring

theorem matNorm_eq_point (A : SL(2, ℝ)) :
    1 + (point A).re ^ 2 + (point A).im ^ 2 = (point A).im * matNorm A := by
  obtain ⟨hD, hre, hN, him⟩ := point_coords A
  rw [add_assoc, hN, show (point A).im = 1 / (A 0 0 ^ 2 + A 1 0 ^ 2) from
    eq_one_div_of_mul_eq_one_left him]
  simp only [matNorm]
  field_simp
  ring

theorem cosh_dist_point_one (A : SL(2, ℝ)) :
    2 * Real.cosh (dist UpperHalfPlane.I (point A)) = matNorm A := by
  have h := matNorm_eq_point A
  rw [UpperHalfPlane.cosh_dist', UpperHalfPlane.I_re, UpperHalfPlane.I_im]
  have := (point A).im_pos.ne'
  field_simp
  linarith

theorem height_le_of_dist (z w : ℍ) (v : ℝ × ℝ) :
    height w v * z.im ≤ 2 * Real.cosh (dist z w) * height z v * w.im := by
  rw [UpperHalfPlane.cosh_dist']
  have hz := z.im_pos
  have hw := w.im_pos
  field_simp
  unfold height
  nlinarith [sq_nonneg ((v.1 - z.re * v.2) * (z.re - w.re) - z.im * (z.im * v.2)),
    sq_nonneg ((v.1 - z.re * v.2) * w.im)]

/-- **The key estimate.**  If every point of the segment from `i` to `point A` is within `R` of
some `point C`, a vector with a short image by `A`, relative to `A`, has an image by such a `C`
which is shorter still. -/
theorem exists_short_image (A : SL(2, ℝ)) {v : ℝ × ℝ} (hv : v ≠ 0) {R : ℝ} {S : Set SL(2, ℝ)}
    (hS : ∀ x : ℍ, parabolaPoint x ∈
      segment ℝ (parabolaPoint UpperHalfPlane.I) (parabolaPoint (point A)) →
        ∃ C ∈ S, dist x (point C) ≤ R) :
    ∃ C ∈ S, sqNorm (act C v) ^ 2 * matNorm A ≤
      16 * Real.cosh R ^ 2 * sqNorm (act A v) * sqNorm v := by
  set σ := sqNorm v with hσ
  set r := sqNorm (act A v) with hr
  set z := point A with hz
  set y := z.im with hy
  have hy0 : 0 < y := z.im_pos
  have hσ0 : 0 < σ := (sqNorm_nonneg v).lt_of_ne (fun h => hv (sqNorm_eq_zero.1 h.symm))
  have hr0 : 0 ≤ r := sqNorm_nonneg _
  have hden : 0 < σ + y * r := by positivity
  set s := σ / (σ + y * r) with hs
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s ≤ 1 := by rw [hs, div_le_one hden]; nlinarith [mul_nonneg hy0.le hr0]
  have hmem : (1 - s) • parabolaPoint UpperHalfPlane.I + s • parabolaPoint z ∈
      segment ℝ (parabolaPoint UpperHalfPlane.I) (parabolaPoint z) :=
    ⟨1 - s, s, by linarith, hs0, by ring, rfl⟩
  set P := (1 - s) • parabolaPoint UpperHalfPlane.I + s • parabolaPoint z with hP
  have hP1 : P.1 = s * z.re := by simp [hP, parabolaPoint]
  have hP2 : P.2 = (1 - s) + s * (z.re ^ 2 + z.im ^ 2) := by simp [hP, parabolaPoint]
  have hreg : P.1 ^ 2 < P.2 := convex_parabolaRegion.segment_subset
    (parabolaPoint_mem _) (parabolaPoint_mem _) hmem
  set u := ofParabolaPoint P with hu
  have hpu : parabolaPoint u = P := parabolaPoint_ofParabolaPoint hreg
  obtain ⟨C, hC, hd⟩ := hS u (hpu.symm ▸ hmem)
  refine ⟨C, hC, ?_⟩
  have hu1 : u.re = s * z.re := by rw [← hP1, ← hpu]; rfl
  have hu2 : u.re ^ 2 + u.im ^ 2 = (1 - s) + s * (z.re ^ 2 + y ^ 2) := by rw [← hP2, ← hpu]; rfl
  have him : s * (1 - s) * (y * matNorm A) ≤ u.im ^ 2 := by
    rw [← matNorm_eq_point, ← hz, ← hy]
    rw [hu1] at hu2
    nlinarith [mul_nonneg hs0 hs0, mul_nonneg (mul_nonneg hs0 hs0) (sq_nonneg y)]
  have hh : height u v = 2 * σ * (y * r) / (σ + y * r) := by
    have e1 : height u v = (1 - s) * σ + s * height z v := by
      simp only [height, hσ, sqNorm, hu1]
      rw [hu1] at hu2
      linear_combination v.2 ^ 2 * hu2
    have e2 : height z v = y * r := height_point A v
    rw [e1, e2, hs]
    field_simp
    ring
  have key : height u v ^ 2 * matNorm A ≤ 4 * σ * r * u.im ^ 2 := by
    calc height u v ^ 2 * matNorm A = 4 * σ * r * (s * (1 - s) * (y * matNorm A)) := by
          rw [hh, hs]; field_simp; ring
      _ ≤ 4 * σ * r * u.im ^ 2 := mul_le_mul_of_nonneg_left him (by positivity)
  have hC' : sqNorm (act C v) * u.im ≤ 2 * Real.cosh R * height u v := by
    have h1 := height_le_of_dist u (point C) v
    rw [height_point] at h1
    have h2 : Real.cosh (dist u (point C)) ≤ Real.cosh R := by
      rw [Real.cosh_le_cosh, abs_of_nonneg dist_nonneg]
      exact hd.trans (le_abs_self R)
    have h3 : 0 ≤ height u v := by unfold height; positivity
    refine le_of_mul_le_mul_right ?_ (point C).im_pos
    calc sqNorm (act C v) * u.im * (point C).im = (point C).im * sqNorm (act C v) * u.im := by ring
      _ ≤ 2 * Real.cosh (dist u (point C)) * height u v * (point C).im := h1
      _ ≤ _ := by gcongr
  refine le_of_mul_le_mul_right ?_ (pow_pos u.im_pos 2)
  calc sqNorm (act C v) ^ 2 * matNorm A * u.im ^ 2
      = (sqNorm (act C v) * u.im) ^ 2 * matNorm A := by ring
    _ ≤ (2 * Real.cosh R * height u v) ^ 2 * matNorm A := by
        gcongr
        · linarith [two_le_matNorm A]
        · exact mul_nonneg (sqNorm_nonneg _) u.im_pos.le
    _ = 4 * Real.cosh R ^ 2 * (height u v ^ 2 * matNorm A) := by ring
    _ ≤ 4 * Real.cosh R ^ 2 * (4 * σ * r * u.im ^ 2) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = 16 * Real.cosh R ^ 2 * r * σ * u.im ^ 2 := by ring

end LowDimensionalTopology.Lerf.PlaneVec
