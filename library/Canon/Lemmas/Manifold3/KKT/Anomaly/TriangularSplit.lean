/-
The split of a change of frame into a triangular and an orthogonal factor.
-/
import Canon.Lemmas.Manifold3.KKT.Anomaly.RotationForm

/-!
# Triangular and orthogonal factors

A matrix with positive determinant and rows `r` is a lower triangular one with positive diagonal
times the orthogonal one whose rows are the Gram–Schmidt frame of `r`.  The segment from one to
the triangular factor consists of invertible matrices without negative eigenvalue, and the
preimages of a direction under it are given by explicit formulas.

## Main definitions

* `Manifold3.KKT.rowFrame`: the frame of the rows.
* `Manifold3.KKT.segmentPreimage`: the preimage under the segment to the triangular factor.

## Main results

* `Manifold3.KKT.inner_frameCombination_segmentPreimage`: at the end it gives the inverse.

This file contains lemmas and auxiliary definitions only.
-/

open scoped RealInnerProductSpace ContDiff
open Jacobi.Convergence (tripleDet)

noncomputable section

namespace Manifold3.KKT

/-- The second row less its component along the first. -/
def secondRest (r : Fin 3 → R3) : R3 :=
  r 1 - ⟪‖r 0‖⁻¹ • r 0, r 1⟫ • (‖r 0‖⁻¹ • r 0)

/-- The frame of the rows: the first two orthonormalised, and their cross product. -/
def rowFrame (r : Fin 3 → R3) : Fin 3 → R3 :=
  ![‖r 0‖⁻¹ • r 0, ‖secondRest r‖⁻¹ • secondRest r,
    cross (‖r 0‖⁻¹ • r 0) (‖secondRest r‖⁻¹ • secondRest r)]

/-- The entries of the triangular factor. -/
def triangularEntry (r : Fin 3 → R3) (i j : Fin 3) : ℝ :=
  ⟪r i, rowFrame r j⟫

/-- The preimage of `d` under `(1 - t) + t T` for the triangular factor `T`. -/
def segmentPreimage (r : Fin 3 → R3) (t : ℝ) (d : R3) : R3 :=
  let a := fun i => 1 - t + t * triangularEntry r i i
  let y₀ := d 0 / a 0
  let y₁ := (d 1 - t * triangularEntry r 1 0 * y₀) / a 1
  WithLp.toLp 2 ![y₀, y₁,
    (d 2 - t * triangularEntry r 2 0 * y₀ - t * triangularEntry r 2 1 * y₁) / a 2]

theorem segmentPreimage_apply (r : Fin 3 → R3) (t : ℝ) (d : R3) :
    segmentPreimage r t d 0 = d 0 / (1 - t + t * triangularEntry r 0 0) ∧
    segmentPreimage r t d 1 = (d 1 - t * triangularEntry r 1 0 * segmentPreimage r t d 0) /
      (1 - t + t * triangularEntry r 1 1) ∧
    segmentPreimage r t d 2 = (d 2 - t * triangularEntry r 2 0 * segmentPreimage r t d 0 -
      t * triangularEntry r 2 1 * segmentPreimage r t d 1) /
      (1 - t + t * triangularEntry r 2 2) :=
  ⟨rfl, rfl, rfl⟩

theorem segmentPreimage_smul (r : Fin 3 → R3) (t c : ℝ) (d : R3) :
    segmentPreimage r t (c • d) = c • segmentPreimage r t d := by
  ext i
  fin_cases i <;> simp [segmentPreimage] <;> ring

theorem segmentPreimage_zero (r : Fin 3 → R3) (d : R3) : segmentPreimage r 0 d = d := by
  ext i
  fin_cases i <;> simp [segmentPreimage]

variable {r : Fin 3 → R3} (hr : 0 < tripleDet (r 0) (r 1) (r 2))

include hr

theorem firstRow_ne_zero : r 0 ≠ 0 := by
  intro h
  simp [tripleDet, h] at hr

theorem secondRest_ne_zero : secondRest r ≠ 0 := by
  intro h
  rw [secondRest, sub_eq_zero, smul_smul] at h
  generalize ⟪‖r 0‖⁻¹ • r 0, r 1⟫ * ‖r 0‖⁻¹ = c at h
  refine hr.ne' ?_
  rw [h]
  simp only [tripleDet, PiLp.smul_apply, smul_eq_mul]
  ring

theorem isFrame_rowFrame : IsFrame (rowFrame r) := by
  set a := ‖r 0‖⁻¹ • r 0 with ha
  set b := ‖secondRest r‖⁻¹ • secondRest r with hb
  have h0 := firstRow_ne_zero hr
  have h1 := secondRest_ne_zero hr
  have haa : ⟪a, a⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, ha, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 h0), one_pow]
  have hbb : ⟪b, b⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hb, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 h1), one_pow]
  have hab : ⟪a, b⟫ = 0 := by
    rw [hb, real_inner_smul_right, secondRest, ← ha, inner_sub_right, real_inner_smul_right, haa,
      mul_one, sub_self, mul_zero]
  have haa' := haa
  have hbb' := hbb
  have hab' := hab
  have hba' : ⟪b, a⟫ = 0 := by rw [real_inner_comm, hab]
  simp only [inner_eq_sum] at haa hbb hab
  have hcc : ∀ x : R3, ⟪cross a b, x⟫ = tripleDet a b x := fun x => by
    simp [inner_eq_sum, cross_apply, tripleDet]
    ring
  have hfull : ⟪cross a b, cross a b⟫ = 1 := by
    simp only [inner_eq_sum, cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    linear_combination (a 0 * a 0 + a 1 * a 1 + a 2 * a 2) * hbb + haa -
      (a 0 * b 0 + a 1 * b 1 + a 2 * b 2) * hab
  have hca : ⟪cross a b, a⟫ = 0 := by rw [hcc]; simp only [tripleDet]; ring
  have hcb : ⟪cross a b, b⟫ = 0 := by rw [hcc]; simp only [tripleDet]; ring
  refine ⟨orthonormal_iff_ite.2 fun i j => ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;>
      simp only [rowFrame, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ← ha, ← hb, haa', hbb', hab', hba', hfull,
        hca, hcb, Fin.reduceEq, if_true, if_false] <;>
      rw [real_inner_comm] <;> assumption
  · have := hcc (cross a b)
    rw [hfull] at this
    simpa [rowFrame, ← ha, ← hb] using this.symm

theorem triangularEntry_diag_pos (i : Fin 3) : 0 < triangularEntry r i i := by
  have hh := isFrame_rowFrame hr
  have h0 := norm_pos_iff.2 (firstRow_ne_zero hr)
  have h1 := norm_pos_iff.2 (secondRest_ne_zero hr)
  fin_cases i
  · simp [triangularEntry, rowFrame, real_inner_smul_right]
    positivity
  · have e : triangularEntry r 1 1 = ‖secondRest r‖ := by
      have hs : r 1 = ⟪‖r 0‖⁻¹ • r 0, r 1⟫ • rowFrame r 0 + secondRest r := by
        simp [rowFrame, secondRest]
      rw [triangularEntry, hs, inner_add_left, real_inner_smul_left,
        orthonormal_iff_ite.1 hh.1, if_neg (by decide), mul_zero, zero_add]
      simp [rowFrame, real_inner_smul_right]
      field_simp
    simpa [e] using h1
  · have e : tripleDet (r 0) (r 1) (r 2) = ‖r 0‖ * ‖secondRest r‖ * triangularEntry r 2 2 := by
      simp only [triangularEntry, rowFrame, secondRest, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons]
      generalize ⟪‖r 0‖⁻¹ • r 0, r 1⟫ = c
      generalize hw : r 1 - c • (‖r 0‖⁻¹ • r 0) = w
      have hwn : ‖w‖ ≠ 0 := by
        intro h
        rw [norm_eq_zero, ← hw, sub_eq_zero] at h
        refine hr.ne' ?_
        rw [h]
        simp only [tripleDet, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [eq_add_of_sub_eq hw]
      simp only [inner_eq_sum, cross_apply, tripleDet, PiLp.smul_apply, PiLp.add_apply,
        smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      field_simp
      ring
    rw [e] at hr
    exact pos_of_mul_pos_right hr (by positivity)

theorem segmentWeight_pos {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (i : Fin 3) :
    0 < 1 - t + t * triangularEntry r i i := by
  have h := triangularEntry_diag_pos hr i
  rcases ht.2.eq_or_lt with rfl | h1
  · simpa using h
  · have := mul_nonneg ht.1 h.le
    linarith

/-- The preimage is nowhere opposite to the direction. -/
theorem segmentPreimage_ne_neg {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {d : R3} (hd : d ≠ 0)
    (c : ℝ) (hc : 0 ≤ c) : segmentPreimage r t d ≠ -(c • d) := by
  intro h
  obtain ⟨e0, e1, e2⟩ := segmentPreimage_apply r t d
  simp only [h, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul] at e0 e1 e2
  have hzero : ∀ (x w : ℝ), 0 < w → -(c * x) = x / w → x = 0 := fun x w hw e => by
    rw [eq_div_iff hw.ne'] at e
    have : x * (1 + c * w) = 0 := by linear_combination -e
    exact (mul_eq_zero.1 this).resolve_right (by positivity)
  have d0 := hzero _ _ (segmentWeight_pos hr ht 0) e0
  simp only [d0, mul_zero, neg_zero, sub_zero] at e1 e2
  have d1 := hzero _ _ (segmentWeight_pos hr ht 1) e1
  simp only [d1, mul_zero, neg_zero, sub_zero] at e2
  have d2 := hzero _ _ (segmentWeight_pos hr ht 2) e2
  exact hd (by ext i; fin_cases i <;> simpa)

theorem segmentPreimage_ne_zero {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {d : R3} (hd : d ≠ 0) :
    segmentPreimage r t d ≠ 0 := by
  simpa using segmentPreimage_ne_neg hr ht hd 0 le_rfl

/-- At the end of the segment the combination of the frame is the preimage under the matrix. -/
theorem inner_frameCombination_segmentPreimage (d : R3) (i : Fin 3) :
    ⟪r i, frameCombination (rowFrame r) (segmentPreimage r 1 d)⟫ = d i := by
  have hh := orthonormal_iff_ite.1 (isFrame_rowFrame hr).1
  obtain ⟨e0, e1, e2⟩ := segmentPreimage_apply r 1 d
  have h00 := (triangularEntry_diag_pos hr 0).ne'
  have h11 := (triangularEntry_diag_pos hr 1).ne'
  have h22 := (triangularEntry_diag_pos hr 2).ne'
  have hn := norm_ne_zero_iff.2 (firstRow_ne_zero hr)
  have e : r 0 = ‖r 0‖ • rowFrame r 0 := by simp [rowFrame, smul_smul, hn]
  have h01 : triangularEntry r 0 1 = 0 :=
    (congrArg (⟪·, rowFrame r 1⟫) e).trans (by simp [real_inner_smul_left, hh])
  have h02 : triangularEntry r 0 2 = 0 :=
    (congrArg (⟪·, rowFrame r 2⟫) e).trans (by simp [real_inner_smul_left, hh])
  have h12 : triangularEntry r 1 2 = 0 := by
    have e' : r 1 = ⟪‖r 0‖⁻¹ • r 0, r 1⟫ • rowFrame r 0 + ‖secondRest r‖ • rowFrame r 1 := by
      have hw := norm_ne_zero_iff.2 (secondRest_ne_zero hr)
      simp only [rowFrame, Matrix.cons_val_zero, Matrix.cons_val_one, smul_smul ‖secondRest r‖,
        mul_inv_cancel₀ hw, one_smul]
      simp [secondRest]
    exact (congrArg (⟪·, rowFrame r 2⟫) e').trans
      (by simp [inner_add_left, real_inner_smul_left, hh])
  simp only [sub_self, zero_add, one_mul] at e0 e1 e2
  have e : ⟪r i, frameCombination (rowFrame r) (segmentPreimage r 1 d)⟫ =
      ∑ j, segmentPreimage r 1 d j * triangularEntry r i j := by
    simp [frameCombination_apply, inner_sum, real_inner_smul_right, triangularEntry]
  rw [e, Fin.sum_univ_three]
  fin_cases i
  · simp only [Fin.zero_eta, h01, h02, e0]
    field_simp
    ring
  · simp only [Fin.mk_one, h12, e1]
    field_simp
    ring
  · simp only [Fin.reduceFinMk, e2]
    field_simp
    ring

omit hr

/-- The standard rows give the standard frame and preimages. -/
theorem rowFrame_standard :
    rowFrame (fun i => EuclideanSpace.single i (1 : ℝ)) = fun i => EuclideanSpace.single i 1 := by
  have hs : secondRest (fun i => EuclideanSpace.single i (1 : ℝ)) = EuclideanSpace.single 1 1 := by
    simp [secondRest, PiLp.inner_apply]
  funext i
  fin_cases i <;> simp [rowFrame, hs]
  ext j
  fin_cases j <;> simp [cross_apply]

theorem segmentPreimage_standard (t : ℝ) (d : R3) :
    segmentPreimage (fun i => EuclideanSpace.single i (1 : ℝ)) t d = d := by
  ext i
  fin_cases i <;> simp [segmentPreimage, triangularEntry, rowFrame_standard, PiLp.inner_apply]

/-- The preimages depend smoothly on the rows, the time and the direction. -/
theorem contDiffAt_rowFrame_segmentPreimage {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x : X} {ρ : X → Fin 3 → R3} {t : X → ℝ} {D : X → R3} (hρ : ContDiffAt ℝ ∞ ρ x)
    (ht : ContDiffAt ℝ ∞ t x) (hD : ContDiffAt ℝ ∞ D x)
    (hdet : 0 < tripleDet (ρ x 0) (ρ x 1) (ρ x 2)) (htx : t x ∈ Set.Icc (0 : ℝ) 1) :
    ContDiffAt ℝ ∞ (fun y => rowFrame (ρ y)) x ∧
      ContDiffAt ℝ ∞ (fun y => segmentPreimage (ρ y) (t y) (D y)) x := by
  have hr : ∀ i, ContDiffAt ℝ ∞ (fun y => ρ y i) x := contDiffAt_pi.1 hρ
  have h0 := firstRow_ne_zero hdet
  have ha : ContDiffAt ℝ ∞ (fun y => ‖ρ y 0‖⁻¹ • ρ y 0) x :=
    (((hr 0).norm ℝ h0).inv (norm_ne_zero_iff.2 h0)).smul (hr 0)
  have hs : ContDiffAt ℝ ∞ (fun y => secondRest (ρ y)) x :=
    (hr 1).sub ((ha.inner ℝ (hr 1)).smul ha)
  have h1 := secondRest_ne_zero hdet
  have hb : ContDiffAt ℝ ∞ (fun y => ‖secondRest (ρ y)‖⁻¹ • secondRest (ρ y)) x :=
    ((hs.norm ℝ h1).inv (norm_ne_zero_iff.2 h1)).smul hs
  have hcross : ContDiffAt ℝ ∞ (fun y => cross (‖ρ y 0‖⁻¹ • ρ y 0)
      (‖secondRest (ρ y)‖⁻¹ • secondRest (ρ y))) x :=
    ((LinearMap.toContinuousLinearMap
      ((LinearMap.toContinuousLinearMap : (R3 →ₗ[ℝ] R3) ≃ₗ[ℝ] R3 →L[ℝ] R3).toLinearMap.comp
        cross)).isBoundedBilinearMap.contDiff.contDiffAt).comp x (ha.prodMk hb)
  have hframe : ∀ i, ContDiffAt ℝ ∞ (fun y => rowFrame (ρ y) i) x := fun i => by
    fin_cases i
    exacts [ha, hb, hcross]
  refine ⟨contDiffAt_pi.2 hframe, ?_⟩
  have he : ∀ i j, ContDiffAt ℝ ∞ (fun y => triangularEntry (ρ y) i j) x := fun i j =>
    (hr i).inner ℝ (hframe j)
  have hw : ∀ i, ContDiffAt ℝ ∞ (fun y => 1 - t y + t y * triangularEntry (ρ y) i i) x :=
    fun i => (contDiffAt_const.sub ht).add (ht.mul (he i i))
  have hd : ∀ i, ContDiffAt ℝ ∞ (fun y => D y i) x := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp x hD
  have hne := fun i => (segmentWeight_pos hdet htx i).ne'
  have y0 := (hd 0).div (hw 0) (hne 0)
  have y1 := ((hd 1).sub ((ht.mul (he 1 0)).mul y0)).div (hw 1) (hne 1)
  have y2 := (((hd 2).sub ((ht.mul (he 2 0)).mul y0)).sub ((ht.mul (he 2 1)).mul y1)).div
    (hw 2) (hne 2)
  refine contDiffAt_piLp' 2 fun i => ?_
  fin_cases i
  exacts [y0, y1, y2]

end Manifold3.KKT

end
