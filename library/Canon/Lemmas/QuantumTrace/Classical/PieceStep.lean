/-
The forward vector of the secant frame across one piece of a curve in a developed face.
-/
import Canon.Lemmas.QuantumTrace.Classical.Itinerary
import Canon.Lemmas.QuantumTrace.Classical.Staircase
import Canon.Teichmuller.IdealTriangle

/-!
# The forward vector across one piece

A curve `c` of the upper half-plane runs, between the times `α` and `β`, in a developed face
which the Möbius coordinate `N` makes the standard ideal triangle, entering it through the
imaginary axis.  If the forward vector of the secant frame at the entry, read in the coordinate
`N`, lies in the open second quadrant, then at the exit it lies in a quadrant which depends only
on the side through which the curve leaves and, when it leaves through the side of entry, on
the order of the two end points on this side; in each case the transposed turn matrix of the
piece followed by the shear brings it back to the second quadrant.

## Main definitions

* `Teichmuller.IsFramedPiece c α β δ M G N`: the hypotheses on one piece.

## Main statements

* `Teichmuller.IsFramedPiece.forward_left`, `Teichmuller.IsFramedPiece.forward_right`,
  `Teichmuller.IsFramedPiece.forward_return_of_lt`,
  `Teichmuller.IsFramedPiece.forward_return_of_not_lt`: the forward vector after the piece, in
  the coordinate of the next face.
* `Teichmuller.IsFramedPiece.forward_next`: the four cases in one statement, with the matrices
  `Teichmuller.shearMatrix` and `Teichmuller.turnMatrix` of the itinerary.
-/

open UpperHalfPlane Set
open scoped MatrixGroups Matrix

namespace Teichmuller

/-- One piece of the curve `c` of the upper half-plane, from the time `α` to the time `β`, with
its secant frames of step `δ`: the curve is injective on `[α, β + δ]`, the matrix `M` is the
frame lift of the secant directions over the piece and `G` is a frame at its start; in the
Möbius coordinate `N` the piece starts on the imaginary axis, runs to the left of it in the
standard ideal triangle, and the forward vector of the frame `G` lies in the open second
quadrant. -/
structure IsFramedPiece (c : ℝ → ℍ) (α β δ : ℝ) (M G N : SL(2, ℝ)) : Prop where
  continuous : Continuous c
  lt : α < β
  pos : 0 < δ
  injOn : InjOn c (Icc α (β + δ))
  isFrameLiftOn : IsFrameLiftOn c (fun s => secantDir (c s) (c (s + δ))) α β M
  carriesFrame : CarriesFrame G UpperHalfPlane.I Complex.I (c α) (secantDir (c α) (c (α + δ)))
  re_start : (N • c α).re = 0
  re_neg : ∀ s ∈ Ioo α β, (N • c s).re < 0
  mem_standardTriangle : ∀ s ∈ Icc α β, N • c s ∈ standardTriangle
  forward : (N * G) 0 0 < 0 ∧ 0 < (N * G) 1 0

namespace IsFramedPiece

variable {c : ℝ → ℍ} {α β δ : ℝ} {M G N E : SL(2, ℝ)} {s : ℝ}

/-- The frame at the end of the piece. -/
theorem carriesFrame_end (h : IsFramedPiece c α β δ M G N) :
    CarriesFrame (M * G) UpperHalfPlane.I Complex.I (c β) (secantDir (c β) (c (β + δ))) :=
  h.isFrameLiftOn.carriesFrame_mul h.lt.le h.carriesFrame

/-- The sign of the real part of the direction of the frame at the end of the piece, read on
the forward vector in any Möbius coordinate `A`. -/
theorem exists_pos_mul_sub (h : IsFramedPiece c α β δ M G N) (A : SL(2, ℝ)) :
    ∃ r : ℝ, 0 < r ∧ ((A * (M * G)) 0 0 - (A • c β).re * (A * (M * G)) 1 0) * (A * (M * G)) 1 0 =
      r * ((A • c (β + δ)).re - (A • c β).re) := by
  obtain ⟨r, hr, e⟩ := (h.carriesFrame_end.mul (carriesFrame_secantDir A _ _)).exists_pos_mul_re
  rw [secantDir_re] at e
  exact ⟨r * (2 * (A • c β).im), mul_pos hr (mul_pos two_pos (A • c β).im_pos), by rw [e]; ring⟩

/-- A piece which leaves the face through the side following the side of entry (the vertical
line above `-1`): the transposed lower unipotent matrix followed by the shear brings the forward
vector back to the second quadrant. -/
theorem forward_left (h : IsFramedPiece c α β δ M G N) (hs : 0 < s)
    (hE : (E : Matrix (Fin 2) (Fin 2) ℝ) = !![s, s; 0, s⁻¹])
    (hexit : ((E * N) • c β).re = 0) (hnext : ∀ τ ∈ Ioc β (β + δ), ((E * N) • c τ).re < 0) :
    (E * N * (M * G)) 0 0 < 0 ∧ 0 < (E * N * (M * G)) 1 0 := by
  have e00 : E 0 0 = s := by simpa using congrFun (congrFun hE 0) 0
  have e01 : E 0 1 = s := by simpa using congrFun (congrFun hE 0) 1
  have e10 : E 1 0 = 0 := by simpa using congrFun (congrFun hE 1) 0
  have e11 : E 1 1 = s⁻¹ := by simpa using congrFun (congrFun hE 1) 1
  have hss : s * s⁻¹ = 1 := mul_inv_cancel₀ hs.ne'
  -- the action of `E`: the sign of the real part of `E • w` is the sign of `w.re + 1`
  have hEre : ∀ w : ℍ, (E • w).re * (s⁻¹) ^ 2 = w.re + 1 := by
    intro w
    have := sl2_smul_re_mul_denom E w
    rw [e00, e01, e10, e11] at this
    linear_combination this + (w.re + 1) * hss
  have hsi : 0 < (s⁻¹) ^ 2 := by positivity
  have hexit' : (N • c β).re = -1 := by
    have := hEre (N • c β)
    rw [← mul_smul, hexit, zero_mul] at this
    linarith
  have hnext' : ∀ τ ∈ Ioc β (β + δ), (N • c τ).re < -1 := by
    intro τ hτ
    have := hEre (N • c τ)
    rw [← mul_smul] at this
    nlinarith [hnext τ hτ]
  -- the lower entry keeps its sign
  have hsign := h.isFrameLiftOn.apply_one_zero_mul_pos h.continuous h.lt.le h.pos h.injOn
    h.carriesFrame N
    (by
      rintro τ hτ ⟨e, -⟩
      rw [h.re_start] at e
      rcases lt_trichotomy τ β with hlt | heq | hgt
      · have := h.re_neg τ ⟨by linarith [hτ.1, h.pos], hlt⟩
        linarith
      · rw [heq, hexit'] at e
        norm_num at e
      · have := hnext' τ ⟨hgt, hτ.2⟩
        linarith)
    (by
      rintro σ hσ ⟨e, -⟩
      have h1 := hnext' (β + δ) ⟨by linarith [h.pos], le_rfl⟩
      have h2 : -1 ≤ (N • c σ).re := (h.mem_standardTriangle σ hσ).1
      linarith)
  have hc1 : 0 < (N * (M * G)) 1 0 := by
    by_contra hneg
    have := mul_nonpos_of_nonneg_of_nonpos h.forward.2.le (not_lt.1 hneg)
    linarith
  -- the direction at the end points to the left
  obtain ⟨r, hr, e⟩ := h.exists_pos_mul_sub N
  rw [hexit'] at e
  have hsum : (N * (M * G)) 0 0 + (N * (M * G)) 1 0 < 0 := by
    have h1 := hnext' (β + δ) ⟨by linarith [h.pos], le_rfl⟩
    have h2 : r * ((N • c (β + δ)).re - -1) < 0 := mul_neg_of_pos_of_neg hr (by linarith)
    by_contra hneg
    have := mul_nonneg (not_lt.1 hneg) hc1.le
    nlinarith
  have hmul : E * N * (M * G) = E * (N * (M * G)) := mul_assoc _ _ _
  rw [hmul]
  have f0 : (E * (N * (M * G))) 0 0 = s * ((N * (M * G)) 0 0 + (N * (M * G)) 1 0) := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    rw [show (E : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = s from e00,
      show (E : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = s from e01]
    ring
  have f1 : (E * (N * (M * G))) 1 0 = s⁻¹ * (N * (M * G)) 1 0 := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    rw [show (E : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 from e10,
      show (E : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = s⁻¹ from e11]
    ring
  rw [f0, f1]
  exact ⟨mul_neg_of_pos_of_neg hs hsum, mul_pos (inv_pos.2 hs) hc1⟩

/-- A piece which leaves the face through the side preceding the side of entry (the half-circle
from `-1` to `0`): the transposed upper unipotent matrix followed by the shear brings the
forward vector back to the second quadrant. -/
theorem forward_right (h : IsFramedPiece c α β δ M G N) (hs : 0 < s)
    (hE : (E : Matrix (Fin 2) (Fin 2) ℝ) = !![s, 0; s⁻¹, s⁻¹])
    (hexit : ((E * N) • c β).re = 0) (hnext : ∀ τ ∈ Ioc β (β + δ), ((E * N) • c τ).re < 0) :
    (E * N * (M * G)) 0 0 < 0 ∧ 0 < (E * N * (M * G)) 1 0 := by
  have e00 : E 0 0 = s := by simpa using congrFun (congrFun hE 0) 0
  have e01 : E 0 1 = 0 := by simpa using congrFun (congrFun hE 0) 1
  have e10 : E 1 0 = s⁻¹ := by simpa using congrFun (congrFun hE 1) 0
  have e11 : E 1 1 = s⁻¹ := by simpa using congrFun (congrFun hE 1) 1
  have hss : s * s⁻¹ = 1 := mul_inv_cancel₀ hs.ne'
  -- the sign of the real part of `E • w` is the sign of `|w|² + w.re`
  have hEre : ∀ w : ℍ, ∃ D : ℝ, 0 < D ∧ (E • w).re * D = w.re ^ 2 + w.im ^ 2 + w.re := by
    intro w
    refine ⟨_, sl2_denom_sq_pos E w, ?_⟩
    have := sl2_smul_re_mul_denom E w
    rw [e00, e01, e10, e11] at this
    rw [e10, e11]
    linear_combination this + (w.re ^ 2 + w.im ^ 2 + w.re) * hss
  have hexit' : (N • c β).re ^ 2 + (N • c β).im ^ 2 + (N • c β).re = 0 := by
    obtain ⟨D, -, e⟩ := hEre (N • c β)
    rw [← mul_smul, hexit, zero_mul] at e
    exact e.symm
  have hnext' : ∀ τ ∈ Ioc β (β + δ),
      (N • c τ).re ^ 2 + (N • c τ).im ^ 2 + (N • c τ).re < 0 := by
    intro τ hτ
    obtain ⟨D, hD, e⟩ := hEre (N • c τ)
    rw [← mul_smul] at e
    rw [← e]
    exact mul_neg_of_neg_of_pos (hnext τ hτ) hD
  -- the rotation of the standard triangle bringing the side of exit to the imaginary axis
  set R : SL(2, ℝ) := ⟨!![-1, -1; 1, 0], by norm_num [Matrix.det_fin_two_of]⟩ with hR
  have r00 : R 0 0 = -1 := rfl
  have r01 : R 0 1 = -1 := rfl
  have r10 : R 1 0 = 1 := rfl
  have r11 : R 1 1 = 0 := rfl
  have hRre : ∀ w : ℍ, (R • w).re * (w.re ^ 2 + w.im ^ 2) = -(w.re ^ 2 + w.im ^ 2 + w.re) := by
    intro w
    have := sl2_smul_re_mul_denom R w
    rw [r00, r01, r10, r11] at this
    linear_combination this
  have hP : ∀ w : ℍ, 0 < w.re ^ 2 + w.im ^ 2 := fun w => by
    have := w.im_pos
    positivity
  have hbase : ((R * N) • c α).re = -1 := by
    have := hRre (N • c α)
    rw [← mul_smul, h.re_start] at this
    have hP' := hP (N • c α)
    rw [h.re_start] at hP'
    nlinarith
  have hleft : ∀ τ, (N • c τ).re < 0 → -1 < ((R * N) • c τ).re := by
    intro τ hτ
    have := hRre (N • c τ)
    rw [← mul_smul] at this
    have hP' := hP (N • c τ)
    by_contra hneg
    nlinarith [mul_le_mul_of_nonneg_right (not_lt.1 hneg) hP'.le]
  have hpos : 0 < ((R * N) • c (β + δ)).re := by
    have := hRre (N • c (β + δ))
    rw [← mul_smul] at this
    have hP' := hP (N • c (β + δ))
    have hn := hnext' (β + δ) ⟨by linarith [h.pos], le_rfl⟩
    by_contra hneg
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hneg) hP'.le]
  have hsign := h.isFrameLiftOn.apply_one_zero_mul_pos h.continuous h.lt.le h.pos h.injOn
    h.carriesFrame (R * N)
    (by
      rintro τ hτ ⟨e, -⟩
      rw [hbase] at e
      have hτneg : (N • c τ).re < 0 := by
        rcases lt_trichotomy τ β with hlt | heq | hgt
        · exact h.re_neg τ ⟨by linarith [hτ.1, h.pos], hlt⟩
        · rw [heq]
          nlinarith [hP (N • c β)]
        · nlinarith [hnext' τ ⟨hgt, hτ.2⟩, hP (N • c τ)]
      have := hleft τ hτneg
      linarith)
    (by
      rintro σ hσ ⟨e, -⟩
      have h2 : 0 ≤ Complex.normSq ((N • c σ : ℍ) : ℂ) + (N • c σ).re :=
        (h.mem_standardTriangle σ hσ).2.2
      rw [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] at h2
      have := hRre (N • c σ)
      rw [← mul_smul] at this
      have hP' := hP (N • c σ)
      rw [← e] at this
      nlinarith [mul_pos hpos hP'])
  have hA1 : ∀ H : SL(2, ℝ), (R * N * H) 1 0 = (N * H) 0 0 := by
    intro H
    rw [mul_assoc, Matrix.SpecialLinearGroup.coe_mul R, Matrix.mul_apply, Fin.sum_univ_two]
    rw [show (R : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 1 from r10,
      show (R : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 0 from r11]
    ring
  have hA0 : ∀ H : SL(2, ℝ), (R * N * H) 0 0 = -(N * H) 0 0 - (N * H) 1 0 := by
    intro H
    rw [mul_assoc, Matrix.SpecialLinearGroup.coe_mul R, Matrix.mul_apply, Fin.sum_univ_two]
    rw [show (R : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = -1 from r00,
      show (R : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = -1 from r01]
    ring
  rw [hA1, hA1] at hsign
  have ha1 : (N * (M * G)) 0 0 < 0 := by
    by_contra hneg
    have := mul_nonpos_of_nonpos_of_nonneg h.forward.1.le (not_lt.1 hneg)
    linarith
  -- the direction at the end points to the right in the rotated coordinate
  obtain ⟨r, hr, e⟩ := h.exists_pos_mul_sub (R * N)
  have hend : ((R * N) • c β).re = 0 := by
    have := hRre (N • c β)
    rw [← mul_smul, hexit'] at this
    have hP' := hP (N • c β)
    rcases mul_eq_zero.1 (this.trans neg_zero) with h0 | h0
    · exact h0
    · exact absurd h0 hP'.ne'
  rw [hend, hA1, hA0] at e
  have hsum : 0 < (N * (M * G)) 0 0 + (N * (M * G)) 1 0 := by
    have h2 : 0 < r * (((R * N) • c (β + δ)).re - 0) := mul_pos hr (by linarith)
    by_contra hneg
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (not_lt.1 hneg) ha1.le]
  have hmul : E * N * (M * G) = E * (N * (M * G)) := mul_assoc _ _ _
  rw [hmul]
  have f0 : (E * (N * (M * G))) 0 0 = s * (N * (M * G)) 0 0 := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    rw [show (E : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = s from e00,
      show (E : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 from e01]
    ring
  have f1 : (E * (N * (M * G))) 1 0 = s⁻¹ * ((N * (M * G)) 0 0 + (N * (M * G)) 1 0) := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    rw [show (E : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = s⁻¹ from e10,
      show (E : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = s⁻¹ from e11]
    ring
  rw [f0, f1]
  exact ⟨mul_neg_of_pos_of_neg hs ha1, mul_pos (inv_pos.2 hs) hsum⟩

/-- A piece which comes back to the side of entry below its entry point: the quarter turn
`!![0, -1; 1, 0]` followed by the shear brings the forward vector back to the second
quadrant. -/
theorem forward_return_of_not_lt (h : IsFramedPiece c α β δ M G N) (hs : 0 < s)
    (hE : (E : Matrix (Fin 2) (Fin 2) ℝ) = !![0, -s; s⁻¹, 0])
    (hexit : ((E * N) • c β).re = 0) (hnext : ∀ τ ∈ Ioc β (β + δ), ((E * N) • c τ).re < 0)
    (hlt : ¬(N • c α).im < (N • c β).im) :
    (E * N * (M * G)) 0 0 < 0 ∧ 0 < (E * N * (M * G)) 1 0 := by
  have e00 : E 0 0 = 0 := by simpa using congrFun (congrFun hE 0) 0
  have e01 : E 0 1 = -s := by simpa using congrFun (congrFun hE 0) 1
  have e10 : E 1 0 = s⁻¹ := by simpa using congrFun (congrFun hE 1) 0
  have e11 : E 1 1 = 0 := by simpa using congrFun (congrFun hE 1) 1
  have hss : s * s⁻¹ = 1 := mul_inv_cancel₀ hs.ne'
  -- the sign of the real part of `E • w` is the opposite of the sign of `w.re`
  have hEre : ∀ w : ℍ, ∃ D : ℝ, 0 < D ∧ (E • w).re * D = -w.re := by
    intro w
    refine ⟨_, sl2_denom_sq_pos E w, ?_⟩
    have := sl2_smul_re_mul_denom E w
    rw [e00, e01, e10, e11] at this
    rw [e10, e11]
    linear_combination this - w.re * hss
  have hexit' : (N • c β).re = 0 := by
    obtain ⟨D, -, e⟩ := hEre (N • c β)
    rw [← mul_smul, hexit, zero_mul] at e
    linarith
  have hnext' : ∀ τ ∈ Ioc β (β + δ), 0 < (N • c τ).re := by
    intro τ hτ
    obtain ⟨D, hD, e⟩ := hEre (N • c τ)
    rw [← mul_smul] at e
    have := mul_neg_of_neg_of_pos (hnext τ hτ) hD
    linarith
  have hsign := h.isFrameLiftOn.apply_one_zero_mul_pos h.continuous h.lt.le h.pos h.injOn
    h.carriesFrame N
    (by
      rintro τ hτ ⟨e, e'⟩
      rw [h.re_start] at e
      rcases lt_trichotomy τ β with hlt' | heq | hgt
      · have := h.re_neg τ ⟨by linarith [hτ.1, h.pos], hlt'⟩
        linarith
      · rw [heq] at e'
        exact hlt e'
      · have := hnext' τ ⟨hgt, hτ.2⟩
        linarith)
    (by
      rintro σ hσ ⟨e, -⟩
      have h1 := hnext' (β + δ) ⟨by linarith [h.pos], le_rfl⟩
      have h2 : (N • c σ).re ≤ 0 := (h.mem_standardTriangle σ hσ).2.1
      linarith)
  have hc1 : 0 < (N * (M * G)) 1 0 := by
    by_contra hneg
    have := mul_nonpos_of_nonneg_of_nonpos h.forward.2.le (not_lt.1 hneg)
    linarith
  obtain ⟨r, hr, e⟩ := h.exists_pos_mul_sub N
  rw [hexit', zero_mul, sub_zero, sub_zero] at e
  have ha1 : 0 < (N * (M * G)) 0 0 := by
    have h2 : 0 < r * (N • c (β + δ)).re :=
      mul_pos hr (hnext' (β + δ) ⟨by linarith [h.pos], le_rfl⟩)
    by_contra hneg
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hneg) hc1.le
    linarith
  have hmul : E * N * (M * G) = E * (N * (M * G)) := mul_assoc _ _ _
  rw [hmul]
  have f0 : (E * (N * (M * G))) 0 0 = -s * (N * (M * G)) 1 0 := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    rw [show (E : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 0 from e00,
      show (E : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = -s from e01]
    ring
  have f1 : (E * (N * (M * G))) 1 0 = s⁻¹ * (N * (M * G)) 0 0 := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    rw [show (E : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = s⁻¹ from e10,
      show (E : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 0 from e11]
    ring
  rw [f0, f1]
  exact ⟨by nlinarith, mul_pos (inv_pos.2 hs) ha1⟩

/-- A piece which comes back to the side of entry above its entry point: the quarter turn
`!![0, 1; -1, 0]` followed by the shear brings the forward vector back to the second
quadrant. -/
theorem forward_return_of_lt (h : IsFramedPiece c α β δ M G N) (hs : 0 < s)
    (hE : (E : Matrix (Fin 2) (Fin 2) ℝ) = !![0, s; -s⁻¹, 0])
    (hexit : ((E * N) • c β).re = 0) (hnext : ∀ τ ∈ Ioc β (β + δ), ((E * N) • c τ).re < 0)
    (hlt : (N • c α).im < (N • c β).im) :
    (E * N * (M * G)) 0 0 < 0 ∧ 0 < (E * N * (M * G)) 1 0 := by
  have e00 : E 0 0 = 0 := by simpa using congrFun (congrFun hE 0) 0
  have e01 : E 0 1 = s := by simpa using congrFun (congrFun hE 0) 1
  have e10 : E 1 0 = -s⁻¹ := by simpa using congrFun (congrFun hE 1) 0
  have e11 : E 1 1 = 0 := by simpa using congrFun (congrFun hE 1) 1
  have hss : s * s⁻¹ = 1 := mul_inv_cancel₀ hs.ne'
  have hEre : ∀ w : ℍ, ∃ D : ℝ, 0 < D ∧ (E • w).re * D = -w.re := by
    intro w
    refine ⟨_, sl2_denom_sq_pos E w, ?_⟩
    have := sl2_smul_re_mul_denom E w
    rw [e00, e01, e10, e11] at this
    rw [e10, e11]
    linear_combination this - w.re * hss
  have hexit' : (N • c β).re = 0 := by
    obtain ⟨D, -, e⟩ := hEre (N • c β)
    rw [← mul_smul, hexit, zero_mul] at e
    linarith
  have hnext' : ∀ τ ∈ Ioc β (β + δ), 0 < (N • c τ).re := by
    intro τ hτ
    obtain ⟨D, hD, e⟩ := hEre (N • c τ)
    rw [← mul_smul] at e
    have := mul_neg_of_neg_of_pos (hnext τ hτ) hD
    linarith
  -- the inversion exchanging the two ends of the imaginary axis
  set J : SL(2, ℝ) := ⟨!![0, -1; 1, 0], by norm_num [Matrix.det_fin_two_of]⟩ with hJ
  have j00 : J 0 0 = 0 := rfl
  have j01 : J 0 1 = -1 := rfl
  have j10 : J 1 0 = 1 := rfl
  have j11 : J 1 1 = 0 := rfl
  have hP : ∀ w : ℍ, 0 < w.re ^ 2 + w.im ^ 2 := fun w => by
    have := w.im_pos
    positivity
  have hJre : ∀ w : ℝ, ((J * N) • c w).re * ((N • c w).re ^ 2 + (N • c w).im ^ 2) =
      -(N • c w).re := by
    intro w
    have := sl2_smul_re_mul_denom J (N • c w)
    rw [j00, j01, j10, j11, ← mul_smul] at this
    linear_combination this
  have hJim : ∀ w : ℝ, ((J * N) • c w).im * ((N • c w).re ^ 2 + (N • c w).im ^ 2) =
      (N • c w).im := by
    intro w
    have := sl2_smul_im_mul_denom J (N • c w)
    rw [j10, j11, ← mul_smul] at this
    linear_combination this
  have hJ0 : ∀ τ, (N • c τ).re = 0 → ((J * N) • c τ).re = 0 := by
    intro τ hτ
    have := hJre τ
    have hP' := hP (N • c τ)
    rw [hτ, neg_zero] at this
    rw [hτ] at hP'
    exact (mul_eq_zero.1 this).resolve_right hP'.ne'
  have hJpos : ∀ τ, (N • c τ).re < 0 → 0 < ((J * N) • c τ).re := by
    intro τ hτ
    have := hJre τ
    by_contra hneg
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hneg) (hP (N • c τ)).le]
  have hJneg : ∀ τ, 0 < (N • c τ).re → ((J * N) • c τ).re < 0 := by
    intro τ hτ
    have := hJre τ
    by_contra hneg
    nlinarith [mul_nonneg (not_lt.1 hneg) (hP (N • c τ)).le]
  have hsign := h.isFrameLiftOn.apply_one_zero_mul_pos h.continuous h.lt.le h.pos h.injOn
    h.carriesFrame (J * N)
    (by
      rintro τ hτ ⟨e, e'⟩
      rw [hJ0 α h.re_start] at e
      rcases lt_trichotomy τ β with hlt' | heq | hgt
      · have := hJpos τ (h.re_neg τ ⟨by linarith [hτ.1, h.pos], hlt'⟩)
        linarith
      · rw [heq] at e'
        have h1 := hJim α
        have h2 := hJim β
        rw [h.re_start] at h1
        rw [hexit'] at h2
        have p1 := (N • c α).im_pos
        have p2 := (N • c β).im_pos
        have q1 : ((J * N) • c α).im * (N • c α).im = 1 := by
          have : ((J * N) • c α).im * (N • c α).im * (N • c α).im = 1 * (N • c α).im := by
            linear_combination h1
          exact mul_right_cancel₀ p1.ne' this
        have q2 : ((J * N) • c β).im * (N • c β).im = 1 := by
          have : ((J * N) • c β).im * (N • c β).im * (N • c β).im = 1 * (N • c β).im := by
            linear_combination h2
          exact mul_right_cancel₀ p2.ne' this
        have p3 := ((J * N) • c α).im_pos
        nlinarith [mul_lt_mul_of_pos_left hlt p3, mul_lt_mul_of_pos_right e' p2]
      · have := hJneg τ (hnext' τ ⟨hgt, hτ.2⟩)
        linarith)
    (by
      rintro σ hσ ⟨e, -⟩
      have h1 := hJneg (β + δ) (hnext' (β + δ) ⟨by linarith [h.pos], le_rfl⟩)
      have h2 : (N • c σ).re ≤ 0 := (h.mem_standardTriangle σ hσ).2.1
      have h3 := hJre σ
      rw [← e] at h3
      nlinarith [mul_neg_of_neg_of_pos h1 (hP (N • c σ))])
  have hA1 : ∀ H : SL(2, ℝ), (J * N * H) 1 0 = (N * H) 0 0 := by
    intro H
    rw [mul_assoc, Matrix.SpecialLinearGroup.coe_mul J, Matrix.mul_apply, Fin.sum_univ_two]
    rw [show (J : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 1 from j10,
      show (J : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 0 from j11]
    ring
  have hA0 : ∀ H : SL(2, ℝ), (J * N * H) 0 0 = -(N * H) 1 0 := by
    intro H
    rw [mul_assoc, Matrix.SpecialLinearGroup.coe_mul J, Matrix.mul_apply, Fin.sum_univ_two]
    rw [show (J : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 0 from j00,
      show (J : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = -1 from j01]
    ring
  rw [hA1, hA1] at hsign
  have ha1 : (N * (M * G)) 0 0 < 0 := by
    by_contra hneg
    have := mul_nonpos_of_nonpos_of_nonneg h.forward.1.le (not_lt.1 hneg)
    linarith
  obtain ⟨r, hr, e⟩ := h.exists_pos_mul_sub (J * N)
  rw [hJ0 β hexit', zero_mul, sub_zero, sub_zero, hA1, hA0] at e
  have hc1 : (N * (M * G)) 1 0 < 0 := by
    have h2 : r * ((J * N) • c (β + δ)).re < 0 :=
      mul_neg_of_pos_of_neg hr (hJneg (β + δ) (hnext' (β + δ) ⟨by linarith [h.pos], le_rfl⟩))
    by_contra hneg
    have := mul_nonpos_of_nonneg_of_nonpos (not_lt.1 hneg) ha1.le
    linarith
  have hmul : E * N * (M * G) = E * (N * (M * G)) := mul_assoc _ _ _
  rw [hmul]
  have f0 : (E * (N * (M * G))) 0 0 = s * (N * (M * G)) 1 0 := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    rw [show (E : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 0 from e00,
      show (E : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = s from e01]
    ring
  have f1 : (E * (N * (M * G))) 1 0 = -s⁻¹ * (N * (M * G)) 0 0 := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    rw [show (E : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = -s⁻¹ from e10,
      show (E : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 0 from e11]
    ring
  rw [f0, f1]
  exact ⟨mul_neg_of_pos_of_neg hs hc1, by nlinarith [inv_pos.2 hs]⟩

/-- The forward vector after a piece, in the coordinate of the next face: if the coordinate of
the next face is obtained from the coordinate `N` of the face of the piece by the transposed
turn matrix of the piece followed by the shear matrix of the edge crossed at its end, then the
forward vector of the secant frame at the end of the piece lies again in the open second
quadrant. -/
theorem forward_next (h : IsFramedPiece c α β δ M G N) {x : ℝ} (hx : 0 < x) {a b : Fin 3}
    {first : Prop} [Decidable first]
    (hE : (E : Matrix (Fin 2) (Fin 2) ℝ) = shearMatrix x * (turnMatrix a b first)ᵀ)
    (hexit : ((E * N) • c β).re = 0) (hnext : ∀ τ ∈ Ioc β (β + δ), ((E * N) • c τ).re < 0)
    (hfirst : b = a → (first ↔ (N • c α).im < (N • c β).im)) :
    (E * N * (M * G)) 0 0 < 0 ∧ 0 < (E * N * (M * G)) 1 0 := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  by_cases h1 : b = a + 1
  · refine h.forward_left hs ?_ hexit hnext
    rw [hE]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [shearMatrix, turnMatrix, h1, Matrix.mul_apply, Fin.sum_univ_two]
  by_cases h2 : b = a + 2
  · refine h.forward_right hs ?_ hexit hnext
    rw [hE]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [shearMatrix, turnMatrix, h2, Matrix.mul_apply, Fin.sum_univ_two]
  have hba : b = a := by
    have key : ∀ a b : Fin 3, b ≠ a + 1 → b ≠ a + 2 → b = a := by decide
    exact key a b h1 h2
  by_cases h3 : first
  · refine h.forward_return_of_lt hs ?_ hexit hnext ((hfirst hba).1 h3)
    rw [hE]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [shearMatrix, turnMatrix, h1, h2, h3, Matrix.mul_apply, Fin.sum_univ_two]
  · refine h.forward_return_of_not_lt hs ?_ hexit hnext fun hlt => h3 ((hfirst hba).2 hlt)
    rw [hE]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [shearMatrix, turnMatrix, h1, h2, h3, Matrix.mul_apply, Fin.sum_univ_two]

end IsFramedPiece

end Teichmuller
