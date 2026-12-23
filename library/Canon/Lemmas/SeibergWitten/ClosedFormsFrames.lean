/-
The closed two-forms of a Sobolev class do not depend on the frame on a compact manifold.
-/
import Canon.Lemmas.SeibergWitten.ClosedFormsFrameChange
import Canon.Lemmas.Manifold.FrameComparison.Sobolev

/-!
# Closed two-forms and the choice of the frame

Let `e` and `e'` be two smooth frames of a compact Hausdorff three-manifold without boundary.
The closed two-forms of Sobolev class `L²_k` (`SeibergWitten.closedTwoForms`) of the two frames
are the same (`SeibergWitten.closedTwoForms_eq_of_frames`).  The components of a two-form in the
frame `e'` are combinations of its components in `e` with smooth coefficients; the pairing
`(d w ∧ η) (e' 0, e' 1, e' 2)` with a test function `w` is `det A` times the pairing for `e`,
with `A` the matrix of `e'` in `e`, while the volume of `e'` is the volume of `e` divided by
`|det A|`; the sign of `det A` is a smooth function with vanishing derivatives, and its product
with `w` is again a test function.
-/

open Set Manifold MeasureTheory
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e e' : Fin 3 → (x : M) → TangentSpace I x}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] in
/-- **The pairing of a two-form with a test function in another frame.**  The sum over `i` of
`(e' i w) * η (e' (i + 1), e' (i + 2))` is the determinant of the matrix of `e'` in the frame
`e` times the sum for `e`: both are the values of the three-form `d w ∧ η` on three fields. -/
theorem sum_frameDeriv_mul_of_frames (he : IsLocalFrameOn I E ∞ e univ)
    (e' : Fin 3 → (x : M) → TangentSpace I x)
    (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (w : M → ℝ) (x : M) :
    ∑ i : Fin 3, frameDeriv e' i w x * η x ![e' (i + 1) x, e' (i + 2) x] =
      (frameMatrix he e' x).det *
        ∑ i : Fin 3, frameDeriv e i w x * η x ![e (i + 1) x, e (i + 2) x] := by
  rw [← sum_frameDeriv_mul_matrix_smul e (frameMatrix he e' x) η w x]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [sum_frameMatrix_smul, frameDeriv]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] in
/-- The sign of the determinant of the matrix of a smooth frame in another, as the product of the
determinant and of the inverse of its absolute value, has vanishing derivatives along vector
fields. -/
theorem frameDeriv_det_frameMatrix_mul_frameRatio (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) (i : Fin 3) (x : M) :
    frameDeriv e i (fun y => (frameMatrix he e' y).det * frameRatio he e' y) x = 0 := by
  set s : M → ℝ := fun y => (frameMatrix he e' y).det * frameRatio he e' y with hs
  have hsm : ContMDiff I 𝓘(ℝ) ∞ s :=
    (contMDiff_det_frameMatrix he he').mul (contMDiff_frameRatio he he')
  have hsq : ∀ y, s y * s y = 1 := by
    intro y
    have h0 : (frameMatrix he e' y).det ≠ 0 := (isUnit_det_frameMatrix he he' y).ne_zero
    simp only [hs, frameRatio]
    rw [mul_mul_mul_comm, ← mul_inv, abs_mul_abs_self, mul_inv_cancel₀ (mul_self_ne_zero.2 h0)]
  have h1 := frameDeriv_mul_of_contMDiff (e := e) hsm hsm i x
  have h2 : frameDeriv e i (fun y => s y * s y) x = 0 := by
    have : (fun y => s y * s y) = fun _ => (1 : ℝ) := funext hsq
    rw [this]
    simp only [frameDeriv, mfderiv_const]
    rfl
  rw [h2] at h1
  have hs0 : s x ≠ 0 := fun h => by simpa [h] using hsq x
  have h3 : 2 * (s x * frameDeriv e i s x) = 0 := by linarith
  rcases mul_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left two_ne_zero) with h | h
  · exact absurd h hs0
  · exact h

/-- On a compact manifold, a closed two-form of class `L²_k` for a smooth frame is one for every
other smooth frame. -/
theorem closedTwoForms_subset_of_frames [T2Space M] [CompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ) (k : ℕ) :
    closedTwoForms he k ⊆ closedTwoForms he' k := by
  rintro η ⟨hS, hcl⟩
  refine ⟨fun i j => ?_, fun w hw hcs => ?_⟩
  · have h1 : (fun x => η x ![e' i x, e' j x]) =
        fun x => ∑ l, ∑ m, (frameMatrix he e' x i l * frameMatrix he e' x j m) •
          η x ![e l x, e m x] := by
      funext x
      conv_lhs => rw [← sum_frameMatrix_smul he e' i x, ← sum_frameMatrix_smul he e' j x]
      rw [apply_sum_smul_sum_smul]
      rfl
    rw [h1]
    refine MemFrameL2Sobolev.of_frames he he' (MemFrameL2Sobolev.sum _ fun l _ =>
      MemFrameL2Sobolev.sum _ fun m _ => ?_)
    exact (hS l m).smul_of_contMDiff
      ((contMDiff_frameMatrix he he' i l).mul (contMDiff_frameMatrix he he' j m))
  · set s : M → ℝ := fun y => (frameMatrix he e' y).det * frameRatio he e' y with hs
    have hsm : ContMDiff I 𝓘(ℝ) ∞ s :=
      (contMDiff_det_frameMatrix he he').mul (contMDiff_frameRatio he he')
    obtain ⟨hint, hzero⟩ := hcl (fun y => s y * w y) (hsm.mul hw) hcs.mul_left
    have hpt : ∀ x, frameRatio he e' x •
        ∑ i : Fin 3, frameDeriv e' i w x * η x ![e' (i + 1) x, e' (i + 2) x] =
        ∑ i : Fin 3, frameDeriv e i (fun y => s y * w y) x *
          η x ![e (i + 1) x, e (i + 2) x] := by
      intro x
      rw [sum_frameDeriv_mul_of_frames he e' η w x, smul_eq_mul, ← mul_assoc,
        mul_comm (frameRatio he e' x), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [frameDeriv_mul_of_contMDiff hsm hw i x,
        frameDeriv_det_frameMatrix_mul_frameRatio he he' i x]
      ring
    rw [integrable_frameVolume_iff_frameRatio_smul he he',
      integral_frameVolume_eq_integral_frameRatio_smul he he']
    simp only [hpt]
    exact ⟨hint, hzero⟩

/-- **The closed two-forms of class `L²_k` do not depend on the frame.**  On a compact Hausdorff
three-manifold without boundary, the closed two-forms of Sobolev class `L²_k` of two smooth
frames are the same. -/
theorem closedTwoForms_eq_of_frames [T2Space M] [CompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ) (k : ℕ) :
    closedTwoForms he k = closedTwoForms he' k :=
  Subset.antisymm (closedTwoForms_subset_of_frames he he' k)
    (closedTwoForms_subset_of_frames he' he k)

end SeibergWitten
