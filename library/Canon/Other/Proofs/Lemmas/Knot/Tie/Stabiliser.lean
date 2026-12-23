import Canon.Other.Proofs.Lemmas.Knot.Tie.Chart
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Linear maps that fix the first axis

A linear map of positive determinant that fixes the first axis is reached from the identity by a
smooth path of such maps: the block on the other two coordinates is a rotation times an upper
triangular matrix with positive diagonal.
-/

noncomputable section

open scoped ContDiff
open Real

namespace Canon.Tie

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The matrices fixing the first basis vector with a block given by an angle `φ` and a triangle
`a, b, d`. -/
def blockMatrix (p q φ a b d : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, p, q; 0, cos φ * a, cos φ * b - sin φ * d; 0, sin φ * a, sin φ * b + cos φ * d]

/-- The determinant of a block matrix. -/
lemma det_blockMatrix (p q φ a b d : ℝ) : (blockMatrix p q φ a b d).det = a * d := by
  simp [blockMatrix, Matrix.det_fin_three]
  linear_combination a * d * sin_sq_add_cos_sq φ

/-- Every matrix of positive determinant fixing the first basis vector is a block matrix with
positive diagonal. -/
lemma exists_eq_blockMatrix {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : 0 < M.det) (h0 : M 0 0 = 1)
    (h1 : M 1 0 = 0) (h2 : M 2 0 = 0) :
    ∃ p q φ a b d, 0 < a ∧ 0 < d ∧ M = blockMatrix p q φ a b d := by
  have hdet : M.det = M 1 1 * M 2 2 - M 1 2 * M 2 1 := by
    rw [Matrix.det_fin_three, h0, h1, h2]; ring
  set z : ℂ := ⟨M 1 1, M 2 1⟩ with hz
  have hz0 : z ≠ 0 := fun h => by
    have hp : M 1 1 = 0 := congrArg Complex.re h
    have hr : M 2 1 = 0 := congrArg Complex.im h
    rw [hdet, hp, hr] at hM; linarith
  have hcos : cos z.arg = M 1 1 / ‖z‖ := Complex.cos_arg hz0
  have hsin : sin z.arg = M 2 1 / ‖z‖ := Complex.sin_arg z
  have ha : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hn : ‖z‖ ^ 2 = M 1 1 ^ 2 + M 2 1 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_mk]; ring
  refine ⟨M 0 1, M 0 2, z.arg, ‖z‖, (M 1 1 * M 1 2 + M 2 1 * M 2 2) / ‖z‖,
    M.det / ‖z‖, ha, div_pos hM ha, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [blockMatrix, h0, h1, h2, hcos, hsin] <;>
    field_simp
  · rw [hdet]; linear_combination M 1 2 * hn
  · rw [hdet]; linear_combination M 2 2 * hn

/-- A linear map of positive determinant fixing the first axis is reached from the identity by a
smooth path of invertible maps fixing it. -/
theorem exists_path_fixing_axis {A : E →L[ℝ] E} (hA : 0 < A.det)
    (h1 : A (axis 1) = axis 1) :
    ∃ γ : ℝ → E →L[ℝ] E, ContDiff ℝ ∞ γ ∧ (∀ u, IsUnit (γ u)) ∧
      (∀ u s, γ u (axis s) = axis s) ∧ γ 0 = 1 ∧ γ 1 = A := by
  set Φ := Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ)
  obtain ⟨M, hMA⟩ := Φ.surjective A
  have hMA : Φ M = A := hMA
  have hcol : ∀ i, M i 0 = (axis 1 : E) i := fun i => by
    rw [← hMA] at h1
    rw [← h1]
    simp [Φ, Matrix.ofLp_toEuclideanCLM, axis, Matrix.mulVec_single]
  obtain ⟨p, q, φ, a, b, d, ha, hd, hM⟩ := exists_eq_blockMatrix
    (M := M) (by rw [← det_toEuclideanCLM]; show 0 < (Φ M).det; rwa [hMA])
    (by simpa [axis] using hcol 0) (by simpa [axis] using hcol 1) (by simpa [axis] using hcol 2)
  set Γ : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun u =>
    blockMatrix (smoothTransition u * p) (smoothTransition u * q) (smoothTransition u * φ)
      (1 + smoothTransition u * (a - 1)) (smoothTransition u * b)
      (1 + smoothTransition u * (d - 1)) with hΓ
  have hdet : ∀ u, (Γ u).det ≠ 0 := fun u => by
    have h0 := smoothTransition.nonneg u
    have h1 := smoothTransition.le_one u
    have hpos : ∀ c : ℝ, 0 < c → 0 < 1 + smoothTransition u * (c - 1) := fun c hc => by
      rcases eq_or_lt_of_le h0 with e | e
      · rw [← e]; linarith
      · nlinarith [mul_pos e hc]
    rw [hΓ, det_blockMatrix]
    exact (mul_pos (hpos a ha) (hpos d hd)).ne'
  refine ⟨fun u => Φ (Γ u), ?_, fun u => ?_, fun u s => ?_, ?_, ?_⟩
  · rw [contDiff_clm_apply_iff (𝕜 := ℝ)]
    intro x
    refine contDiff_euclidean.2 fun i => ?_
    have hs : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
    fin_cases i <;>
      simp [Φ, Matrix.ofLp_toEuclideanCLM, Γ, blockMatrix, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three] <;> fun_prop
  · exact ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (hdet u))).map Φ
  · ext i
    fin_cases i <;> simp [Φ, Matrix.ofLp_toEuclideanCLM, Γ, blockMatrix, axis, Matrix.mulVec,
      dotProduct]
  · have : Γ 0 = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Γ, blockMatrix, smoothTransition.zero]
    simp [this]
  · have : Γ 1 = M := by rw [hM]; simp [Γ, smoothTransition.one]
    simp [this, hMA]

end Canon.Tie
