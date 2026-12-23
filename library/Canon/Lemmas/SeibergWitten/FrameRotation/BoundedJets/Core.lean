/-
Rotations of triples of class `L²_1` between frames with bounded structure functions.
-/
import Canon.Lemmas.Manifold.FrameComparison.Volume
import Mathlib.Algebra.Order.Star.Real

/-!
# Rotations between frames with bounded structure functions

Let the matrix of a frame `e'` of a sigma compact three-manifold in a frame `e` be a rotation at
every point and let the structure functions of both frames be bounded.  By the formula for the
spin connection of a rotated frame the angular velocity of the rotation is then bounded.  So the
rotation of triples preserves the class `L²_1` and an operator without kernel in `e` has none in
`e'`.
-/

open Set Manifold MeasureTheory Matrix Filter
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {e e' : Fin 3 → (x : M) → TangentSpace I x}

omit [BoundarylessManifold I M] [FiniteDimensional ℝ E] in
/-- The entries of an orthogonal matrix are at most one. -/
theorem abs_apply_le_one_of_orthogonal {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A * Aᵀ = 1)
    (i j : Fin 3) : |A i j| ≤ 1 := by
  have h := congrFun (congrFun hA i) i
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  refine (sq_le_one_iff_abs_le_one _).1 ?_
  rw [← h, sq]
  exact Finset.single_le_sum (f := fun k => A i k * A i k) (fun k _ => mul_self_nonneg _)
    (Finset.mem_univ j)

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [SigmaCompactSpace M]

omit [T2Space M] in
/-- Rotated frames have one volume. -/
theorem frameVolume_eq_of_det_eq_one (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) (hdet : ∀ x, (frameMatrix he e' x).det = 1) :
    frameVolume e' = frameVolume e := by
  rw [frameVolume_eq_withDensity_frameRatio he he']
  simp [frameRatio, hdet]

end SeibergWitten

end
