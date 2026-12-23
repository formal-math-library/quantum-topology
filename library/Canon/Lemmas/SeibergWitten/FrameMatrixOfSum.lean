/-
The restricted perturbations of two frames of one orientation.
-/
import Canon.Lemmas.Manifold.FrameComparison.Volume

/-!
# The matrix of a frame in another frame

* `SeibergWitten.frameMatrix_eq_of_forall_eq_sum_smul`: the matrix of the frame `e' i = ∑ j, A i j •
  e j` in the frame `e` is `A`.
-/

open Set Manifold MeasureTheory Matrix
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace SeibergWitten

section Perturbations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e e' : Fin 3 → (x : M) → TangentSpace I x}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] in
/-- The matrix of the frame `e' i = ∑ j, A i j • e j` in the frame `e` is `A`. -/
theorem frameMatrix_eq_of_forall_eq_sum_smul (he : IsLocalFrameOn I E ∞ e univ) {x : M}
    {A : Matrix (Fin 3) (Fin 3) ℝ} (h : ∀ i, e' i x = ∑ j, A i j • e j x) :
    frameMatrix he e' x = A := by
  ext i j
  change he.coeff j x (e' i x) = A i j
  rw [h i, map_sum, Finset.sum_eq_single j]
  · rw [map_smul, he.coeff_self (mem_univ x), if_pos rfl, smul_eq_mul, mul_one]
  · intro l _ hl
    rw [map_smul, he.coeff_self (mem_univ x), if_neg hl, smul_zero]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

end Perturbations

end SeibergWitten
