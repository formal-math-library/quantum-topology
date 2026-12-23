/-
The restricted perturbations of two orthonormal frames of one orientation.
-/
import Canon.Lemmas.SeibergWitten.ChernFormClosed

/-!
# Restricted perturbations and rotations of the frame: basic lemmas

Let `e` and `e'` be two smooth frames of a three-manifold without boundary such that the matrix
`A` of `e'` in `e` (`Manifold.frameMatrix`) is a rotation at every point: the two frames are
orthonormal for one Riemannian metric and define one orientation.  Let `u` be a smooth vector
field without zeros, with the directions `n` in `e` and `n'` in `e'`.
-/

open Set Manifold MeasureTheory Matrix
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace SeibergWitten

section Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {e e' : Fin 3 → (x : M) → TangentSpace I x}

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] in
/-- The curvature of the gauge field `A₀ + i a` is antisymmetric in the two frame fields. -/
theorem curvature_swap (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (x : M) (a : Fin 3 → ℝ) (da : Fin 3 → Fin 3 → ℝ) (k l : Fin 3) :
    curvature he u x a da l k = -curvature he u x a da k l := by
  have hc : ∀ m, structureFunction he l k m x = -structureFunction he k l m x := by
    intro m
    unfold structureFunction
    rw [VectorField.mlieBracket_swap_apply, map_neg]
  unfold curvature
  rw [← cross_anticomm (frameDeriv e k (direction he u) x) (frameDeriv e l (direction he u) x)]
  simp only [hc, neg_mul, Finset.sum_neg_distrib, dotProduct_neg]
  ring

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] in
/-- The curvature of the gauge field `A₀ + i (a - b)`: the curvature of `A₀ + i a` minus the
exterior derivative of `b`. -/
theorem curvature_sub (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (x : M) (a b : Fin 3 → ℝ) (da db : Fin 3 → Fin 3 → ℝ) (k l : Fin 3) :
    curvature he u x (a - b) (da - db) k l =
      curvature he u x a da k l
        - (db k l - db l k - ∑ m, structureFunction he k l m x * b m) := by
  unfold curvature
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  ring

end Curvature

end SeibergWitten
