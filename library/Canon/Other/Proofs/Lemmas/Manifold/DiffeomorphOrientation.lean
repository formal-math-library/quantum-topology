import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Manifold.ProductOrientation

/-!
# Inverse diffeomorphisms and products of orientations

The inverse of an orientation-preserving diffeomorphism preserves orientation, and reversing the
second factor reverses a product orientation.
-/

noncomputable section

open Module
open scoped Manifold ContDiff

namespace Canon

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {H H' : Type*}
  [TopologicalSpace H] [TopologicalSpace H'] {I : ModelWithCorners ℝ E H}
  {J : ModelWithCorners ℝ F H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
  {o : ManifoldOrientation I M} {o' : ManifoldOrientation J N}

theorem ManifoldOrientation.neg_prod_right (o : ManifoldOrientation I M)
    (o' : ManifoldOrientation J N) : -o.prod o' = o.prod (-o') := by
  ext1
  funext p
  exact (prodOrientation_neg_right _ _).symm

/-- The inverse of an orientation-preserving diffeomorphism preserves orientation. -/
theorem IsOrientationPreserving.symm_diffeomorph {φ : M ≃ₘ^∞⟮I, J⟯ N}
    (h : IsOrientationPreserving o o' φ) : IsOrientationPreserving o' o φ.symm := fun y => by
  have hx := h (φ.symm y)
  rw [φ.apply_symm_apply] at hx
  refine hx.symm fun v => ?_
  have hc := mfderiv_comp (I := J) (I' := I) (I'' := J) y
    ((φ.mdifferentiable (by simp)) (φ.symm y)) ((φ.symm.mdifferentiable (by simp)) y)
  rw [show φ ∘ φ.symm = id from funext φ.apply_symm_apply, mfderiv_id] at hc
  exact (DFunLike.congr_fun hc v).symm

end Canon
