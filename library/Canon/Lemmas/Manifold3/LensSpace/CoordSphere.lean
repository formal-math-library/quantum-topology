/-
Lens space projections in complex coordinates.
-/
import Canon.Lemmas.Manifold3.LensSpace.Oriented

/-!
# Lens space projections in complex coordinates

A map of the sphere of `ℝ⁴` which is a lens space projection in complex coordinates is a local
diffeomorphism.
-/

open Metric
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

universe u

namespace Manifold3

attribute [local instance] finrank_real_complexPlane_eq_three_add_one

variable {E H : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- A map of the sphere of `ℝ⁴` which is a lens space projection in complex coordinates is a
local diffeomorphism. -/
theorem isLocalDiffeomorph_of_comp_coordSphere {p : ℕ} {q : ℤ}
    {π : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    (h : IsLensSpaceProjection I p q (π ∘ coordSphere)) :
    IsLocalDiffeomorph (𝓡 3) I ∞ π := fun y => by
  have e : (π ∘ coordSphere) ∘ coordSphere.symm = π := funext fun z =>
    congrArg π (coordSphere.toEquiv.apply_symm_apply z)
  have h' := (coordSphere.symm.isLocalDiffeomorph y).comp I M (h.1 (coordSphere.symm y))
  rwa [e] at h'

end Manifold3
