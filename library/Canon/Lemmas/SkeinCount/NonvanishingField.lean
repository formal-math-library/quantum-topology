/-
Vector fields without zeros.
-/
import Canon.Manifold.Intersection
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Vector fields without zeros

* `Manifold.transverse_zeroSection`: such a field has transverse zeros, as it has none.
-/

open scoped Manifold

/-- A vector field without zeros is transverse to the zero section. -/
theorem Manifold.transverse_zeroSection {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] {v : ∀ m : M, TangentSpace I m} (hv : ∀ m, v m ≠ 0) :
    Transverse I I I.tangent (fun m => (⟨m, v m⟩ : TangentBundle I M)) fun m => ⟨m, 0⟩ := by
  intro a b h
  obtain ⟨rfl, h⟩ := Bundle.TotalSpace.mk.inj h
  exact absurd (eq_of_heq h) (hv a)
