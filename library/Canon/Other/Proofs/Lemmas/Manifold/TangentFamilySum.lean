import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Sums of families of tangent vectors

A pointwise sum of two continuous families of tangent vectors over the same points is continuous.
-/

noncomputable section

open scoped Manifold

namespace Canon

/-- The sum of two continuous families of tangent vectors over the same points is continuous. -/
theorem continuous_tangentFamily_add {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) 1 M] {α : Type*}
    [TopologicalSpace α] {p : α → M} {v w : ∀ a, TangentSpace (𝓡 n) (p a)}
    (hv : Continuous fun a => (⟨p a, v a⟩ : TangentBundle (𝓡 n) M))
    (hw : Continuous fun a => (⟨p a, w a⟩ : TangentBundle (𝓡 n) M)) :
    Continuous fun a => (⟨p a, v a + w a⟩ : TangentBundle (𝓡 n) M) := by
  refine continuous_iff_continuousAt.2 fun a => ?_
  obtain ⟨hp, hs⟩ := (FiberBundle.continuousAt_totalSpace _ _).1 hv.continuousAt
  obtain ⟨-, ht⟩ := (FiberBundle.continuousAt_totalSpace _ _).1 hw.continuousAt
  refine (FiberBundle.continuousAt_totalSpace _ _).2 ⟨hp, ?_⟩
  refine (hs.add ht).congr ?_
  set e := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n) : M → Type _) (p a)
  filter_upwards [hp.preimage_mem_nhds (e.open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt' _))] with b hb
  exact ((e.linear ℝ hb).map_add (v b) (w b)).symm

end Canon
