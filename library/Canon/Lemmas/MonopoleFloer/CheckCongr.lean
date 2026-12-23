/-
Modules that are isomorphic to the “to” homology.
-/
import Canon.MonopoleFloer.IntegralHomology

/-!
# The “to” homology up to isomorphism

## Main result

* `MonopoleFloer.IsCheckHomology.congr`
-/

open scoped ContDiff Manifold Polynomial

namespace MonopoleFloer

/-- A module isomorphic to the “to” homology is the “to” homology. -/
theorem IsCheckHomology.congr {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
    {V W : ModuleCat.{0} ℤ[X]} (hV : IsCheckHomology o s V) (f : V ≃ₗ[ℤ[X]] W) :
    IsCheckHomology o s W := by
  obtain ⟨h, e, he, u, q, hq, d, p, σ, ⟨g⟩⟩ := hV
  exact ⟨h, e, he, u, q, hq, d, p, σ, ⟨g.trans f⟩⟩

end MonopoleFloer
