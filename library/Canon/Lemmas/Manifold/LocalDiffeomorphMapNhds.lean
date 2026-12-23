/-
Neighbourhoods under local diffeomorphisms.
-/
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Neighbourhoods under a local diffeomorphism

## Main results

* `IsLocalDiffeomorphAt.map_nhds_eq'`.
-/

open Filter
open scoped Topology Manifold

/-- A local diffeomorphism carries the neighbourhoods of a point to those of its value. -/
theorem IsLocalDiffeomorphAt.map_nhds_eq' {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners 𝕜 E H} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {N : Type*} [TopologicalSpace N]
    [ChartedSpace H' N] {n : WithTop ℕ∞} {f : M → N} {x : M}
    (hf : IsLocalDiffeomorphAt I J n f x) : map f (𝓝 x) = 𝓝 (f x) := by
  obtain ⟨Φ, hx, hΦ⟩ := hf
  rw [hΦ hx]
  exact (map_congr (eventually_of_mem (Φ.open_source.mem_nhds hx) hΦ)).trans
    (Φ.toOpenPartialHomeomorph.map_nhds_eq hx)
