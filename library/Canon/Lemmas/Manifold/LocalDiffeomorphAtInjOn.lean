/-
A local diffeomorphism at a point is injective near the point and open at the point.
-/
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Local diffeomorphisms at a point: injectivity and openness near the point

Two elementary consequences of Mathlib's `IsLocalDiffeomorphAt`, used to show that a given map is
*not* a local diffeomorphism at a point:

* `IsLocalDiffeomorphAt.exists_injOn`: the map is injective on a neighbourhood of the point;
* `IsLocalDiffeomorphAt.range_mem_nhds`: its image is a neighbourhood of the image of the
  point;
* `Manifold.not_isLocalDiffeomorphAt_of_eq_on_line`: a map on a product `ℝ × Y` which takes, at
  points `(s, y)` with `s ≠ 0` arbitrarily small, the same value as at `(0, y)` is not a local
  diffeomorphism at `(0, y)`.
-/

open Set Filter Topology
open scoped Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H : Type*} [TopologicalSpace H] {G : Type*} [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] {n : WithTop ℕ∞}

/-- A local diffeomorphism at `x` is injective on a neighbourhood of `x`. -/
theorem IsLocalDiffeomorphAt.exists_injOn {f : M → N} {x : M}
    (hf : IsLocalDiffeomorphAt I J n f x) : ∃ U ∈ 𝓝 x, InjOn f U := by
  obtain ⟨Φ, hx, hΦ⟩ := hf
  refine ⟨Φ.source, Φ.open_source.mem_nhds hx, fun a ha b hb hab => ?_⟩
  exact Φ.toPartialEquiv.injOn ha hb (by rw [← hΦ ha, ← hΦ hb]; exact hab)

/-- The image of a local diffeomorphism at `x` is a neighbourhood of the image of `x`. -/
theorem IsLocalDiffeomorphAt.range_mem_nhds {f : M → N} {x : M}
    (hf : IsLocalDiffeomorphAt I J n f x) : range f ∈ 𝓝 (f x) := by
  obtain ⟨Φ, hx, hΦ⟩ := hf
  have hfx : f x ∈ Φ.target := by rw [hΦ hx]; exact Φ.toPartialEquiv.map_source hx
  refine mem_of_superset (Φ.open_target.mem_nhds hfx) fun y hy => ?_
  refine ⟨Φ.toPartialEquiv.symm y, ?_⟩
  rw [hΦ (Φ.toPartialEquiv.map_target hy)]
  exact Φ.toPartialEquiv.right_inv hy

namespace Manifold

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] {G' : Type*} [TopologicalSpace G']
  {J' : ModelWithCorners ℝ F' G'}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H' Y]
  {Z : Type*} [TopologicalSpace Z] [ChartedSpace G' Z]

/-- A map on `ℝ × Y` which takes the same value at `(0, y)` and at points `(s, y)` with `s ≠ 0`
arbitrarily small is not a local diffeomorphism at `(0, y)`. -/
theorem not_isLocalDiffeomorphAt_of_eq_on_line {f : ℝ × Y → Z} {y : Y}
    (h : ∀ ε : ℝ, 0 < ε → ∃ s : ℝ, s ≠ 0 ∧ |s| < ε ∧ f (s, y) = f (0, y)) :
    ¬ IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod I') J' n f (0, y) := by
  intro hf
  obtain ⟨U, hU, hinj⟩ := hf.exists_injOn
  have hc : Continuous fun s : ℝ => ((s, y) : ℝ × Y) := continuous_id.prodMk continuous_const
  have hV : (fun s : ℝ => ((s, y) : ℝ × Y)) ⁻¹' U ∈ 𝓝 (0 : ℝ) :=
    hc.continuousAt.preimage_mem_nhds hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hV
  obtain ⟨s, hs0, hsε, hs⟩ := h ε hε
  have hsU : ((s, y) : ℝ × Y) ∈ U := hball (by simpa [Real.dist_eq] using hsε)
  have h0U : ((0, y) : ℝ × Y) ∈ U := mem_of_mem_nhds hU
  exact hs0 (congrArg Prod.fst (hinj hsU h0U hs))

end Manifold
