/-
A flow that raises a height and keeps a knot, and the projection of a slab to a level.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.BandFlow
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Flows of a slab that keep a knot

In a slab of heights where a knot is monotone a flow may raise the height at unit speed along the
knot. It projects the slab to any of its levels, taking the knot to its crossings and the rest of
the slab off them, and deforms the rest of the slab to the rest of the level.

## Main definitions

* `Manifold3.SeifertIsotopy.Thin.IsKnotFlow`
* `Manifold3.SeifertIsotopy.Thin.levelProj`

## Main results

* `Manifold3.SeifertIsotopy.Thin.IsKnotFlow.levelProj_mem_range_iff`
* `Manifold3.SeifertIsotopy.Thin.IsKnotFlow.continuous_levelProj`
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy.Thin

variable {M : Type} [TopologicalSpace M]

/-- A flow that raises the height at unit speed between the heights `c` and `d` and takes points
of the knot there to points of the knot. -/
structure IsKnotFlow [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] (h : M → ℝ) (γ : ℝ → M)
    (Θ : ℝ → M → M) (c d : ℝ) : Prop where
  lt : c < d
  smooth : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => Θ p.1 p.2
  map_zero : ∀ x, Θ 0 x = x
  map_add : ∀ a b x, Θ (a + b) x = Θ a (Θ b x)
  height : ∀ s x, h x ∈ Icc c d → h x + s ∈ Icc c d → h (Θ s x) = h x + s
  knot : ∀ s r, h (γ r) ∈ Icc c d → h (γ r) + s ∈ Icc c d → Θ s (γ r) ∈ range γ

/-- The projection along a flow to the level `t`. -/
def levelProj (h : M → ℝ) (Θ : ℝ → M → M) (t : ℝ) (x : M) : M :=
  Θ (t - h x) x

omit [TopologicalSpace M] in
theorem levelProj_of_eq {h : M → ℝ} {Θ : ℝ → M → M} (h0 : ∀ x, Θ 0 x = x) {t : ℝ} {x : M}
    (hx : h x = t) : levelProj h Θ t x = x := by
  rw [levelProj, hx, sub_self, h0]

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {h : M → ℝ} {γ : ℝ → M} {Θ : ℝ → M → M}
  {c d t t' : ℝ} (hΘ : IsKnotFlow h γ Θ c d)
include hΘ

theorem IsKnotFlow.height_levelProj (ht : t ∈ Icc c d) {x : M} (hx : h x ∈ Icc c d) :
    h (levelProj h Θ t x) = t := by
  rw [levelProj, hΘ.height _ _ hx (by rwa [add_sub_cancel]), add_sub_cancel]

/-- A projection is on the knot only for a point of the knot. -/
theorem IsKnotFlow.levelProj_mem_range_iff (ht : t ∈ Icc c d) {x : M} (hx : h x ∈ Icc c d) :
    levelProj h Θ t x ∈ range γ ↔ x ∈ range γ := by
  constructor
  · rintro ⟨r, hr⟩
    have hh : h (γ r) = t := by rw [hr]; exact hΘ.height_levelProj ht hx
    have := hΘ.knot (h x - t) r (hh ▸ ht) (by rwa [hh, add_sub_cancel])
    rwa [hr, levelProj, ← hΘ.map_add, sub_add_sub_cancel, sub_self, hΘ.map_zero] at this
  · rintro ⟨r, rfl⟩
    exact hΘ.knot _ _ hx (by rwa [add_sub_cancel])

/-- Projections compose. -/
theorem IsKnotFlow.levelProj_levelProj (ht' : t' ∈ Icc c d) {x : M} (hx : h x ∈ Icc c d) :
    levelProj h Θ t (levelProj h Θ t' x) = levelProj h Θ t x := by
  show Θ (t - h (levelProj h Θ t' x)) (Θ (t' - h x) x) = _
  rw [hΘ.height_levelProj ht' hx, ← hΘ.map_add, sub_add_sub_cancel]
  rfl

theorem IsKnotFlow.continuous_levelProj (hh : Continuous h) : Continuous (levelProj h Θ t) :=
  hΘ.smooth.continuous.comp ((continuous_const.sub hh).prodMk continuous_id)

end Manifold3.SeifertIsotopy.Thin

end
