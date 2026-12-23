/-
Piecewise linear homeomorphisms with a bound on their complexity.
-/
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Algebra.ContinuousAffineMap
import Mathlib.Topology.Bornology.Basic
import Canon.Lemmas.Reidemeister.Polygon

/-!
# Piecewise linear homeomorphisms of bounded complexity

A homeomorphism `h` of a normed space is piecewise linear within `N` if it moves only a bounded
set and is affine on each of the closed regions into which at most `N` affine functions cut the
space.

## Main definitions

* `LowDimensionalTopology.IsPLWithin`.
* `LowDimensionalTopology.IsLinearOnEdges`: a map is affine on each edge of a configuration.
-/

open Set

namespace LowDimensionalTopology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The homeomorphism `h` moves only a bounded set, and there are at most `N` affine functions
such that, for every choice of their signs, `h` agrees with an affine map on the closed region
where they have these signs. -/
structure IsPLWithin (N : ℕ) (h : E ≃ₜ E) : Prop where
  affine_on_regions : ∃ s : Finset (E →ᴬ[ℝ] ℝ), s.card ≤ N ∧
    ∀ σ : (E →ᴬ[ℝ] ℝ) → Bool, ∃ g : E →ᴬ[ℝ] E,
      EqOn h g {x | ∀ f ∈ s, if σ f then 0 ≤ f x else f x ≤ 0}
  isBounded_moved : Bornology.IsBounded {x | h x ≠ x}

/-- The map `h` runs affinely along every edge of the configuration `v`, so that the image of the
polygons of `v` is the polygons of `h ∘ v`, edge by edge. -/
def IsLinearOnEdges {ι : Type*} (next : ι → ι) (h : E → E) (v : ι → E) : Prop :=
  ∀ a, ∀ s ∈ Icc (0 : ℝ) 1,
    h (Reidemeister.edgePoint next v a s) = Reidemeister.edgePoint next (h ∘ v) a s

/-- A larger bound is a bound. -/
theorem IsPLWithin.mono {N N' : ℕ} {h : E ≃ₜ E} (hh : IsPLWithin N h) (hN : N ≤ N') :
    IsPLWithin N' h := by
  obtain ⟨s, hs, hg⟩ := hh.affine_on_regions
  exact ⟨⟨s, hs.trans hN, hg⟩, hh.isBounded_moved⟩

end LowDimensionalTopology
