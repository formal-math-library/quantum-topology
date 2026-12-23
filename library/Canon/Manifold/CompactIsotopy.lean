/-
Compactly supported isotopies of a manifold.
-/
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Compactly supported isotopies

An isotopy of a manifold `N` is a family of diffeomorphisms of `N`, depending smoothly on a real
parameter and starting at the identity.  It is compactly supported when all its stages fix every
point outside one compact subset of `N`.

## Main definitions

* `Manifold.IsCompactlySupportedIsotopy IN ψ`: the family `ψ` is a compactly supported isotopy.
-/

open scoped Manifold ContDiff

namespace Manifold

variable {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  {HN : Type*} [TopologicalSpace HN] (IN : ModelWithCorners ℝ EN HN)
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]

/-- A family `ψ t` of diffeomorphisms of the manifold `N`, indexed by the real numbers, is a
compactly supported isotopy: the map `(t, x) ↦ ψ t x` is smooth, `ψ 0` is the identity, and
there is a compact subset `K` of `N` such that every `ψ t` fixes every point outside `K`.

See more: standard textbooks
Convention: the parameter runs over the whole real line; the isotopy moves a subset `S` of `N` to `ψ 1 '' S`. -/
def IsCompactlySupportedIsotopy (ψ : ℝ → N ≃ₘ⟮IN, IN⟯ N) : Prop :=
  ContMDiff (𝓘(ℝ, ℝ).prod IN) IN ∞ (fun p : ℝ × N => ψ p.1 p.2) ∧
    ψ 0 = Diffeomorph.refl IN N ∞ ∧
    ∃ K : Set N, IsCompact K ∧ ∀ t, ∀ x ∉ K, ψ t x = x

end Manifold
