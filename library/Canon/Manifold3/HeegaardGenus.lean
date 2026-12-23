/-
The Heegaard genus of a smooth three-manifold.
-/
import Canon.Manifold3.HeegaardSplitting
import Mathlib.Data.ENat.Lattice

/-!
# The Heegaard genus

* `Manifold3.smoothHeegaardGenus M`: the least genus of a smooth Heegaard splitting of `M`.
-/

open scoped Manifold ContDiff

namespace Manifold3

/-- The **Heegaard genus** of the smooth three-manifold `M`: the least `g ≥ 0` such that `M` is the
union of two smoothly embedded handlebodies of genus `g` glued along their common boundary surface.

See more: wong-quantum-invariants-can p.1
Convention: splittings are smooth; the value is `⊤` for a space with no Heegaard splitting, which is outside the source's domain of closed connected orientable manifolds. -/
noncomputable def smoothHeegaardGenus (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M] : ℕ∞ :=
  ⨅ (g : ℕ) (_ : ∃ H₁ H₂ : Set M, IsSmoothHeegaardSplitting g H₁ H₂), (g : ℕ∞)

end Manifold3
