/-
Inverses of injective orientation-preserving local diffeomorphisms.
-/
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Orientations and inverses on open sets

The inverse on an open set of an injective local diffeomorphism which preserves orientation
preserves orientation.

## Main results

* `FarTopology.ConformalBlocks.CurveGlueing.preservesAt_invFunOn`.
-/

open Set Function Filter Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.ConformalBlocks.CurveGlueing

/-- The plane. -/
private abbrev E₂ : Type := EuclideanSpace ℝ (Fin 2)

variable {P : Type} [TopologicalSpace P] [ChartedSpace E₂ P] [IsManifold (𝓡 2) ∞ P]
  {A : Type} [TopologicalSpace A] [ChartedSpace E₂ A] [IsManifold (𝓡 2) ∞ A]
  {o : Orientation (𝓡 2) P} {oA : Orientation (𝓡 2) A}

/-- **The inverse on an open set preserves orientation** where the map does. -/
theorem preservesAt_invFunOn [Nonempty P] {f : P → A} {s : Set P} (hs : IsOpen s)
    (hinj : InjOn f s) {x : P} (hx : x ∈ s) (hf : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ f x)
    (ho : o.PreservesAt oA f x) : oA.PreservesAt o (invFunOn f s) (f x) := by
  refine ho.of_comp_right ((o.preservesAt_id x).congr_of_eventuallyEq ?_)
    ((Manifold.isLocalDiffeomorphAt_invFunOn hs hinj hx hf).mdifferentiableAt (by simp))
    (hf.mdifferentiableAt (by simp))
  filter_upwards [hs.mem_nhds hx] with y hy
  exact (hinj.leftInvOn_invFunOn hy).symm

end FarTopology.ConformalBlocks.CurveGlueing

end
