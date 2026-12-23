import Canon.Other.Proofs.Lemmas.Knot.SphereThree
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.LevelSphere
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.Basic
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Spheres in the three-sphere bound balls

By Alexander's theorem, read in the stereographic chart at a point outside, a smooth sphere in a
part of the three-sphere with connected complement bounds a smooth ball in that part.

## Main results

* `Canon.Chartwise.spheresBoundBalls_sphereThree`
-/

noncomputable section

open Set Metric Module
open scoped Manifold ContDiff

namespace Canon.Chartwise

/-- Smooth spheres in a part of the three-sphere with connected complement bound smooth balls in
it. -/
theorem spheresBoundBalls_sphereThree {O : Set SphereThree} (hO : IsConnected Oᶜ) :
    SpheresBoundBalls O := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  intro U f hU hf hreg hsub hsphere
  obtain ⟨x, hx⟩ := hO.nonempty
  set φ := chartAt (EuclideanSpace ℝ (Fin 3)) (-x)
  have hsrc : φ.source = {x}ᶜ := by
    have : φ = stereographic' 3 (-(-x)) := rfl
    rw [this, stereographic'_source, neg_neg]
  have ht : φ.target = univ := stereographic'_target _
  have hZ : IsLevelSphere {y | y ∈ U ∧ f y = 0} := ⟨hsphere, U, f, hU, hf, hreg, rfl⟩
  have hxZ : Disjoint Oᶜ {y | y ∈ U ∧ f y = 0} := disjoint_compl_left.mono_right hsub
  obtain ⟨Φ, h1, h2, h3, h4, h5⟩ := hZ.exists_chart (φ := φ) contMDiffOn_chart
    contMDiffOn_chart_symm ht fun y hy => hsrc ▸ fun e =>
      disjoint_left.1 hxZ hx (mem_singleton_iff.1 e ▸ hy)
  refine ⟨Φ, h1, h2, h3, h5, fun y hy => ?_⟩
  by_contra hyO
  exact disjoint_left.1 (disjoint_closedBall_of_notMem h3 hO.isPreconnected (h5 ▸ hxZ) hx
    (by simp [h4, hsrc])) hy hyO

end Canon.Chartwise
