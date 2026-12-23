/-
Charts of a smooth 3-manifold in which two transverse level surfaces are coordinate planes.
-/
import Canon.Lemmas.Published5.HalfSpaceChart
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Charts for two transverse level surfaces

Two smooth functions with independent differentials at a point of a 3-manifold are coordinates
there.

## Main results

* `Links5.LevelGraph.exists_chart_of_surjective`: the chart.

This file contains auxiliary lemmas only.
-/

open Set Topology Published5
open scoped Manifold ContDiff

noncomputable section

namespace Links5.LevelGraph

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- **Two smooth functions with independent differentials at a point are the last two coordinates
of a chart there**, into the interior of the half-space. -/
theorem exists_chart_of_surjective {g : M → ℝ × ℝ} {x : M}
    (hg : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) ∞ g x)
    (hs : Function.Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) g x)) :
    ∃ Φ : OpenPartialHomeomorph M (EuclideanHalfSpace 3), x ∈ Φ.source ∧
      ∀ y ∈ Φ.source, (Φ y).1 1 = (g y).1 ∧ (Φ y).1 2 = (g y).2 := by
  set c := chartAt (EuclideanSpace ℝ (Fin 3)) x
  set F : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ := g ∘ c.symm
  have hF : ContDiffAt ℝ ∞ F (c x) := by
    have h := (contMDiffAt_iff.1 hg).2
    simp only [modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ] at h
    exact h
  have hF' : HasStrictFDerivAt F (fderiv ℝ F (c x)) (c x) := hF.hasStrictFDerivAt (by simp)
  have hr : (fderiv ℝ F (c x)).range = ⊤ := by
    refine LinearMap.range_eq_top.2 ?_
    have h := (hg.mdifferentiableAt (by simp)).mfderiv
    rw [h] at hs
    simp only [modelWithCornersSelf_coe, range_id, fderivWithin_univ] at hs
    exact hs
  set Ψ := hF'.implicitToOpenPartialHomeomorph F _ hr
  have hk : Module.finrank ℝ (fderiv ℝ F (c x)).ker = 1 := by
    have h := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ F (c x)).toLinearMap
    have h' : Module.finrank ℝ (fderiv ℝ F (c x)).range = 2 := by rw [hr]; simp
    rw [finrank_euclideanSpace_fin] at h
    exact Nat.add_left_cancel ((h' ▸ h :) : 2 + _ = 2 + 1)
  let k : (fderiv ℝ F (c x)).ker ≃L[ℝ] ℝ := ContinuousLinearEquiv.ofFinrankEq (by simp [hk])
  let e : (ℝ × ℝ) × (fderiv ℝ F (c x)).ker ≃ₜ ℝ × ℝ × ℝ :=
    { toFun := fun p => (k p.2 + 1, p.1)
      invFun := fun q => (q.2, k.symm (q.1 - 1))
      left_inv := fun p => by simp
      right_inv := fun q => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨((c.trans Ψ).transHomeomorph (e.trans vector)).trans openHalfSpace.symm, ?_,
    fun y hy => ?_⟩
  · refine ⟨⟨mem_chart_source _ x, hF'.mem_implicitToOpenPartialHomeomorph_source hr⟩, ?_⟩
    show 0 < k (Ψ (c x)).2 + 1
    rw [hF'.implicitToOpenPartialHomeomorph_self hr]
    simp
  · have h : (openHalfSpace.symm (vector (e (Ψ (c y))))).1 = vector (e (Ψ (c y))) :=
      openHalfSpace.right_inv hy.2
    have hy' : F (c y) = g y := congrArg g (c.left_inv hy.1.1)
    show (openHalfSpace.symm (vector (e (Ψ (c y))))).1 1 = _ ∧
      (openHalfSpace.symm (vector (e (Ψ (c y))))).1 2 = _
    rw [h, ← hy']
    exact ⟨rfl, rfl⟩

end Links5.LevelGraph

end
