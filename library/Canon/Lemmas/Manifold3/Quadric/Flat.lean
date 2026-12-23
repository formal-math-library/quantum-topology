/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold3.Quadric.Basic
import Canon.Manifold.Orientation.Euclidean
import Canon.Lemmas.Manifold.OrientationPreserves

/-!
# The quadric is immersed in four-space

The chart map of the quadric, followed by the inclusion of the half-space in `ℝ⁴`, is a smooth
map `flat : Space → ℝ⁴` whose differential is the identity of the model vector space at every
point; it carries the orientation of the quadric to the standard orientation of `ℝ⁴`.

## Main results

* `Manifold3.Quadric.contMDiff_flat`: the map is smooth.
* `Manifold3.Quadric.mfderiv_flat`: its differential is the identity.
* `Manifold3.Quadric.preserves_flat`: it preserves orientation.
-/

open Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold3

namespace Quadric

/-- The immersion of the quadric in `ℝ⁴`: the chart map followed by the inclusion of the
half-space. -/
def flat (x : Space) : EuclideanSpace ℝ (Fin 4) :=
  (chartMap x).val

/-- The immersion of the quadric in `ℝ⁴` is smooth. -/
theorem contMDiff_flat : ContMDiff (𝓡∂ 4) (𝓡 4) ∞ flat :=
  (ModelWithCorners.contMDiff (I := 𝓡∂ 4) (n := ∞)).comp (Manifold.contMDiff_of_atlas_eq atlas_eq ∞)

/-- The differential of the inclusion of the half-space in `ℝ⁴` is the identity. -/
theorem mfderiv_halfSpace_val (y : EuclideanHalfSpace 4) :
    mfderiv (𝓡∂ 4) (𝓡 4) (fun z : EuclideanHalfSpace 4 => z.val) y =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4)) := by
  have hd : MDifferentiableAt (𝓡∂ 4) (𝓡 4) (fun z : EuclideanHalfSpace 4 => z.val) y :=
    ((ModelWithCorners.contMDiff (I := 𝓡∂ 4) (n := 1)) y).mdifferentiableAt one_ne_zero
  refine hd.mfderiv.trans ?_
  have heq : Set.EqOn (writtenInExtChartAt (𝓡∂ 4) (𝓡 4) y fun z : EuclideanHalfSpace 4 => z.val)
      id (Set.range (𝓡∂ 4)) := by
    rintro _ ⟨z, rfl⟩
    simp [writtenInExtChartAt, chartAt_self_eq]
    exact congrArg Subtype.val ((𝓡∂ 4).left_inv z)
  have hy : extChartAt (𝓡∂ 4) y y ∈ Set.range (𝓡∂ 4) := by
    simp [chartAt_self_eq]
  exact (fderivWithin_congr heq (heq hy)).trans (fderivWithin_id ((𝓡∂ 4).uniqueDiffOn _ hy))

/-- The differential of the immersion of the quadric in `ℝ⁴` is the identity of the model
vector space. -/
theorem mfderiv_flat (x : Space) :
    mfderiv (𝓡∂ 4) (𝓡 4) flat x = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4)) := by
  have h1 : MDifferentiableAt (𝓡∂ 4) (𝓡∂ 4) chartMap x :=
    ((Manifold.contMDiff_of_atlas_eq (I := 𝓡∂ 4) atlas_eq 1) x).mdifferentiableAt one_ne_zero
  have h2 : MDifferentiableAt (𝓡∂ 4) (𝓡 4) (fun z : EuclideanHalfSpace 4 => z.val)
      (chartMap x) :=
    ((ModelWithCorners.contMDiff (I := 𝓡∂ 4) (n := 1)) (chartMap x)).mdifferentiableAt one_ne_zero
  have h3 := mfderiv_comp x h2 h1
  rw [mfderiv_halfSpace_val, Manifold.mfderiv_of_atlas_eq atlas_eq] at h3
  exact h3

/-- The immersion of the quadric in `ℝ⁴` preserves orientation. -/
theorem preserves_flat :
    Space.orientation.Preserves (Manifold.Orientation.euclidean 4) flat := by
  intro x
  refine ⟨(LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 4)) :
    TangentSpace (𝓡∂ 4) x ≃ₗ[ℝ] TangentSpace (𝓡 4) (flat x)), fun v => ?_, ?_⟩
  · rw [mfderiv_flat]
    rfl
  · refine (Manifold.Orientation.reindex_finCongr_self _ _).trans ?_
    exact DFunLike.congr_fun
      (_root_.Orientation.map_refl (R := ℝ) (M := EuclideanSpace ℝ (Fin 4))
        (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4))))) _

end Quadric

end Manifold3
