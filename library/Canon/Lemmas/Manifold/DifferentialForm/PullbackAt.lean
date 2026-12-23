/-
Exterior derivatives of pulled-back forms at a single point of smoothness of the map.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Pullback

/-!
# Pull-back of forms when the map is smooth at a given point

In `Manifold.extDeriv_pullback_apply` the map has to be smooth on a whole neighbourhood of the
point considered. Here it is enough that the map be smooth at that point.

## Main result

* `Manifold.extDeriv_pullback_apply_of_contMDiffAt`: pulling back and then differentiating gives
  the same value there as differentiating and then pulling back.
-/

open Set
open scoped ContDiff Topology

noncomputable section

namespace Manifold

-- The source manifold `P`, modelled on `X` through `J`.
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {A : Type*} [TopologicalSpace A]
  {J : ModelWithCorners ℝ X A} {P : Type*} [TopologicalSpace P] [ChartedSpace A P]
  [IsManifold J ∞ P]

-- The target manifold `Q`, modelled on `Y` through `K`.
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {B : Type*} [TopologicalSpace B]
  {K : ModelWithCorners ℝ Y B} {Q : Type*} [TopologicalSpace Q] [ChartedSpace B Q]
  [IsManifold K ∞ Q]

-- The space of values, the degree, the map and the point.
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {m : ℕ} {g : P → Q} {a : P}

/-- At a point where the map is smooth, **the exterior derivative of the pull-back is the pull-back
of the exterior derivative**. -/
theorem extDeriv_pullback_apply_of_contMDiffAt
    (smooth : ContMDiffAt J K ∞ g a) {θ : (q : Q) → TangentSpace K q [⋀^Fin m]→L[ℝ] W}
    (diff : DifferentiableWithinAt ℝ
      (formInChartB K (g a) θ) (range K) (extChartAt K (g a) (g a))) :
    extDeriv J (pullback J K g θ) a =
      pullback J K g (extDeriv K θ) a := by
  haveI srcC1 : IsManifold J 1 P := IsManifold.of_le (n := ∞) (by simp)
  haveI tgtC1 : IsManifold K 1 Q := IsManifold.of_le (n := ∞) (by simp)
  -- The map is `C¹` at `a`, hence at all points close to `a`, hence differentiable at them.
  have once : ContMDiffAt J K 1 g a := smooth.of_le (by simp)
  have onceNear := (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).1 once
  have diffNear : ∀ᶠ q in 𝓝 a, MDifferentiableAt J K g q :=
    onceNear.mono fun _ h => h.mdifferentiableAt (by simp)
  -- In charts, the image of `a` is the point that represents `g a`.
  have inRange : extChartAt J a a ∈ range J := ⟨chartAt A a a, rfl⟩
  have image_eq : writtenInExtChartAt J K a g (extChartAt J a a) =
      extChartAt K (g a) (g a) := by
    change extChartAt K (g a) (g ((extChartAt J a).symm (extChartAt J a a))) = _
    rw [extChartAt_to_inv]
  have diff' : DifferentiableWithinAt ℝ (formInChartB K (g a) θ)
      (range K) (writtenInExtChartAt J K a g (extChartAt J a a)) := by
    rwa [image_eq]
  obtain ⟨_, smoothChart⟩ := contMDiffAt_iff.1 smooth
  -- Apply the result for normed spaces to the map in charts.
  have flat := extDerivWithin_pullback (r := ∞) diff' smoothChart
    (by
      rw [minSmoothness_of_isRCLikeNormedField]
      refine ENat.LEInfty.out)
    J.uniqueDiffOn (J.range_subset_closure_interior inRange) inRange
    (fun _ _ => mem_range_self _)
  change
    extDerivWithin (formInChartB J a (pullback J K g θ))
        (range J) (extChartAt J a a) =
      (extDeriv K θ (g a)).compContinuousLinearMap
        (mfderiv J K g a)
  rw [(formInChart_pullback_eventuallyEq diffNear θ).extDerivWithin_eq_of_mem inRange,
    flat, image_eq, diffNear.self_of_nhds.mfderiv]
  rfl

end Manifold
