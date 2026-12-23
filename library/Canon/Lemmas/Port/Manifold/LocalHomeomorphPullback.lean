import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# The manifold structure pulled back along a local homeomorphism

The source of a local homeomorphism into a manifold has a manifold structure for which the map is
a local diffeomorphism.

## Main results

* `IsLocalHomeomorph.exists_isManifold_pullback`
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace IsLocalHomeomorph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X Y : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] [TopologicalSpace Y] {f : Y → X}

/-- A local homeomorphism into a manifold is a local diffeomorphism for some manifold structure on
its source. -/
theorem exists_isManifold_pullback' (hf : IsLocalHomeomorph f) :
    ∃ (_ : ChartedSpace H Y) (_ : IsManifold I ∞ Y), IsLocalDiffeomorph I I ∞ f := by
  let c : Y → OpenPartialHomeomorph Y H := fun y =>
    (hf.localInverseAt y).symm.trans (chartAt H (f y))
  have hc : ∀ y z, c y z = chartAt H (f y) (f z) := fun y z => by simp [c]
  have hsrc : ∀ y z, z ∈ (c y).source →
      z ∈ (hf.localInverseAt y).target ∧ f z ∈ (chartAt H (f y)).source := fun y z hz =>
    ⟨hz.1, by simpa using hz.2⟩
  have hsymm : ∀ y w, w ∈ (c y).target → f ((c y).symm w) = (chartAt H (f y)).symm w := by
    intro y w hw
    exact hf.apply_localInverseAt_of_mem hw.2
  let cs : ChartedSpace H Y :=
    { atlas := range c
      chartAt := c
      mem_chart_source := fun y => ⟨hf.self_mem_localInverseAt_target, by simp⟩
      chart_mem_atlas := fun y => mem_range_self y }
  have hI : IsManifold I ∞ Y := by
    refine isManifold_of_contDiffOn _ _ _ ?_
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    have hT := (contDiffGroupoid ∞ I).compatible (chart_mem_atlas H (f a)) (chart_mem_atlas H (f b))
    refine (hT.1.mono ?_).congr ?_
    · rintro z ⟨⟨hz, hzb⟩, hzr⟩
      refine ⟨⟨hz.1, ?_⟩, hzr⟩
      show (chartAt H (f a)).symm (I.symm z) ∈ (chartAt H (f b)).source
      rw [← hsymm a _ hz]
      exact (hsrc b _ hzb).2
    · rintro z ⟨⟨hz, -⟩, -⟩
      show I (c b ((c a).symm (I.symm z))) = I (chartAt H (f b) ((chartAt H (f a)).symm (I.symm z)))
      rw [hc, hsymm a _ hz]
  refine ⟨cs, hI, fun y => ?_⟩

  refine ⟨{ toPartialEquiv := ((c y).trans (chartAt H (f y)).symm).toPartialEquiv
            open_source := ((c y).trans (chartAt H (f y)).symm).open_source
            open_target := ((c y).trans (chartAt H (f y)).symm).open_target
            contMDiffOn_toFun := ?_
            contMDiffOn_invFun := ?_ }, ?_, ?_⟩
  · exact (contMDiffOn_chart_symm.comp (contMDiffOn_chart (x := y) |>.mono inter_subset_left)
      fun z hz => hz.2)
  · exact ((contMDiffOn_chart_symm (x := y)).comp
      ((contMDiffOn_chart (x := f y)).mono inter_subset_left) fun z hz => hz.2)
  · exact ⟨mem_chart_source H y, by
      show c y y ∈ (chartAt H (f y)).target
      rw [hc]
      exact (chartAt H (f y)).map_source (mem_chart_source H (f y))⟩
  · intro z hz
    show f z = (chartAt H (f y)).symm (c y z)
    rw [hc, (chartAt H (f y)).left_inv (hsrc y z hz.1).2]

end IsLocalHomeomorph
