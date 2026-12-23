import Canon.Other.Proofs.Lemmas.Manifold.Surface.DiscSuperset
import Canon.Other.Proofs.Lemmas.Topology.BallExhaustion.MonotoneUnion
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Open simply connected surfaces are planes

A simply connected surface without boundary that is not compact is a plane, as each of its
compact sets lies in an embedded open disc.

## Main results

* `Canon.HasPlaneCharts.nonempty_homeomorph_complex`
-/

noncomputable section

open Set Metric Topology

namespace Canon

/-- A simply connected surface without boundary that is not compact is a plane. -/
theorem HasPlaneCharts.nonempty_homeomorph_complex {X : Type*} [TopologicalSpace X] [T2Space X]
    [SigmaCompactSpace X] [SimplyConnectedSpace X] (hX : HasPlaneCharts X)
    (hnc : ¬ CompactSpace X) : Nonempty (ℂ ≃ₜ X) := by
  refine nonempty_homeomorph_of_compact_subset_cell fun C hC => ?_
  obtain ⟨d, hd, hCd⟩ := hX.exists_isDiscMap_superset hnc hC
  let φ : ℂ → X := fun z => d (Homeomorph.unitBall z : ball (0 : ℂ) 1)
  have hφ : Continuous φ := hd.continuousOn.comp_continuous
    (continuous_subtype_val.comp Homeomorph.unitBall.continuous) fun z =>
      ball_subset_closedBall (Homeomorph.unitBall z).2
  have hinj : Function.Injective φ := fun a b h => Homeomorph.unitBall.injective (Subtype.ext
    (hd.injOn (ball_subset_closedBall (Homeomorph.unitBall a).2)
      (ball_subset_closedBall (Homeomorph.unitBall b).2) h))
  refine ⟨φ, .of_continuous_injective_isOpenMap hφ hinj fun U hU =>
    isOpen_image_of_planeCharts hasPlaneCharts_plane hX hU hφ.continuousOn hinj.injOn, ?_⟩
  intro x hx
  obtain ⟨z, hz, rfl⟩ := hCd hx
  exact ⟨Homeomorph.unitBall.symm ⟨z, hz⟩, by simp [φ]⟩

end Canon

end
