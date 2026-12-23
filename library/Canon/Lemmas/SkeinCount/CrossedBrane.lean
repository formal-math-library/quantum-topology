/-
A flat brane whose four-chain crosses the Lagrangian.
-/
import Canon.Lemmas.SkeinCount.BraneFamily
import Canon.Lemmas.SkeinCount.CrossingModel
import Canon.Lemmas.SkeinCount.FlatBrane
import Canon.Lemmas.SkeinCount.FlatCovector

/-!
# A chain that crosses the Lagrangian

With the four-space `{x₁ = y₂, x₂ = y₁}` of `ℂ³` added twice to its chain the flat brane is one
which is not radial.

## Main definition

* `SkeinsOnBranes.Flat.crossed`: the brane.
-/

open SkeinCount.Flat (Part boundary_part partOrientation)
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes.Flat

/-- **The flat brane with a four-space through `ℝ³`** added to its chain with the weight two. -/
def crossed : BraneFamily (fun _ : ℝ => symplectic) (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  { brane.toBraneFamily with
    Chain := Chain ⊕ Part
    chainTopology := inferInstance
    chainT2 := inferInstance
    chainCharts := inferInstance
    chainManifold := inferInstance
    chainOrientation := chainOrientation.sum partOrientation
    chainWeight := ⟨Sum.elim (fun _ => 1) fun _ => 2,
      (IsLocallyConstant.iff_continuous _).2 (continuous_const.sumElim continuous_const)⟩
    chainMap := fun _ => Sum.elim chainMap crossing
    contMDiff_chainMap := (contMDiff_chainMap.sumElim contMDiff_crossing).comp contMDiff_snd
    isProperMap_chainMap := isProperMap_id.prodMap
      (TopologicalFour.HalfSpaceModels.isProperMap_sumElim isProperMap_chainMap
        isProperMap_crossing)
    boundaryParam := Sum.inl ∘ boundaryParam
    contMDiff_boundaryParam := ContMDiff.inl.comp contMDiff_boundaryParam
    isBoundary := isBoundary_boundaryParam.inl_comp boundary_part _
    chainWeight_boundaryParam := fun _ => rfl
    chainMap_boundaryParam := fun _ m => chainMap_boundaryParam m
    startsAlongCovectors := fun _ => exists_covector_sum form_real form_dual crossing
    isTransverse := fun _ w hw m h => surjective_sumDeriv_track
      (f := fun _ : ℝ => Sum.elim chainMap crossing) (g := fun _ : ℝ => ⇑real)
      (((contMDiff_chainMap.sumElim contMDiff_crossing).comp contMDiff_snd).mdifferentiable
        (n := ∞) (by simp) _)
      ((real.contMDiff.comp contMDiff_snd).mdifferentiable (n := ∞) (by simp) _)
      (surjective_sumDeriv_crossed w hw m h)
    eventually_vectorField_eq_zero := fun _ b => by
      filter_upwards [isOpen_range_inl.mem_nhds ⟨boundaryParam b, rfl⟩] with _ h hw m hm
      obtain ⟨w, rfl⟩ := h
      exact absurd ⟨m, hm.symm⟩ (chainMap_notMem w fun ⟨b, hb⟩ => hw ⟨b, congrArg Sum.inl hb⟩) }

/-- The brane is transverse at all times. -/
theorem isTransverseAt_crossed (s : ℝ) : crossed.IsTransverseAt s :=
  ⟨Manifold.transverse_zeroSection fun _ => field_ne_zero, surjective_sumDeriv_crossed⟩

end SkeinsOnBranes.Flat
