/-
The diffeomorphisms of spin surfaces that have a mapping cylinder.
-/
import Canon.Lemmas.Bordism.SpinP1.MappingCylinder

/-!
# Diffeomorphisms with a spin mapping cylinder

A diffeomorphism of extended spin surfaces has a mapping cylinder exactly when it carries the one
spin structure to the other.

## Main result

* `BordismB.ExtendedSpinBordism.exists_isMappingCylinder_iff`
-/

open scoped Manifold ContDiff
open Manifold Set

namespace BordismB.ExtendedSpinBordism

/-- **Mapping cylinders of spin diffeomorphisms.**  A diffeomorphism has a mapping cylinder exactly
when the spin structure of its target pulls back to that of its source. -/
theorem exists_isMappingCylinder_iff {S T : ExtendedSpinSurface}
    (f : S.toExtendedSurface.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.toExtendedSurface.surface.carrier)
    (hf : S.toExtendedSurface.surface.orientation.Preserves
      T.toExtendedSurface.surface.orientation f) :
    (∃ W : ExtendedSpinBordism S T, W.IsMappingCylinder f hf) ↔
      S.spin.IsPullback f T.spin univ := by
  refine ⟨fun ⟨_, q, h₀, _, hq, _⟩ => ?_, exists_isMappingCylinder_of_isPullback f hf⟩
  have hc : ContMDiff (𝓡 2) (𝓡 2) 1 f := f.contMDiff.of_le (by simp)
  suffices S.spin = .comap hf hc T.spin from this ▸ RigidSpinStructure.isPullback_comap hf hc _
  refine RigidSpinStructure.transport_injective (PathTransport.ext' fun γ => ?_)
  obtain ⟨_, _, δ, hδ, h⟩ := h₀ _ _ γ
  exact (h.symm.trans (q.transport.toFun_congr δ _ fun t =>
    ((isEndFrame_relabelIn_iff hf hc).1 (hδ t)).eq (isEndFrame_cylinderFrame_zero _))).trans
      (hq.toFun_cylinderFrame (γ.map (OrientedFrameBundle.push hf hc).continuous) (Path.refl _))

end BordismB.ExtendedSpinBordism
