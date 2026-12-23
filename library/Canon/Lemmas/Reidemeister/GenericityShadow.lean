/-
The vertical projection of three-space as a projection for the genericity of slides.
-/
import Canon.Lemmas.Reidemeister.Genericity
import Canon.Lemmas.Reidemeister.RegularStability

/-!
# The vertical projection is surjective

The projection `Reidemeister.shadowL` onto the plane of the first two coordinates may be used in
`Reidemeister.niceChain_within_of_slideChain`, the genericity of slides.
-/

namespace Reidemeister

/-- The vertical projection of three-space onto the plane is surjective. -/
theorem surjective_shadowL : Function.Surjective shadowL := by
  intro z
  refine ⟨!₂[z 0, z 1, 0], plane_ext ?_ ?_⟩
  · rw [shadowL_apply_zero]; rfl
  · rw [shadowL_apply_one]; rfl

end Reidemeister
