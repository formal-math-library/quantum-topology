/-
Holomorphic maps into open parts of a surface.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# Maps into open parts

## Main result

* `Surface.CapOff.mdifferentiableAt_of_comp_val`: a map into an open part of a surface is
  holomorphic where it is as a map into the surface.
-/

open Set Topology TopologicalSpace
open scoped Manifold

namespace Surface.CapOff

/-- A map into an open part is holomorphic where it is as a map into the surface. -/
theorem mdifferentiableAt_of_comp_val {S X : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [TopologicalSpace X] [ChartedSpace ℂ X] {U : Opens S} {f : X → U} {x : X}
    (hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (Subtype.val ∘ f) x) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x := by
  obtain ⟨hc, hd⟩ := (mdifferentiableAt_iff _ _).1 hf
  refine (mdifferentiableAt_iff _ _).2 ⟨IsInducing.subtypeVal.continuousAt_iff.2 hc, ?_⟩
  exact hd

end Surface.CapOff
