/-
A map of a compact space restricted to a set on which it is injective.
-/
import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.Separation.Hausdorff

/-!
# Restriction of a map of a compact space to a set where it is injective

A continuous map `f` of a compact space into a Hausdorff space is a closed map. If `f` is
injective on a set `U` and no point outside `U` has the same image as a point of `U`, then the
restriction of `f` to `U` is a topological embedding.
-/

open Set

namespace Topology

variable {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [T2Space Y]

/-- A continuous map of a compact space into a Hausdorff space, restricted to a set on which it
is injective and whose image is not met by the image of the complement, is a topological
embedding. -/
theorem isEmbedding_restrict_of_injOn {f : X → Y} (hf : Continuous f) {U : Set X}
    (hinj : InjOn f U) (hsep : ∀ x ∉ U, ∀ u ∈ U, f x ≠ f u) :
    IsEmbedding (fun u : U => f u) := by
  have hpre : f ⁻¹' (f '' U) = U := by
    ext x
    refine ⟨fun hx => ?_, fun hx => mem_image_of_mem f hx⟩
    obtain ⟨u, hu, hux⟩ := hx
    by_contra hxU
    exact hsep x hxU u hu hux.symm
  have hclosed : IsClosedMap ((f '' U).restrictPreimage f) := hf.isClosedMap.restrictPreimage _
  have hinj' : Function.Injective ((f '' U).restrictPreimage f) := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    rw [hpre] at hx hy
    exact Subtype.ext (hinj hx hy (congrArg Subtype.val hxy))
  have hemb : IsEmbedding ((f '' U).restrictPreimage f) :=
    (IsClosedEmbedding.of_continuous_injective_isClosedMap hf.restrictPreimage hinj'
      hclosed).isEmbedding
  have h1 : IsEmbedding (fun u : (f ⁻¹' (f '' U) : Set X) => f u) :=
    IsEmbedding.subtypeVal.comp hemb
  rwa [hpre] at h1

end Topology
