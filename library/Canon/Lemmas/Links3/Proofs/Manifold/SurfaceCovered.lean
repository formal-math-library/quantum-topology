import Canon.Lemmas.DiscEmbedding.Good.SurfaceCovered
import Canon.Published3.Manifold.SmoothlyRectifiable

/-!
# Sets covered by surfaces

The proof of the disc embedding theorem calls a subset of a manifold covered by surfaces if it lies
in countably many smooth images of open subsets of the complex plane.  These are the subsets that
are countably `2`-rectifiable by smooth maps.

## Main results

* `Published3.Links.SurfaceCovered.isSurfaceCovered_iff`
-/

open Set
open scoped Manifold ContDiff

namespace Published3.Links.SurfaceCovered

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (J : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **Sets covered by surfaces** are the countably `2`-rectifiable ones. -/
theorem isSurfaceCovered_iff (T : Set M) :
    DiscEmbedding.IsSurfaceCovered J T ↔ IsSmoothlyRectifiable J 2 T := by
  let e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ :=
    Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv
  constructor
  · rintro ⟨S, hS, hp, hT⟩
    have := hS.to_subtype
    let σ := equivShrink.{0} S
    refine ⟨Shrink.{0} S, σ.symm.injective.countable, fun i => e ⁻¹' (σ.symm i).1.2,
      fun i => (σ.symm i).1.1 ∘ e, fun i => ?_, fun x hx => ?_⟩
    · have h := hp _ (σ.symm i).2
      exact ⟨h.1.preimage e.continuous, h.2.comp e.contDiff.contMDiff.contMDiffOn fun _ hx => hx⟩
    · obtain ⟨p, hpS, z, hz, rfl⟩ := mem_iUnion₂.1 (hT hx)
      refine mem_iUnion.2 ⟨σ ⟨p, hpS⟩, e.symm z, ?_, ?_⟩ <;> simp [hz]
  · rintro ⟨ι, _, U, f, hf, hT⟩
    refine ⟨range fun i => (f i ∘ e.symm, e.symm ⁻¹' U i), countable_range _, ?_, fun x hx => ?_⟩
    · rintro _ ⟨i, rfl⟩
      exact ⟨(hf i).1.preimage e.symm.continuous,
        (hf i).2.comp e.symm.contDiff.contMDiff.contMDiffOn fun _ hx => hx⟩
    · obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 (hT hx)
      refine mem_iUnion₂.2 ⟨_, mem_range_self i, e z, ?_, ?_⟩ <;> simp [hz]

end Published3.Links.SurfaceCovered
