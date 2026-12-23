import Canon.Other.Proofs.Manifold.SingularChain
import Mathlib.Topology.Maps.Basic

/-!
# The trace of a complement on a subspace

For subsets `B` and `D` of a space, the inclusion of `B` minus `D`, as a subspace of `B`, into the
complement of `D`: for a slice disc, of the knot complement into the complement of the disc.
-/

noncomputable section

open Set Topology

namespace Canon

variable {X : Type} [TopologicalSpace X]

/-- The inclusion of `B` minus `D`, as a subspace of `B`, into the complement of `D`. -/
def traceInclusion (B D : Set X) : C(↥(Subtype.val ⁻¹' D : Set B)ᶜ, ↥Dᶜ) :=
  ⟨fun y ↦ ⟨y.1.1, y.2⟩, by fun_prop⟩

variable (B D : Set X)

lemma isEmbedding_traceInclusion : IsEmbedding (traceInclusion B D) := by
  refine IsEmbedding.of_comp (traceInclusion B D).continuous continuous_subtype_val ?_
  exact (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal :
    IsEmbedding fun y : ↥(Subtype.val ⁻¹' D : Set B)ᶜ ↦ y.1.1)

lemma range_traceInclusion : range (traceInclusion B D) = Subtype.val ⁻¹' B := by
  ext y
  exact ⟨by rintro ⟨z, rfl⟩; exact z.1.2, fun hy ↦ ⟨⟨⟨y.1, hy⟩, y.2⟩, rfl⟩⟩

end Canon
