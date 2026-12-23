/-
Continuous families of piecewise-linear homeomorphisms with finitely many linear parts.
-/
import Canon.Lemmas.StatementNotions.ContinuousFamilies.BoundedFamilies
import Canon.Lemmas.StatementNotions.ContinuousFamilies.CompactSets
import Canon.Lemmas.StatementNotions.ContinuousFamilies.FineFamilies

/-!
# Maps to the fine space of homeomorphisms

The piecewise-linear homeomorphisms of a manifold that fix its boundary carry the finest topology
for which piecewise-linear families are continuous.  A family of them with compact parameters is
continuous for this topology if and only if it is continuous for the compact-open topology, its
members are affine on boundedly many pieces, and all these affine maps together have only finitely
many linear parts.  So the homeomorphisms of an interval with one break, which moves, do not form a
continuous family: their slopes change.

## Main results

* `PLBlob.FineHomeoSpace.exists_isCompact_subset`: the homeomorphisms with given linear parts and
  boundedly many pieces lie in a compact set.
* `PLBlob.FineHomeoSpace.continuous_iff`: the continuous families with compact parameters.
-/

open PiecewiseLinear Set Topology

namespace PLBlob.FineHomeoSpace

variable {k r : ℕ} {X : Manifold (k + 1)} (A : CubeAtlas X (Fin r))

/-- The homeomorphisms with given linear parts and boundedly many pieces lie in a compact set. -/
theorem exists_isCompact_subset
    (Λ : Finset ((Fin (k + 1) → ℝ) →ₗ[ℝ] (Fin X.ambientDim → ℝ))) (n : ℕ) :
    ∃ K : Set (FineHomeoSpace X), IsCompact K ∧
      toHomeoSpace X ⁻¹' HomeoSpace.withPieces A Λ n ⊆ K := by
  obtain ⟨m, P, f, hP, hP', hf, h⟩ := exists_family_of_bounded A Λ n
  have := isCompact_iff_compactSpace.1 hP
  exact ⟨range f, isCompact_range (continuous_of_isPLFamily (f := f) hP hP' hf), h⟩

/-- **Continuous families of homeomorphisms.**  A family with compact parameters is continuous for
the finest topology if and only if it is continuous for the compact-open topology and its members
are made of boundedly many affine pieces whose linear parts belong to one finite set. -/
theorem continuous_iff {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {f : T → FineHomeoSpace X} : Continuous f ↔ Continuous (fun t => toHomeoSpace X (f t)) ∧
      ∃ Λ n, ∀ t, toHomeoSpace X (f t) ∈ HomeoSpace.withPieces A Λ n := by
  refine ⟨fun h => ⟨(toHomeoSpace X).continuous.comp h, ?_⟩, fun ⟨h, Λ, n, hf⟩ => ?_⟩
  · obtain ⟨Λ, n, hK⟩ := exists_subset_withPieces A (isCompact_range h)
    exact ⟨Λ, n, fun t => hK ⟨t, rfl⟩⟩
  · obtain ⟨K, hK, hKA⟩ := exists_isCompact_subset A Λ n
    have h' : Continuous fun t => (⟨f t, hKA (hf t)⟩ : K) :=
      (isClosedEmbedding_domRestrict hK).isInducing.continuous_iff.2 h
    exact continuous_subtype_val.comp h'

end PLBlob.FineHomeoSpace
