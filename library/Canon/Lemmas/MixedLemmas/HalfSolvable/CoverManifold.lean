/-
Connected covering spaces of compact topological manifolds with boundary.
-/
import Canon.Lemmas.Covering.FiniteCoveringManifold
import Canon.Lemmas.Covering.SigmaCompact
import Canon.Lemmas.Manifold3.MoebiusInessential
import Canon.TopManifold.Orientation

/-!
# Connected covering spaces of compact manifolds

A connected covering space of a compact topological manifold with boundary is a topological
manifold, with any number of sheets, and its interior lies over the interior.

## Main results

* `MixedLemmas.HalfSolvable.manifoldInterior_eq_preimage`: the interior.
* `MixedLemmas.HalfSolvable.isTopologicalManifold_of_isCoveringMap`: the manifold.
-/

open Set Topology Filter TopManifold

namespace MixedLemmas.HalfSolvable

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {n : ℕ}

/-- The interior of the space of a local homeomorphism lies over the interior. -/
theorem manifoldInterior_eq_preimage {p : E → X} (hp : IsLocalHomeomorph p) :
    manifoldInterior n E = p ⁻¹' manifoldInterior n X :=
  Set.ext fun e =>
    ⟨fun h _ he => h ((mem_boundary_iff_of_isLocalHomeomorph hp e).1 he),
      fun h _ he => h ((mem_boundary_iff_of_isLocalHomeomorph hp e).2 he)⟩

/-- **A connected covering space of a compact manifold is a manifold.** -/
theorem isTopologicalManifold_of_isCoveringMap [NeZero n] [CompactSpace X] [PreconnectedSpace E]
    (hX : IsTopologicalManifold n X) {p : E → X} (hp : IsCoveringMap p) :
    IsTopologicalManifold n E := by
  have := hX.t2Space
  have := hp.sigmaCompactSpace
  have : T2Space E := hp.t2Space
  have : SecondCountableTopology (EuclideanHalfSpace n) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin n) // 0 ≤ x 0})
  have h : ∀ e, ∃ Φ : OpenPartialHomeomorph E (EuclideanHalfSpace n), e ∈ Φ.source := fun e => by
    obtain ⟨g, he, hg⟩ := hp.isLocalHomeomorph e
    obtain ⟨Φ, hΦ⟩ := hX.exists_halfSpace_chart (p e)
    exact ⟨g.trans Φ, he, show g e ∈ Φ.source by rwa [← hg]⟩
  choose Φ hΦ using h
  obtain ⟨s, hs, hsE⟩ := countable_cover_nhds_of_sigmaCompact fun e =>
    (Φ e).open_source.mem_nhds (hΦ e)
  have := hs.to_subtype
  have : ∀ e : s, SecondCountableTopology (Φ e).source := fun e =>
    (Φ e).toHomeomorphSourceTarget.secondCountableTopology
  have : SecondCountableTopology E :=
    TopologicalSpace.secondCountableTopology_of_countable_cover (U := fun e : s => (Φ e).source)
      (fun e => (Φ e).open_source) (by rw [← hsE, biUnion_eq_iUnion])
  exact isTopologicalManifold_of_forall_exists_chart fun e => ⟨Φ e, hΦ e⟩

end MixedLemmas.HalfSolvable
