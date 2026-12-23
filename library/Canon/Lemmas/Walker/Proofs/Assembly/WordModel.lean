/-
The corrected count of a Heegaard splitting in terms of the words of its markings.
-/
import Canon.Bridge.Proofs.Casson.Heegaard.MarkingGenerators
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.Walker.Assembly.HasWords
import Canon.Lemmas.Walker.Assembly.SurfaceGenerates
import Canon.Lemmas.Walker.Assembly.WordValue

/-!
# The corrected count in terms of words

The corrected count of a Heegaard splitting is computed from the words of a marking: it is the
corrected intersection number of the two families of words, divided by the order of the first
homology group.

## Main results

* `ComparisonTheorems.Walker.isCorrectedCount_iff`
-/

open scoped Manifold ContDiff

namespace ComparisonTheorems.Walker

/-- The map of fundamental groups of a composite of two inclusions. -/
theorem inclusionHom_inclusionHom {X : Type*} [TopologicalSpace X] {A B C : Set X} (h : A ⊆ B)
    (h' : B ⊆ C) {x : X} (hx : x ∈ A) (q : FundamentalGroup ↥A ⟨x, hx⟩) :
    inclusionHom h' (h hx) (inclusionHom h hx q) = inclusionHom (h.trans h') hx q :=
  (FundamentalGroup.map_comp_apply ⟨Set.inclusion h', continuous_inclusion h'⟩
    ⟨Set.inclusion h, continuous_inclusion h⟩ _ _).symm

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {g : ℕ} {W₁ W₂ : Set M}

/-- **The corrected count in terms of words.** -/
theorem isCorrectedCount_iff (o : Manifold.Orientation (𝓡 3) M)
    (hs : Manifold3.IsHeegaardSplitting g W₁ W₂) (v : ℝ) :
    IsCorrectedCount o hs v ↔
      ∃ W : WordPair g, HasWords o W₁ W₂ W.u W.v ∧
        W.IsValue (Manifold3.firstHomologyOrder M * v) := by
  constructor
  · rintro ⟨x₀, hx₀, ψ, hψ, ℓ, c, x₁, x₂, Φ, hm, hΦ, h⟩
    have hp := Bridge.isStandardGenerators_of_isMarking hs hm
    obtain ⟨W, hu, hv⟩ := exists_wordPair hp (surjective_map_inter_left hs ⟨x₀, hx₀⟩)
      (surjective_map_inter_right hs ⟨x₀, hx₀⟩) x₁ x₂
    have := hs.hasTraceCharts_fst hx₀.1
    have := hs.hasTraceCharts_snd hx₀.2
    have := hs.hasTraceCharts_inter hx₀
    exact ⟨W, ⟨x₀, hx₀, ψ, hψ, ℓ, c, x₁, x₂, hm,
      fun k => (congrArg x₁.repr (inclusionHom_inclusionHom _ _ hψ _).symm).trans (hu k),
      fun k => (congrArg x₂.repr (inclusionHom_inclusionHom _ _ hψ _).symm).trans (hv k)⟩,
      (WordPair.isValue_iff hp hu hv).2 ⟨Φ, hΦ, h⟩⟩
  · rintro ⟨W, ⟨x₀, hx₀, ψ, hψ, ℓ, c, x₁, x₂, hm, hu, hv⟩, h⟩
    have hp := Bridge.isStandardGenerators_of_isMarking hs hm
    have := hs.hasTraceCharts_fst hx₀.1
    have := hs.hasTraceCharts_snd hx₀.2
    have := hs.hasTraceCharts_inter hx₀
    obtain ⟨Φ, hΦ, h⟩ := (WordPair.isValue_iff hp (j₁ := inclusionHom Set.inter_subset_left hx₀)
      (j₂ := inclusionHom Set.inter_subset_right hx₀)
      (fun k => (congrArg x₁.repr (inclusionHom_inclusionHom _ _ hψ _)).trans (hu k))
      fun k => (congrArg x₂.repr (inclusionHom_inclusionHom _ _ hψ _)).trans (hv k)).1 h
    exact ⟨x₀, hx₀, ψ, hψ, ℓ, c, x₁, x₂, Φ, hm, hΦ, h⟩

end ComparisonTheorems.Walker
