/-
Isotopies supported in a subset and compactly supported isotopies.
-/
import Canon.Lemmas.SimplyConnectedFour.Position.PathDrag
import Canon.Manifold.CompactIsotopy

/-!
# Isotopies with support in a subset

* `Published3.Links.SupportedIsotopy.isSupportedIn_univ`: the isotopies supported in the whole
  manifold are the compactly supported isotopies.
* `Published3.Links.SupportedIsotopy.isSupportedIn_iff`: those supported in a subset are the
  compactly supported isotopies whose support lies in it.
-/

open scoped Manifold ContDiff

namespace Published3.Links.SupportedIsotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The isotopies supported in the whole manifold are the compactly supported isotopies. -/
theorem isSupportedIn_univ (Φ : ℝ → M ≃ₘ⟮I, I⟯ M) :
    Manifold.IsSupportedIn Set.univ Φ ↔ Manifold.IsCompactlySupportedIsotopy I Φ := by
  refine and_congr_right fun _ => and_congr ⟨fun h => Diffeomorph.ext h, fun h x => ?_⟩ ?_
  · rw [h]
    rfl
  · simp only [Set.subset_univ, true_and]

/-- **Supported isotopies.**  The isotopies supported in a subset `O` are the compactly supported
isotopies that move only points of a set whose closure lies in `O`. -/
theorem isSupportedIn_iff [T2Space M] (O : Set M) (Φ : ℝ → M ≃ₘ⟮I, I⟯ M) :
    Manifold.IsSupportedIn O Φ ↔
      Manifold.IsCompactlySupportedIsotopy I Φ ∧ closure {x | ∃ t, Φ t x ≠ x} ⊆ O := by
  have hsub : ∀ K : Set M, IsCompact K → (∀ t, ∀ x ∉ K, Φ t x = x) →
      closure {x | ∃ t, Φ t x ≠ x} ⊆ K := fun K hK h =>
    closure_minimal (fun x ⟨t, ht⟩ => by_contra fun hx => ht (h t x hx)) hK.isClosed
  rw [← isSupportedIn_univ]
  constructor
  · rintro ⟨h, h₀, K, hK, hKO, hfix⟩
    exact ⟨⟨h, h₀, K, hK, Set.subset_univ K, hfix⟩, (hsub K hK hfix).trans hKO⟩
  · rintro ⟨⟨h, h₀, K, hK, -, hfix⟩, hO⟩
    exact ⟨h, h₀, _, hK.of_isClosed_subset isClosed_closure (hsub K hK hfix), hO,
      fun t x hx => by_contra fun ht => hx (subset_closure ⟨t, ht⟩)⟩

end Published3.Links.SupportedIsotopy
