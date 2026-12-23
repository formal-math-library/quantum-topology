/-
Collapsing an indexed null family of closed sets of a compact metric space.
-/
import Canon.Lemmas.TopologicalFour.Decomposition.Quotient

/-!
# Collapsing an indexed null family

* `TopologicalFour.Skyscraper.exists_collapse`: the quotient of a compact metric space by an
  indexed null family of pairwise disjoint closed sets.
-/

open Metric Set Function

namespace TopologicalFour.Skyscraper

universe u

variable {D : Type u} [MetricSpace D] [CompactSpace D] {ι : Type*}

/-- Collapsing the members of a null family of pairwise disjoint closed sets to points gives a
compact metric space. -/
theorem exists_collapse {G : ι → Set D} (hc : ∀ i, IsClosed (G i))
    (hd : Pairwise (Disjoint on G)) (hn : ∀ δ > 0, {i | δ < diam (G i)}.Finite) :
    ∃ (Q : Type u) (_ : MetricSpace Q) (π : D → Q), CompactSpace Q ∧ Continuous π ∧
      Surjective π ∧ ∀ a b, π a = π b ↔ a = b ∨ ∃ i, a ∈ G i ∧ b ∈ G i := by
  have hdisj : (range G).Pairwise Disjoint := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
    exact hd (ne_of_apply_ne G h)
  obtain ⟨Q, m, hQ, π, hπ, hπs, hπG, -, -⟩ :=
    exists_metric_quotient_of_null (forall_mem_range.2 fun i => (hc i).isCompact) hdisj
      fun δ hδ => ((hn δ hδ).image G).subset (by
        rintro _ ⟨⟨i, rfl⟩, hi⟩
        exact ⟨i, hi, rfl⟩)
  exact ⟨Q, m, π, hQ, hπ, hπs, fun a b => by simp [hπG]⟩

end TopologicalFour.Skyscraper
