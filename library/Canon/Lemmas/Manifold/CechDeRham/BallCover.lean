/-
The Lebesgue number of an open cover of a compact manifold in the distance of a surrounding space.
-/
import Canon.Lemmas.Manifold.CechDeRham.Retract

/-!
# The Lebesgue number of an open cover

A compact manifold is embedded in a Euclidean space as a retract of a neighbourhood.  For an open
cover there is a radius such that the part of the manifold in every ball of this radius round one of
its points lies in a set of the cover.

## Main results

* `CechDeRham.Retract.exists_ball_subset`.
-/

open Metric Set
open scoped Manifold

namespace CechDeRham.Retract

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [CompactSpace M]

/-- **The Lebesgue number of an open cover, in the ambient distance.** -/
theorem exists_ball_subset (R : Retract n M) {W : M → Set M} (hW : ∀ x, IsOpen (W x) ∧ x ∈ W x) :
    ∃ δ, 0 < δ ∧ ∀ p, ∃ z, R.emb ⁻¹' ball (R.emb p) δ ⊆ W z := by
  have hc : ∀ z, IsOpen (R.emb '' (W z)ᶜ)ᶜ := fun z =>
    (((hW z).1.isClosed_compl.isCompact).image R.smooth_emb.continuous).isClosed.isOpen_compl
  obtain ⟨δ, hδ, h⟩ := lebesgue_number_lemma_of_metric
    (isCompact_range R.smooth_emb.continuous) hc (by
      rintro _ ⟨x, rfl⟩
      refine mem_iUnion.2 ⟨x, ?_⟩
      rintro ⟨y, hy, hxy⟩
      exact hy (R.injective hxy ▸ (hW x).2))
  refine ⟨δ, hδ, fun p => ?_⟩
  obtain ⟨z, hz⟩ := h (R.emb p) (mem_range_self p)
  exact ⟨z, fun y hy => of_not_not fun hy' => hz hy ⟨y, hy', rfl⟩⟩

end CechDeRham.Retract
