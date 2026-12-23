/-
The minimal matching of a snake graph by the edges that it avoids.
-/
import Canon.Lemmas.MarkedSurface.SnakeGraph.Matchings

/-!
# The minimal matching by the edges that it avoids

Of the two perfect matchings of a snake graph that consist of boundary edges, the minimal one is
the one without the two edges of the first tile that follow its diagonal counterclockwise.

## Main results

* `MarkedSurface.CrossingPath.isMinimalMatching_iff_forall_ne`: the edges that it avoids.
-/

open Cluster.Snake

noncomputable section

namespace MarkedSurface.CrossingPath

variable {F ι E : Type*} {side : F → Fin 3 → ι ⊕ E} {d : ℕ} (c : CrossingPath side d)

/-- **The minimal matching is the perfect matching of boundary edges that avoids the two edges
which follow the diagonal of the first tile counterclockwise.** -/
theorem isMinimalMatching_iff_forall_ne (hd : 0 < d) {P : Finset c.SnakeEdge} :
    c.IsMinimalMatching P ↔ c.IsPerfectMatching P ∧
      (∀ e ∈ P, ∀ j : Fin d, (e.1.1 : ℕ) + 1 = j → e.1.2 ≠ c.sharedOut e.1.1 j) ∧
        ∀ e ∈ P, (e.1.1 : ℕ) = 0 → e.1.2 ≠ 0 ∧ e.1.2 ≠ 2 := by
  refine and_congr_right fun hP => and_congr_right fun _ => ?_
  have h1 := ((c.isPerfectMatching_iff P).1 hP).first hd
  refine ⟨fun h e he h0 => ⟨fun h2 => h1.1 ⟨e, he, h0, h2⟩ h, fun h2 => ?_⟩, fun h => ?_⟩
  · obtain ⟨e', he', h0', h2'⟩ := h
    have h3 : e.1.1 = e'.1.1 := Fin.ext (h0.trans h0'.symm)
    have h4 := (hP (Quot.mk _ (e.1.1, 2))).unique (y₁ := e) (y₂ := e')
      ⟨he, Sym2.mem_iff.2 (.inl (by rw [← h2]))⟩ ⟨he', Sym2.mem_iff.2 (.inr (by rw [h2', h3]; rfl))⟩
    rw [h4, h2'] at h2
    exact absurd h2 (by decide)
  · exact not_not.1 fun h2 => by
      obtain ⟨e, he, h0, h3⟩ := h1.2 h2
      exact (h e he h0).1 h3

end MarkedSurface.CrossingPath

end
