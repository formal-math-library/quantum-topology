/-
The tetrahedral graph with six given labels.
-/
import Canon.RelativeModular.Spherical.ModifiedSixJ

/-!
# The tetrahedral graph with six labels

The published 6j-symbol belongs to a tetrahedral graph with six labels.  Its figure fixes the labels
and the directions of the edges at each of the four vertices.

## Main results

* `CategoryTheory.PivotalCategoryB.TetrahedralLabelling.existsUnique_sixLabels`: the labelling with
  six given labels.
-/

namespace CategoryTheory.PivotalCategoryB.TetrahedralLabelling

/-- **The graph `Γ(i, j, k, l, m, n)`.**  For six labels there is exactly one labelled tetrahedron
with the ends `(i, j, k*)`, `(k, l, m*)`, `(n, l*, j*)` and `(m, n*, i*)` at its four vertices, each
triple in its cyclic order.  A star, here `false`, marks an edge that points away from the
vertex. -/
theorem existsUnique_sixLabels {C : Type*} (i j k l m n : C) : ∃! L : TetrahedralLabelling C,
    L.ends (frame 3 * turn * turn) = [(i, true), (j, true), (k, false)] ∧
      L.ends (frame 1 * turn) = [(k, true), (l, true), (m, false)] ∧
      L.ends (frame 0 * turn * turn) = [(n, true), (l, false), (j, false)] ∧
      L.ends (frame 2 * turn * turn) = [(m, true), (n, false), (i, false)] := by
  let f : Fin 4 → Fin 4 → C × Bool :=
    ![![(i, true), (l, false), (n, true), (j, false)],
      ![(l, true), (i, true), (m, false), (k, true)],
      ![(n, false), (m, true), (i, true), (i, false)],
      ![(j, true), (k, false), (i, true), (i, true)]]
  refine ⟨⟨fun a b _ => f a b, fun a b h => ?_⟩, ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  · fin_cases a <;> fin_cases b <;> first | exact absurd rfl h | rfl
  · rintro ⟨g, hg⟩ ⟨h3, h1, h0, h2⟩
    change [g 3 2 _, g 3 0 _, g 3 1 _] = _ at h3
    change [g 1 3 _, g 1 0 _, g 1 2 _] = _ at h1
    change [g 0 2 _, g 0 1 _, g 0 3 _] = _ at h0
    change [g 2 1 _, g 2 0 _, g 2 3 _] = _ at h2
    simp only [List.cons.injEq, and_true] at h3 h1 h0 h2
    rw [mk.injEq]
    funext a b h
    fin_cases a <;> fin_cases b <;> first
      | exact absurd rfl h | exact h3.1 | exact h3.2.1 | exact h3.2.2 | exact h1.1 | exact h1.2.1
      | exact h1.2.2 | exact h0.1 | exact h0.2.1 | exact h0.2.2 | exact h2.1 | exact h2.2.1
      | exact h2.2.2

end CategoryTheory.PivotalCategoryB.TetrahedralLabelling
