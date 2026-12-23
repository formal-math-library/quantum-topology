/-
The tetrahedral graph labelled by six objects.
-/
import Canon.RelativeModular.Spherical.ModifiedSixJ

/-!
# The tetrahedral graph of six objects

A modified 6j-symbol has six labels `i, j, k, l, m, n`, which lie on the edges of a tetrahedral
graph whose vertices have the spaces `H(i, j, k*)`, `H(k, l, m*)`, `H(n, l*, j*)` and
`H(m, n*, i*)`. One labelling of the tetrahedron has these ends. An edge is reversed by the other
direction and the dual colour on this edge alone.
-/

namespace CategoryTheory.PivotalCategoryB.TetrahedralLabelling

variable {C : Type*}

/-- The edges labelled by six objects, with `i` at the places without an edge. -/
private def sixEnds (i j k l m n : C) : Fin 4 → Fin 4 → C × Bool :=
  ![![(i, true), (i, true), (k, false), (j, true)],
    ![(i, false), (i, true), (m, true), (n, false)],
    ![(k, true), (m, false), (i, true), (l, true)],
    ![(j, false), (n, true), (l, false), (i, true)]]

/-- **The labelled tetrahedron of a 6j-symbol.** For six objects `i, j, k, l, m, n` there is one
labelling whose ends at the four vertices are, in their cyclic orders, those of the spaces
`H(i, j, k*)`, `H(k, l, m*)`, `H(n, l*, j*)` and `H(m, n*, i*)`. -/
theorem existsUnique_ends_eq (i j k l m n : C) :
    ∃! L : TetrahedralLabelling C,
      L.ends (frame 0) = [(i, true), (j, true), (k, false)] ∧
      L.ends (frame 2) = [(k, true), (l, true), (m, false)] ∧
      L.ends (frame 3 * turn) = [(n, true), (l, false), (j, false)] ∧
      L.ends (frame 1) = [(m, true), (n, false), (i, false)] := by
  refine ⟨⟨fun a b _ => sixEnds i j k l m n a b, fun a b h => ?_⟩, ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  · fin_cases a <;> fin_cases b <;> first | rfl | exact absurd rfl h
  · rintro ⟨e, _⟩ he
    simp only [ends, List.cons.injEq, and_true] at he
    obtain ⟨⟨_, _, _⟩, ⟨_, _, _⟩, ⟨_, _, _⟩, _, _, _⟩ := he
    rw [mk.injEq]
    funext a b h
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl h | assumption

/-- **The reversal of an edge** of a labelled tetrahedron gives the only labelling with the other
direction and the dual colour on this edge and with all other edges as before. -/
theorem eq_reverse_iff {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    [PivotalCategoryB C] {L L' : TetrahedralLabelling C} {a b : Fin 4} (h : a ≠ b) :
    L' = L.reverse s(a, b) ↔
      L'.edgeEnd a b h = ((L.edgeEnd a b h).1ᘁ, !(L.edgeEnd a b h).2) ∧
        ∀ (c d : Fin 4) (hcd : c ≠ d), s(c, d) ≠ s(a, b) →
          L'.edgeEnd c d hcd = L.edgeEnd c d hcd := by
  constructor
  · rintro rfl
    exact ⟨congrArg (reverseIf · _) (decide_eq_true rfl),
      fun c d hcd hs => congrArg (reverseIf · _) (decide_eq_false hs)⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨e', he'⟩ := L'
    rw [reverse, mk.injEq]
    funext c d hcd
    by_cases hs : s(c, d) = s(a, b)
    · rw [decide_eq_true hs]
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := Sym2.eq_iff.1 hs
      · exact h1
      · rw [he' _ _ h, L.edgeEnd_symm _ _ h]
        exact congrArg (fun e : C × Bool => (e.1, !e.2)) h1
    · rw [decide_eq_false hs]
      exact h2 c d hcd hs

end CategoryTheory.PivotalCategoryB.TetrahedralLabelling
