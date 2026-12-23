import Canon.Published3.ThreeDIndex.ArcMatching

/-!
# The matching condition and the gluing of corners

`isMatchingAt_iff`: the sums in the matching condition are those over the ends of one side, in any
order, and over the corners to which the gluing carries them.
-/

namespace Published3.NormalArcs

open Published2

variable {τ : Type*} (g : TriangleGluing τ)

/-- The corners adjacent to a side are named by its ends in either order, and the gluing carries
them to the corners adjacent to the other side. -/
theorem isMatchingAt_iff (w : τ × Fin 3 → ℤ) (s : τ × Fin 3) :
    IsMatchingAt g w s ↔ ∀ c d, c ≠ s.2 → d ≠ s.2 → c ≠ d →
      w (s.1, c) + w (s.1, d) =
        w ((g.partner s).1, g.vertexMap s c) + w ((g.partner s).1, g.vertexMap s d) := by
  have ends : ∀ i c d : Fin 3, c ≠ i → d ≠ i → c ≠ d →
      c = i + 1 ∧ d = i + 2 ∨ c = i + 2 ∧ d = i + 1 := by decide
  have sum : ∀ (x : τ × Fin 3) (c d : Fin 3), c ≠ x.2 → d ≠ x.2 → c ≠ d →
      w (x.1, c) + w (x.1, d) = w (x.1, x.2 + 1) + w (x.1, x.2 + 2) := by
    intro x c d hc hd hcd
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := ends _ _ _ hc hd hcd
    exacts [rfl, add_comm _ _]
  have key : ∀ c d, c ≠ s.2 → d ≠ s.2 → c ≠ d →
      w ((g.partner s).1, g.vertexMap s c) + w ((g.partner s).1, g.vertexMap s d) =
        w ((g.partner s).1, (g.partner s).2 + 1) + w ((g.partner s).1, (g.partner s).2 + 2) := by
    intro c d hc hd hcd
    rw [← g.vertexMap_self s]
    have h := sum (g.partner s) (g.vertexMap s c) (g.vertexMap s d)
    rw [← g.vertexMap_self s] at h
    exact h ((g.vertexMap s).injective.ne hc) ((g.vertexMap s).injective.ne hd)
      ((g.vertexMap s).injective.ne hcd)
  have ne : ∀ i : Fin 3, i + 1 ≠ i ∧ i + 2 ≠ i ∧ i + 1 ≠ i + 2 := by decide
  constructor
  · intro h c d hc hd hcd
    rw [sum s c d hc hd hcd, key c d hc hd hcd]
    exact h
  · intro h
    have h1 := h _ _ (ne s.2).1 (ne s.2).2.1 (ne s.2).2.2
    rwa [key _ _ (ne s.2).1 (ne s.2).2.1 (ne s.2).2.2] at h1

end Published3.NormalArcs
