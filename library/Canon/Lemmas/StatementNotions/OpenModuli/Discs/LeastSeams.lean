/-
Seams that do not belong to the least filling system.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.FlagCone
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.SeamFlags
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.StripPieces

/-!
# Seams and the least filling system

The arcs of the least filling system join a part of the free boundary to itself or to the next one.
So an arc between two other parts gives a filling system that is minimal above the least one.

## Main results

* `StatementNotions.OpenModuli.SurfaceFamily.IsFilling.seamArcs_subset`: minimality.
* `StatementNotions.OpenModuli.SurfaceFamily.IsPolygon.notMem_leastArcs`: arcs between other parts of
  the boundary of a disc without outgoing boundaries.
-/

open ChainFactorization Set Manifold

universe u

noncomputable section

namespace StatementNotions.OpenModuli.SurfaceFamily

variable {L : Type u} {α β : OpenClosedBoundary L} {n : ℕ} {X : SurfaceFamily α β n}

/-- The parts of the free boundary that the arcs of the least filling system join. -/
theorem parts_of_mem_leastArcs {c : ArcClass ((𝓡∂ 2).boundary X.carrier)} (hc : c ∈ X.leastArcs) :
    c.parts.1 = c.parts.2 ∨ ∃ e s, c.parts = (X.side e s, X.side e !s) := by
  obtain ⟨x, rfl⟩ | hc := hc
  · exact .inl rfl
  · obtain ⟨e, rfl | rfl⟩ := mem_iUnion.1 hc
    · exact .inr ⟨e, true, rfl⟩
    · exact .inr ⟨e, false, (ArcClass.parts_reverse _).trans rfl⟩

/-- A filling system with one seam is minimal among those that are not the least one. -/
theorem IsFilling.seamArcs_subset [SimplyConnectedSpace X.carrier]
    {A : Set (ArcClass ((𝓡∂ 2).boundary X.carrier))} (hA : X.IsFilling A)
    {c : ArcClass ((𝓡∂ 2).boundary X.carrier)} (hc : c ∈ A) (hc' : c ∉ X.leastArcs)
    {p q : ConnectedComponents ((𝓡∂ 2).boundary X.carrier)} (h : c ∈ X.seamArcs p q) :
    X.seamArcs p q ⊆ A := by
  have h1 {x y} (h : c.parts = (x, y)) : {c | c.parts = (x, y) ∨ c.parts = (y, x)} ⊆ A := by
    rintro c' (h' | h')
    · exact injective_parts (h'.trans h.symm) ▸ hc
    · rw [injective_parts (a₁ := c') (a₂ := c.reverse)
        (h'.trans (by rw [ArcClass.parts_reverse, h]; rfl))]
      exact hA.reverse_mem hc
  refine union_subset hA.leastArcs_subset ?_
  obtain h | h := h.resolve_left hc'
  · exact h1 h
  · exact fun c' h' => h1 h h'.symm

/-- The sides of the incoming boundaries are different. -/
theorem eq_of_side_eq {i j : Fin α.numOpen} (h : X.side (.inl i) false = X.side (.inl j) false) :
    i = j :=
  Sum.inl_injective (X.next.injective ((next_eq_iff (e := .inl i)).2
    (h.trans ((next_eq_iff (e := .inl j)).1 rfl))))

/-- Arcs between sides that are not next to each other do not belong to the least filling
system. -/
theorem IsPolygon.notMem_leastArcs (hX : X.IsPolygon sideMark) (hβ : β.numOpen = 0)
    {i j : Fin α.numOpen} (h : i.1 + 2 ≤ j.1) (h' : j.1 + 2 ≤ i.1 + α.numOpen)
    {c : ArcClass ((𝓡∂ 2).boundary X.carrier)}
    (hc : c.parts = (X.side (.inl i) false, X.side (.inl j) false)) : c ∉ X.leastArcs := by
  intro hc'
  obtain h1 | ⟨k | k, s, h1⟩ := parts_of_mem_leastArcs hc'
  · rw [hc] at h1
    have := eq_of_side_eq h1
    omega
  · rw [hc, Prod.mk.injEq] at h1
    obtain ⟨l, hl, hl'⟩ : ∃ l : Fin α.numOpen, X.side (.inl k) true = X.side (.inl l) false ∧
        (l.1 = k + 1 ∨ l.1 = 0 ∧ k.1 + 1 = α.numOpen) := by
      by_cases hk : k.1 + 1 = α.numOpen
      · exact ⟨⟨0, k.pos⟩, hX.side_eq (by simp [sideMark, hk, hβ]), .inr ⟨rfl, hk⟩⟩
      · exact ⟨⟨k + 1, by omega⟩, hX.side_eq (by simp [sideMark, hk]), .inl rfl⟩
    cases s
    · have h2 := eq_of_side_eq h1.1
      have h3 := eq_of_side_eq (h1.2.trans hl)
      omega
    · have h2 := eq_of_side_eq (h1.1.trans hl)
      have h3 := eq_of_side_eq h1.2
      omega
  · exact (hβ ▸ k).elim0

end StatementNotions.OpenModuli.SurfaceFamily
