import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.RadialStrips

/-!
# Pairs of codes with one list of strips

The codes on the two sides of a window come by one list of strips, up to moves, from crossingless
codes: these join their ends alike, or differ at two edges as before and after a saddle.

## Main definitions

* `Canon.VirtualTangleDiagram.HavePresentations`;
* `Canon.VirtualTangleDiagram.AreAlikeJoined`, `Canon.VirtualTangleDiagram.AreSaddleJoined`.
-/

noncomputable section

namespace Canon.VirtualTangleDiagram

variable {n : ℕ}

/-- The codes come up to moves by one list of strips of one crossing from crossingless planar
codes with the same directions at the ends and related by `R`. -/
def HavePresentations (R : VirtualTangleDiagram n → VirtualTangleDiagram n → Prop)
    (T T' : VirtualTangleDiagram n) : Prop :=
  ∃ (D₀ D₀' D D' : VirtualTangleDiagram n) (Bs : List (VirtualTangleDiagram (n + n))),
    D₀.IsPlanar ∧ D₀'.IsPlanar ∧ D₀.numCrossings = 0 ∧ D₀'.numCrossings = 0 ∧
    D₀'.isInward = D₀.isInward ∧ R D₀ D₀' ∧ (∀ B ∈ Bs, B.IsBlockStrip) ∧
    IsStripChain D₀ Bs D ∧ IsStripChain D₀' Bs D' ∧ T.MoveEquiv D ∧ T'.MoveEquiv D'

/-- The edges of both join the ends alike, and one circle is free in all. -/
def AreAlikeJoined (D D' : VirtualTangleDiagram n) : Prop :=
  D.numFreeCircles + D'.numFreeCircles = 1 ∧
    ∀ i, ∃ j, D.edge (Sum.inr i) = Sum.inr j ∧ D'.edge (Sum.inr i) = Sum.inr j

/-- No circle is free, and the edges join the ends alike but for four, paired the other way. -/
def AreSaddleJoined (D D' : VirtualTangleDiagram n) : Prop :=
  D.numFreeCircles = 0 ∧ D'.numFreeCircles = 0 ∧ ∃ i₀ i₁ j₀ j₁ : Fin n, j₀ ≠ i₀ ∧ j₀ ≠ i₁ ∧
    D.edge (Sum.inr i₀) = Sum.inr i₁ ∧ D.edge (Sum.inr j₀) = Sum.inr j₁ ∧
    D'.edge (Sum.inr i₀) = Sum.inr j₀ ∧ D'.edge (Sum.inr i₁) = Sum.inr j₁ ∧
    ∀ x, x ≠ i₀ → x ≠ i₁ → x ≠ j₀ → x ≠ j₁ →
      ∃ y, D.edge (Sum.inr x) = Sum.inr y ∧ D'.edge (Sum.inr x) = Sum.inr y

variable {R : VirtualTangleDiagram n → VirtualTangleDiagram n → Prop}
  {D D' T T' : VirtualTangleDiagram n}

/-- Joining the ends alike is symmetrical. -/
theorem AreAlikeJoined.symm (h : AreAlikeJoined D D') : AreAlikeJoined D' D :=
  ⟨(add_comm _ _).trans h.1, fun i => (h.2 i).imp fun _ g => ⟨g.2, g.1⟩⟩

/-- Codes that differ as before and after a saddle differ as after and before one. -/
theorem AreSaddleJoined.symm (h : AreSaddleJoined D D') : AreSaddleJoined D' D := by
  obtain ⟨h₀, h₀', i₀, i₁, j₀, j₁, -, hj, e₁, e₂, e₃, e₄, hrest⟩ := h
  exact ⟨h₀', h₀, i₀, j₀, i₁, j₁, fun g => D.edge_ne _ (g ▸ e₁), hj.symm, e₃, e₄, e₁, e₂,
    fun x a b c d => let ⟨y, hy, hy'⟩ := hrest x a c b d; ⟨y, hy', hy⟩⟩

/-- Presentations serve both ways for a symmetrical relation. -/
theorem HavePresentations.symm (hR : ∀ {D D' : VirtualTangleDiagram n}, R D D' → R D' D)
    (h : HavePresentations R T T') : HavePresentations R T' T :=
  let ⟨D₀, D₀', E, E', Bs, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩ := h
  ⟨D₀', D₀, E', E, Bs, h₂, h₁, h₄, h₃, h₅.symm, hR h₆, h₇, h₉, h₈, h₁₁, h₁₀⟩

end Canon.VirtualTangleDiagram

end
