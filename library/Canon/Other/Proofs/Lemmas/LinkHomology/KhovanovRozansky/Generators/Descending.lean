import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.CrossinglessPair
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Generators.Crossingless
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Generators.Moves
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Generators.Strips

/-!
# Descending arcs have generators

The code of descending arcs over a disc comes by moves and strips of one crossing from a
crossingless code without circles, so its self-maps of quantum degree zero form a line. Two
families of descending arcs with one table of legs share the strips, so a generator between their
crossingless codes, as on the two sides of a saddle, gives one between theirs.

## Main results

* `HasGenerator.of_presentations`;
* `hasGenerator_descendingArcs`.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

open VirtualTangleDiagram

variable {n m : ℕ}

/-- Two codes that come by moves and one list of strips from a pair with a generator have one. -/
theorem HasGenerator.of_presentations (hn : 0 < n) {D D' E E' T T' : VirtualTangleDiagram m}
    {Bs : List (VirtualTangleDiagram (m + m))} {χ : ℤ} (h : HasGenerator n D D' χ)
    (hBs : ∀ B ∈ Bs, B.IsBlockStrip) (hE : IsStripChain D Bs E) (hE' : IsStripChain D' Bs E')
    (hT : T.MoveEquiv E) (hT' : T'.MoveEquiv E') : HasGenerator n T T' χ :=
  (h.stripChain hn hBs hE hE').moveEquiv hn (.symm _ _ hT) (.symm _ _ hT')

/-- **Descending arcs have a generator.** The code of descending arcs over a disc has a generator
of characteristic zero to itself. -/
theorem hasGenerator_descendingArcs (hn : 0 < n) {L : Link} {c : ℝ × ℝ} {r : ℝ} {k : ℕ}
    (A : L.DescendingArcs c r k) (hL : L.IsGeneric) {T : VirtualTangleDiagram m}
    {point : Fin T.numCrossings → ℝ × ℝ} {ends : Fin T.numCrossings → Fin 4 → PictureEnd}
    {e : Fin m → PictureEnd} {circle : Fin T.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
    (hT : L.IsTangleIn c r T point ends e circle) : HasGenerator n T T 0 := by
  obtain ⟨D₀, D, Bs, -, hc₀, hf₀, hBs, hchain, hmoves⟩ :=
    A.exists_crossingless_presentation hL hT
  have : IsEmpty (Fin D₀.numCrossings) := hc₀ ▸ Fin.isEmpty'
  have key := hasGenerator_of_partner_eq (n := n) hn (D := D₀) (D' := D₀) rfl rfl
  rw [hf₀] at key
  exact (show HasGenerator n D₀ D₀ 0 by simpa using key).of_presentations hn hBs hchain hchain
    hmoves hmoves

end Canon.LinkHomology.KhovanovRozansky

end
