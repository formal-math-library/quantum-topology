/-
Example codes of tangle diagrams.
-/
import Canon.Lemmas.Tangle.SmallCodes
import Canon.Lemmas.Tangle.MatchingPlanar

/-!
# Examples of tangle diagram codes

The code of `n` vertical strands, for use in tests beside the codes of a fixed size of
`Canon.Lemmas.Tangle.SmallCodes`: its arcs do not cross, so they are drawn in the strip.
-/

namespace TangleB

namespace PD

namespace Example

/-- Vertical strands do not cross. -/
theorem isDiagram_swap (n : ℕ) :
    TemperleyLiebB.IsDiagram (Sum.swap : Fin n ⊕ Fin n → Fin n ⊕ Fin n) := by
  refine ⟨fun x => Sum.swap_swap x, ?_, ?_⟩
  · rintro (x | x) h <;> cases h
  · rintro (x | x) (y | y) h1 h2 h3 <;>
      simp only [Sum.swap_inl, Sum.swap_inr, TemperleyLiebB.boundaryPos] at h1 h2 h3 <;> omega

/-- The arcs of vertical strands are drawn in the strip. -/
theorem isPlanar_strands (n : ℕ) :
    PD.IsPlanar (n := 0) (a := n) (b := n) (Sum.map id Sum.swap) := by
  have h : (Sum.map id Sum.swap : (Fin 0 × ZMod 4) ⊕ (Fin n ⊕ Fin n) → _) =
      Sum.elim (fun x => x.1.elim0) fun p => Sum.inr (Sum.swap p) := by
    funext d
    rcases d with x | p
    · exact x.1.elim0
    · rfl
  rw [h]
  exact isPlanar_of_isDiagram (isDiagram_swap n)

/-- The diagram of `n` vertical strands: no crossings, and the `i`-th bottom end point joined to
the `i`-th top end point. -/
abbrev strands (n : ℕ) : PD n n where
  numCrossings := 0
  edge := Sum.map id Sum.swap
  edge_edge := by rintro (x | x | x) <;> rfl
  edge_ne := by
    rintro (x | x | x) h
    · exact x.1.elim0
    · cases h
    · cases h
  oddOver := fun _ => false
  loops := 0
  planar := isPlanar_strands n

end Example

end PD

end TangleB
