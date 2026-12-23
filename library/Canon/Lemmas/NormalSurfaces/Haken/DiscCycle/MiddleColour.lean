/-
The colours of the cells from colours of the vertices.
-/
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.FiniteSide
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.Regluing

/-!
# The colour of the middles

Colours of the vertices that differ along an edge by the number of its points colour every cell:
the cell beyond `k` sheets of an edge, read from one end, has the colour of that end plus `k`.  So
the middles of the traces of one curve, and those of twins, have one colour.

## Main results

* `NormalSurfaces.Haken.Naming.gapColour_congr`: one colour for a cell.
* `NormalSurfaces.Haken.Naming.middleColour_congr`: one colour along a trace curve.
* `NormalSurfaces.Haken.Naming.middleColour_twin`: twins have one colour of middles.
-/

open NormalSurface TetrahedralGluing

namespace NormalSurfaces.Haken.Naming

variable {τ : Type} {x : τ × Fin 10 → ℕ} {g : TetrahedralGluing τ}
  {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)} {N : Naming g hx}
  {u : τ → Fin 4 → ZMod 2}

/-- **A cell has one colour.** -/
theorem gapColour_congr (hu : IsVertexColour g x u) {p q : Column τ × ℕ × ℕ}
    (h : N.cellSetoid p q) :
    u p.1.edge.1.1 p.1.edge.1.2.1 + p.2.1 = u q.1.edge.1.1 q.1.edge.1.2.1 + q.2.1 := by
  induction h with
  | rel p q h =>
    rcases h with ⟨⟨a, b, hs⟩, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, -, rfl⟩
    · obtain ⟨⟨e, F, h₁, h₂⟩, i, v⟩ := p
      show u e.1.1 e.1.2.1 + (i : ZMod 2) = u e.1.1 e.1.2.2 + ((edgeCount x e - i : ℕ) : ZMod 2)
      rw [Nat.cast_sub hs.1, ← hu.edge e]
      exact (by decide : ∀ a b i : ZMod 2, a + i = b + ((a + b) - i)) _ _ _
    · rfl
    · exact congrArg (· + (p.2.1 : ZMod 2))
        (hu.glue (p.1.edge.1.1, p.1.face) _ p.1.face_ne_fst.symm).symm
    · rfl
  | refl p => rfl
  | symm p q _ ih => exact ih.symm
  | trans p q r _ _ ih ih' => exact ih.trans ih'

/-- The colour of a middle is that of its cell. -/
theorem middleColour_eq_gapColour (u : τ → Fin 4 → ZMod 2) (p : CellFlag x × ℕ) :
    middleColour u p = u (middleNode p false).1.edge.1.1 (middleNode p false).1.edge.1.2.1 +
      (middleNode p false).2.1 := by
  rw [middleNode_mk]
  rfl

/-- **One colour along a trace curve.** -/
theorem middleColour_congr (hu : IsVertexColour g x u) {p q : CellFlag x × ℕ}
    (h : N.traceSetoid p q) : middleColour u p = middleColour u q := by
  induction h with
  | rel p q h =>
    simp only [middleColour_eq_gapColour]
    exact gapColour_congr hu (middle_of_step h)
  | refl p => rfl
  | symm p q _ ih => exact ih.symm
  | trans p q r _ _ ih ih' => exact ih.trans ih'

/-- **Twins have one colour of middles.** -/
theorem middleColour_twin (hu : IsVertexColour g x u) {p : CellFlag x × ℕ}
    (hp : N.IsTrace p.1 p.2) : middleColour u (N.twin p) = middleColour u p := by
  have h : middleColour u p = u (middleNode p true).1.edge.1.1 (middleNode p true).1.edge.1.2.1 +
      (middleNode p true).2.1 := by
    rw [middleNode_mk]
    rcases Nat.mod_two_eq_zero_or_one p.2 with e | e <;> simp [middleColour, middleNumber, e] <;>
      rfl
  rw [middleColour_eq_gapColour, h]
  exact gapColour_congr hu (N.middleNode_twin hp true)

end NormalSurfaces.Haken.Naming
