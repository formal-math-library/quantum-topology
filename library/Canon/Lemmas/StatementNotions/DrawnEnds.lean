/-
The numbers of ends of a drawn Kirby tangle.
-/
import Canon.Lemmas.StatementNotions.KirbyDrawing.Pieces
import Canon.Lemmas.StatementNotions.RelativeCobordism.DrawnDirections

/-!
# The ends of a drawn Kirby tangle

## Main results

* `StatementNotions.Draws.card_source`, `StatementNotions.Draws.card_target`.
-/

open Kirby TangleB

namespace StatementNotions

variable {a c m p q : ℕ} {D : KirbyDiagram p q} {K : KirbyTangle a c m}

/-- Kirby tangles with isotopic planar diagrams have isotopic undotted tangles. -/
theorem KirbyTangle.IsPlanarIsotopic.freeEndIsotopic {K K' : KirbyTangle a c m}
    (h : K.IsPlanarIsotopic K') : K.toTangleB.FreeEndIsotopic K'.toTangleB := by
  obtain ⟨K₁, T, ⟨f, g, hr, -⟩, hT, -, -, h₀, -, h₁, -⟩ := h
  exact ⟨K₁.toTangleB, ⟨f, g, hr⟩, _, hT.1, h₀.toTangleB, h₁.toTangleB⟩

theorem Draws.length_botWord_topWord (h : Draws D K) :
    K.botWord.length = p ∧ K.topWord.length = q := by
  have hp {a c p q : ℕ} {D : KirbyDiagram p q} {K : KirbyTangle a c 0} (h : IsPiece D K) :
      K.botWord.length = p ∧ K.topWord.length = q := by
    obtain ⟨-, -, -, v, w, F, hF, ⟨rfl, rfl⟩, -⟩ := h
    exact hF.hasDirections.length
  induction h with
  | id v h => exact hp (isPiece_strands h)
  | crossing o s t h => exact hp (isPiece_crossing h)
  | cup s h => exact hp (isPiece_cup h)
  | cap s h => exact hp (isPiece_cap h)
  | ring v s => exact ⟨congrArg _ (strands_botWord v), congrArg _ (strands_topWord v)⟩
  | bundleCrossing o m n _ ih => exact ih
  | comp _ _ h _ _ ih₁ ih₂ => exact ⟨h.botWord_eq ▸ ih₁.1, h.topWord_eq ▸ ih₂.2⟩
  | tensor _ _ h _ _ ih₁ ih₂ =>
    rw [h.botWord_eq, h.topWord_eq, List.length_append, List.length_append, ih₁.1, ih₁.2, ih₂.1,
      ih₂.2]
    exact ⟨rfl, rfl⟩
  | planarIsotopy _ h ih => rwa [← h.freeEndIsotopic.botWord_eq, ← h.freeEndIsotopic.topWord_eq]

/-- A diagram with `p` ends on the bottom draws Kirby tangles whose source has `p` points. -/
theorem Draws.card_source (h : Draws D K) : K.source.card = p :=
  K.card_source.trans h.length_botWord_topWord.1

/-- A diagram with `q` ends on the top draws Kirby tangles whose target has `q` points. -/
theorem Draws.card_target (h : Draws D K) : K.target.card = q :=
  K.card_target.trans h.length_botWord_topWord.2

end StatementNotions
