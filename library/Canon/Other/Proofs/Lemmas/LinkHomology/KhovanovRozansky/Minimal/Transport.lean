import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Minimal.Coarsen
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Minimal.MadeBy
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Minimal.Unique

/-!
# What holds for one replacement of a step holds for all

Two replacements made by one step go, by leaving out marks outside and renaming, to the same least
one. So what passes both ways along these changes passes between them.

## Main results

* `DiagramMatching.IsMadeBy.transfer`.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky.DiagramMatching

variable {D D' : LinkDiagram} {step : MovieStep D D'} {L M : DiagramMatching D D'}

/-- What passes to coarser, finer and renamed replacements made by a step holds for every
replacement made by the step if it does for one. -/
theorem IsMadeBy.transfer (h : L.IsMadeBy step) (h' : M.IsMadeBy step)
    (P : DiagramMatching D D' → Prop)
    (hdown : ∀ L₁ L₂ : DiagramMatching D D', L₁.Refinement L₂ → L₂.IsMadeBy step →
      P L₂ → P L₁)
    (hup : ∀ L₁ L₂ : DiagramMatching D D', L₁.Refinement L₂ → L₂.IsMadeBy step →
      P L₁ → P L₂)
    (hrenamed : ∀ L₁ L₂ : DiagramMatching D D', L₁.Renamed L₂ → L₁.IsMadeBy step →
      (P L₂ ↔ P L₁))
    (hL : P L) : P M := by
  obtain ⟨L₀, hl, hL₀, hP⟩ := exists_isLeast L (fun X => X.IsMadeBy step ∧ P X)
    (fun L₁ L₂ R hX => ⟨R.isMadeBy hX.1, hdown L₁ L₂ R hX.1 hX.2⟩)
    (fun L₁ L₂ Q hX => ⟨Q.isMadeBy hX.1, (hrenamed L₁ L₂ Q hX.1).2 hX.2⟩) ⟨h, hL⟩
  obtain ⟨M₀, hm, hM₀, hback⟩ := exists_isLeast M (fun X => X.IsMadeBy step ∧ (P X → P M))
    (fun L₁ L₂ R hX => ⟨R.isMadeBy hX.1, fun hP => hX.2 (hup L₁ L₂ R hX.1 hP)⟩)
    (fun L₁ L₂ Q hX => ⟨Q.isMadeBy hX.1, fun hP => hX.2 ((hrenamed L₁ L₂ Q hX.1).1 hP)⟩)
    ⟨h', id⟩
  obtain ⟨Q⟩ := hl.nonempty_renamed hm hL₀ hM₀
  exact hback ((hrenamed L₀ M₀ Q hL₀).2 hP)

end Canon.LinkHomology.KhovanovRozansky.DiagramMatching

end
