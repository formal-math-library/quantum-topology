import Canon.Other.Proofs.Lemmas.Floer.Grid.Cromwell.AnnularWord
import Canon.Other.Proofs.Lemmas.Floer.Grid.Cromwell.Flattening
import Canon.Other.Proofs.Lemmas.Floer.Grid.Cromwell.Realisation
import Canon.Other.Proofs.Lemmas.Floer.Grid.Cromwell.WordMoves
import Canon.Other.Proofs.Lemmas.Floer.Grid.Cromwell.Tilt

/-!
# Every braid word closes to the diagram of a link

A word with its letters read as jumps, padded by the jumps of every strand to itself, is the word
of jumps of a grid diagram, and the annular curves of that grid diagram project to the closure of
the word.
-/

noncomputable section

namespace Canon

namespace BraidWord

variable {b : ℕ}

/-- The jumps of the letters of a word, padded, spell the word. -/
theorem ofJumps_map_letterJump_append_padJumps (w : BraidWord b) :
    ofJumps b (w.map letterJump ++ padJumps b) = w := by
  have pad : ∀ l : List ℕ, ofJumps b (l.map fun k => (k, k)) = [] := fun l => by
    simp [ofJumps, jumpWord_self]
  have letter : ∀ a : Fin (b - 1) × Bool,
      jumpWord b (letterJump a).1 (letterJump a).2 = [a] := by
    rintro ⟨k, o⟩
    have := k.isLt
    cases o
    · rw [letterJump, cond_false, jumpWord_of_lt (Nat.lt_succ_self _) (by omega),
        jumpWord_self]
    · rw [letterJump, cond_true, jumpWord_of_gt le_rfl (by omega), jumpWord_self]
  simp only [ofJumps, padJumps, List.flatMap_append] at *
  rw [pad, List.append_nil, List.flatMap_map]
  simp [letter]

/-- The closure of every word on at least one strand is a diagram of a link. -/
theorem exists_represents_closureDiagram (w : BraidWord b) (hb : 0 < b) :
    ∃ L : Link, w.closureDiagram.Represents L := by
  obtain ⟨n, G, hb', hG⟩ :=
    GridDiagram.exists_realizes hb (jumpsValid_map_letterJump w)
  obtain ⟨κ, hκ⟩ := GridDiagram.exists_isSmallTilt
  obtain ⟨B, e, hB, -⟩ := G.exists_link_annularCurve (L := G.link)
    (e := Fintype.equivFin G.Component)
    ⟨.refl, fun _ => .id, fun c t => by
      change _ = G.componentCurve _ t
      exact (congrArg (G.componentCurve · t) (Equiv.symm_apply_apply _ c)).symm⟩ hκ
  refine ⟨B, ?_⟩
  subst hb'
  have hw : G.closureWord = w := by
    rw [GridDiagram.closureWord, hG, ofJumps_map_letterJump_append_padJumps]
  exact hw ▸ G.represents_closureWord hB hκ

end BraidWord

end Canon
