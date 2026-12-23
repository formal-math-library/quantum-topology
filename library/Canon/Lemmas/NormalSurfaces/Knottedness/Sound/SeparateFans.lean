/-
The fans of opened bridges after ungluing regions of a stage.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.Restrict
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.BridgeChain

/-!
# Separate fans

When glued regions of a complex with steady bridges and capped corners are opened, the bridge
round which the corners at an opened edge lay ends the fan of that edge at either side, so the
corners there have one glued region. On a closed list of darts this stays so.

## Main results

* `PatternedComplex.IsUngluable.hasSeparateFans`: unglued stages have separate fans.
* `PatternedComplex.HasSeparateFans.restrict`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

variable {C : PatternedComplex}

/-- **Ungluing regions of a steady complex leaves separate fans.** -/
theorem IsUngluable.hasSeparateFans {W : Finset (Fin C.size)} (hW : C.IsUngluable W)
    (hs : C.HasSteadyBridges) (hc : C.IsVertexCapped) : (C.unglue hW).HasSeparateFans := by
  intro (d : Fin C.size) hb hf
  change C.unglueKind W (C.flip d) ≠ .glued at hf
  change C.unglueKind W (C.rot (C.rot d)) ≠ .glued ∧
    C.unglueKind W (C.rot (C.rot (C.flip d))) ≠ .glued
  obtain ⟨h₁, h₂, -⟩ := openBridge_iff.1 hb
  have hold : ∀ z, C.unglueKind W z = .glued → z ∉ W ∧ C.kind z = .glued := fun z h => by
    by_cases hz : z ∈ W <;> simp_all [unglueKind]
  change C.unglueKind W (hW.keptGlue d) = .glued at h₁
  change C.unglueKind W (C.flip (hW.keptGlue d)) = .glued at h₂
  have hd : C.kind d = .glued ∧ C.kind (C.flip d) = .glued := by
    rw [hW.keptGlue_apply] at h₁ h₂
    by_cases hm : d ∈ W
    · rw [if_pos hm] at h₁
      exact absurd hm (hold d h₁).1
    · rw [if_neg hm] at h₁ h₂
      have hk := (C.kind_glue d).symm.trans (hold _ h₁).2
      exact ⟨hk, (hs d hk).symm.trans (hold _ h₂).2⟩
  have hcap : ∀ z, C.kind z = .glued → C.kind (C.flip z) = .glued →
      C.unglueKind W (C.rot (C.rot z)) ≠ .glued := fun z hz hzf h => by
    rcases hc z with h' | h' | h'
    exacts [h' hz, h' ((kind_rot z).trans hzf), h' (hold _ h).2]
  exact ⟨hcap d hd.1 hd.2, hcap _ hd.2 (by rw [C.flip_flip]; exact hd.1)⟩

/-- **On a closed list of darts the fans stay separate.** -/
theorem HasSeparateFans.restrict (hC : C.HasSeparateFans) {L : List (Fin C.size)}
    (h : C.IsClosedList L) : (C.restrict L h).HasSeparateFans := by
  intro (i : Fin L.length) hb hf
  erw [h.openBridge_restrict] at hb
  change C.openBridge (L.get ((C.restrict L h).glue i)) = true at hb
  rw [get_restrict_glue h i] at hb
  change C.kind (L.get ((C.restrict L h).flip i)) ≠ .glued at hf
  rw [get_restrict_flip h i] at hf
  obtain ⟨h₁, h₂⟩ := hC _ hb hf
  refine ⟨?_, ?_⟩
  · change C.kind (L.get ((C.restrict L h).rot ((C.restrict L h).rot i))) ≠ .glued
    exact ((get_restrict_rot h _).trans (congrArg C.rot (get_restrict_rot h i))) ▸ h₁
  · change C.kind (L.get ((C.restrict L h).rot ((C.restrict L h).next i))) ≠ .glued
    exact ((get_restrict_rot h _).trans (congrArg C.rot (h.get_next i))) ▸ h₂

end NormalSurfaces.Knottedness.PatternedComplex
