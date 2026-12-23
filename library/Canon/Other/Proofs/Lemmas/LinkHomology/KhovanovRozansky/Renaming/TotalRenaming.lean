import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Renaming.Total

/-!
# The renaming of a replacement with nothing inside

The renaming of the chains along a replacement with nothing inside is a morphism of degree zero
that is an equivalence and not null-homotopic.

## Main results

* `DiagramMatching.IsTotal.isHomotopyEquivalence_renameChains`;
* `DiagramMatching.IsTotal.not_isNullHomotopic_renameChains`.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky.DiagramMatching.IsTotal

open LinkMarking (renameChains crossingEquiv replacementOf)

variable {D D' : LinkDiagram} {L : DiagramMatching D D'} (hT : L.IsTotal) (n : ℕ)

/-- The renaming is an equivalence. -/
theorem isHomotopyEquivalence_renameChains :
    L.IsHomotopyEquivalence n 0 (renameChains hT.relabelling).toLinearMap := by
  have key : ∀ C M A h₁ h₂ h₃, (crossingEquiv hT.relabelling).toPEquiv = C →
      hT.relabelling.mark.toPEquiv = M → hT.relabelling.arc.toPEquiv = A →
      DiagramMatching.IsHomotopyEquivalence (D := D) (D' := D')
        ⟨L.marking, L.marking', L.circleMarks_pos, L.circleMarks_pos', C, M, A, h₁, h₂, h₃⟩
        n 0 (renameChains hT.relabelling).toLinearMap := by
    rintro _ _ _ _ _ _ rfl rfl rfl
    exact LinkMarking.isHomotopyEquivalence_renameChains _ _ hT.relabelling n
  exact key _ _ _ L.isPositive_eq L.slot_eq L.arc_eq
    (PEquiv.ext fun _ => (hT.mem_crossings.2 rfl).symm)
    (PEquiv.ext fun _ => (hT.mem_marks.2 rfl).symm)
    (PEquiv.ext fun _ => (hT.mem_arcs.2 rfl).symm)

/-- The renaming is a morphism of degree zero. -/
theorem isChainMap_renameChains :
    L.IsChainMap n 0 0 (renameChains hT.relabelling).toLinearMap :=
  (hT.isHomotopyEquivalence_renameChains n).1

/-- It is not null-homotopic. -/
theorem not_isNullHomotopic_renameChains :
    ¬ L.IsNullHomotopic n 0 0 (renameChains hT.relabelling).toLinearMap := by
  rintro ⟨h, K, hh, hh', -, hK, hK', he⟩
  rw [hT.eq_zero hh hh' (.inr (.inl (by norm_num))),
    hT.eq_zero hK hK' (.inl (by decide))] at he
  have h0 : renameChains hT.relabelling L.marking.baseChain = 0 := by
    simpa using LinearMap.congr_fun he L.marking.baseChain
  have hv := (renameChains hT.relabelling).map_eq_zero_iff.1 h0
  have := congrFun (congrFun hv ∅) ∅
  simp [LinkMarking.baseChain] at this

end Canon.LinkHomology.KhovanovRozansky.DiagramMatching.IsTotal
