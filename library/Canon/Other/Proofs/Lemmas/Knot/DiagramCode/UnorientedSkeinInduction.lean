import Canon.Other.Proofs.Lemmas.Knot.SkeinRealisation.Descending
import Canon.Other.Proofs.Lemmas.Knot.SkeinRealisation.UnorientedSmoothing
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.Value

/-!
# Induction along unoriented skein relations

A property of diagrams of links holds for all of them if it passes to isomorphic codes, holds for
the diagrams of trivial links and holds for a diagram as soon as it does for the diagram with one
crossing switched and for the two with that crossing smoothed.
-/

noncomputable section

namespace Canon

open SkeinState

/-- Switching the crossings at which a traversal does not ascend ends at a trivial link, and the
smoothings have fewer crossings: induction on a diagram together with a link that it represents. -/
theorem UnorientedDiagram.Represents.skein_induction_link {P : UnorientedDiagram → Link → Prop}
    (iso : ∀ D D' L, D.IsIso D' → P D L → P D' L)
    (isotopic : ∀ D L L', L.IsIsotopicUnoriented L' → P D L → P D L')
    (unlink : ∀ D L, D.Represents L → L.IsUnlink → P D L)
    (step : ∀ D L (c : Fin D.numCrossings), D.Represents L →
      (∃ L', (D.switchCrossing c).Represents L' ∧ P (D.switchCrossing c) L') →
      (∀ b, ∃ L', (D.smooth c b).Represents L' ∧ P (D.smooth c b) L') → P D L)
    {D : UnorientedDiagram} {L : Link} (h : D.Represents L) : P D L := by
  suffices key : ∀ (n : ℕ) (E : LinkDiagram) (L : Link), E.numCrossings = n →
      E.IsProjectionOf L → P E.toUnorientedDiagram L by
    obtain ⟨E, hiso, r, L', hL, hE⟩ := h
    refine iso _ _ _ hiso (isotopic _ L' L ?_ (key _ E L' rfl hE))
    exact hL.symm.isIsotopicUnoriented.trans
      (Link.IsIsotopicUnoriented.symm ⟨r, Link.isIsotopic_refl _⟩)
  intro n
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  suffices inner : ∀ (k : ℕ) (E : LinkDiagram) (L : Link) (ts : List (List _)),
      E.numCrossings = n → E.IsProjectionOf L → IsTraversal E.visitPerm ts →
      (Finset.univ.filter fun c => E.upperVisit c ≠ ascendingPattern ts.flatten c).card = k →
      P E.toUnorientedDiagram L by
    intro E L hn hE
    obtain ⟨ts, hts⟩ := exists_isTraversal E.visitPerm
    exact inner _ E L ts hn hE hts rfl
  intro k
  induction k with
  | zero =>
    intro E L ts _ hE hts hk
    have heq : ∀ c, E.upperVisit c = ascendingPattern ts.flatten c := fun c => by
      by_contra hne
      exact Finset.notMem_empty c (Finset.card_eq_zero.1 hk ▸
        Finset.mem_filter.2 ⟨Finset.mem_univ c, hne⟩)
    exact unlink _ L (.of_linkDiagram hE.represents (UnorientedDiagram.isIso_refl _))
      (hE.isUnlink_of_isAscending hts
        ((isAscending_ascendingPattern _ hts.nodup).congr fun c _ => heq c))
  | succ k ihk =>
    intro E L ts hn hE hts hk
    obtain ⟨c, hc⟩ := Finset.card_pos.1 (Nat.zero_lt_succ k |>.trans_eq hk.symm)
    obtain ⟨L', hE'⟩ := hE.exists_switchCrossing c
    have hrep : E.toUnorientedDiagram.Represents L :=
      .of_linkDiagram hE.represents (UnorientedDiagram.isIso_refl _)
    have hsmooth : ∀ b, ∃ M, (E.toUnorientedDiagram.smooth c b).Represents M ∧
        P (E.toUnorientedDiagram.smooth c b) M := fun b => by
      obtain ⟨M, hM⟩ := hrep.exists_smooth c b
      obtain ⟨G, M', hG, hiso⟩ := hM.exists_isProjectionOf
      refine ⟨M', .of_linkDiagram hG.represents hiso, iso _ _ _ hiso (ih _ ?_ G M' rfl hG)⟩
      have hG' : G.numCrossings = E.numCrossings - 1 := hiso.numCrossings_eq
      have := c.isLt
      omega
    refine step _ L c hrep ⟨L', .of_linkDiagram hE'.represents
      (E.toUnorientedDiagram_switchCrossing c),
      iso _ _ _ (E.toUnorientedDiagram_switchCrossing c) ?_⟩ hsmooth
    refine ihk (E.switchCrossing c) L' ts hn hE'
      ((E.visitPerm_switchCrossing c).symm ▸ hts) ?_
    refine (congrArg (fun o : Fin E.numCrossings → Bool => (Finset.univ.filter fun d =>
      o d ≠ ascendingPattern ts.flatten d).card) (E.upperVisit_switchCrossing c)).trans ?_
    have hc' := (Finset.mem_filter.1 hc).2
    have herase : (Finset.univ.filter fun d =>
        switchAt E.upperVisit c d ≠ ascendingPattern ts.flatten d) =
        (Finset.univ.filter fun d => E.upperVisit d ≠ ascendingPattern ts.flatten d).erase c := by
      ext d
      by_cases hd : d = c
      · subst hd
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and,
          switchAt_apply_self, ne_eq, not_true_eq_false, false_and, iff_false, not_not]
        revert hc'
        cases E.upperVisit d <;> cases ascendingPattern ts.flatten d <;> simp
      · simp [switchAt_apply_of_ne hd, hd]
    rw [herase, Finset.card_erase_of_mem hc, hk, Nat.add_sub_cancel]

/-- Induction on diagrams of links along the skein relation. -/
theorem UnorientedDiagram.Represents.skein_induction {P : UnorientedDiagram → Prop}
    (iso : ∀ D D', D.IsIso D' → P D → P D')
    (unlink : ∀ D L, D.Represents L → L.IsUnlink → P D)
    (step : ∀ D L (c : Fin D.numCrossings), D.Represents L → P (D.switchCrossing c) →
      P (D.smooth c false) → P (D.smooth c true) → P D)
    {D : UnorientedDiagram} {L : Link} (h : D.Represents L) : P D :=
  h.skein_induction_link (P := fun D _ => P D) (fun D D' _ => iso D D') (fun _ _ _ _ => id) unlink
    fun D L c hD hm hs => step D L c hD hm.choose_spec.2 (hs false).choose_spec.2
      (hs true).choose_spec.2

end Canon
