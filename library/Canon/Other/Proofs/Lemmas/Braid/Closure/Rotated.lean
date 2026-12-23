import Canon.Other.Proofs.Lemmas.Braid.Word.Rotation
import Canon.Other.Proofs.Lemmas.Knot.BlackboardDiagram
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.ReflectedProjection

/-!
# The closure turned by a half turn

Turning the closed-up word of a braid by a half turn in its plane reads the letters from the other
end in mirrored positions. The crossings keep their signs and every strand runs upwards, so the
turned picture is the closure of that word with all components reversed.

## Main results

* `Canon.BraidWord.isIso_closureDiagram_turned`
* `Canon.BraidWord.representsFramed_closureDiagram_turned`
-/

namespace Canon.BraidWord

open BraidGroup

variable {n : ℕ}

private theorem slotAt_add_two : ∀ b o r : Bool, slotAt b o r - 2 = slotAt b (!o) (!r) := by
  decide

private theorem slotIsRight_add_two : ∀ (b : Bool) (s : Fin 4),
    slotIsRight b (s + 2) = !slotIsRight b s := by
  decide

private theorem out_add_two : ∀ (b : Bool) (s : Fin 4),
    ![false, b, true, !b] (s + 2) = !(![false, b, true, !b] s) := by
  decide

/-- The reversed closure of a word is the closure of the word read from the other end in mirrored
positions. -/
theorem isIso_closureDiagram_turned (w : BraidWord n) :
    w.closureDiagram.reverse.IsIso
      (closureDiagram (w.reverse.map (Prod.map Fin.rev id) : BraidWord n)) := by
  set v : BraidWord n := w.reverse.map (Prod.map Fin.rev id) with hv
  have hlen : v.length = w.length := by simp [hv]
  let σ : Fin w.length ≃ Fin v.length := Fin.revPerm.trans (finCongr hlen.symm)
  have hσ : ∀ c, (σ c : ℕ) = w.length - (c + 1) := fun c => by simp [σ, Fin.val_rev]
  have hget : ∀ c, v.get (σ c) = Prod.map Fin.rev id (w.get c) := fun c => by
    have := c.isLt
    simp only [List.get_eq_getElem, hv, List.getElem_map, List.getElem_reverse, hσ]
    congr 2
    omega
  have hright : ∀ c, right (v.get (σ c)).1 = Fin.rev (left (w.get c).1) := fun c => by
    rw [hget]
    have := (w.get c).1.isLt
    ext
    simp [left, right, Fin.val_rev]
    omega
  have hleft : ∀ c, left (v.get (σ c)).1 = Fin.rev (right (w.get c).1) := fun c => by
    rw [hget]
    have := (w.get c).1.isLt
    ext
    simp [left, right, Fin.val_rev]
    omega
  have hsign : ∀ c, (v.get (σ c)).2 = (w.get c).2 := fun c => by
    rw [hget]; rfl
  have htouch : ∀ c p, v.Touches (σ c) (Fin.rev p) ↔ w.Touches c p := fun c p => by
    simp only [Touches, hright, hleft, Fin.rev_inj]
    exact or_comm
  have hrange : List.finRange v.length = (List.finRange w.length).reverse.map σ := by
    refine List.ext_getElem (by simp [hlen]) fun i h₁ h₂ => Fin.ext ?_
    simp [hσ]
    simp at h₁
    omega
  have hnext : ∀ p, ∀ c, v.nextCrossing (Fin.rev p) (σ c) = σ ((w.nextCrossing p).symm c) := by
    intro p c
    have hf : ((List.finRange v.length).filter fun c => v.Touches c (Fin.rev p)) =
        (((List.finRange w.length).filter fun c => w.Touches c p).reverse).map σ := by
      rw [hrange, List.filter_map, ← List.filter_reverse]
      exact congrArg (List.map σ) (List.filter_congr fun d _ => by simp [htouch])
    rw [nextCrossing, hf, formPerm_map, List.formPerm_reverse]
    rfl
  have hnext' : ∀ p, ∀ c, (v.nextCrossing (Fin.rev p)).symm (σ c) = σ (w.nextCrossing p c) :=
    fun p c => by
    rw [Equiv.symm_apply_eq, hnext, Equiv.symm_apply_apply]
  refine ⟨?_, σ, hsign, ?_⟩
  · show (Finset.univ.filter fun p => ∀ c, ¬ w.Touches c p).card =
      (Finset.univ.filter fun p => ∀ c, ¬ v.Touches c p).card
    refine Finset.card_equiv Fin.revPerm fun p => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.revPerm_apply]
    exact ⟨fun h c => σ.apply_symm_apply c ▸ (htouch _ _).not.2 (h _),
      fun h c => (htouch c p).not.1 (h _)⟩
  rintro ⟨(c : Fin w.length), s⟩
  show Prod.map σ id ((w.closureEdge (c, s + 2)).1, (w.closureEdge (c, s + 2)).2 - 2) =
    v.closureEdge (σ c, s)
  have hout : v.slotIsOut (σ c, s) = !w.slotIsOut (c, s + 2) := by
    simp only [slotIsOut, hsign, out_add_two, Bool.not_not]
  have hpos : v.slotPos (σ c, s) = Fin.rev (w.slotPos (c, s + 2)) := by
    simp only [slotPos, hsign, slotIsRight_add_two]
    cases slotIsRight (w.get c).2 s
    · exact hleft c
    · exact hright c
  set p := w.slotPos (c, s + 2) with hp
  set d := if w.slotIsOut (c, s + 2) then w.nextCrossing p c else (w.nextCrossing p).symm c with hd
  have hc : (if v.slotIsOut (σ c, s) then v.nextCrossing (v.slotPos (σ c, s)) (σ c)
      else (v.nextCrossing (v.slotPos (σ c, s))).symm (σ c)) = σ d := by
    rw [hout, hpos, hd]
    cases w.slotIsOut (c, s + 2)
    · exact hnext p c
    · exact hnext' p c
  have ht : w.Touches d p := by
    rw [hd]
    split
    exacts [w.touches_nextCrossing (w.touches_slotPos _),
      w.touches_nextCrossing_symm (w.touches_slotPos _)]
  have hr : decide (Fin.rev p = right (v.get (σ d)).1) = !decide (p = right (w.get d).1) := by
    rw [hright]
    rcases ht with h | h <;>
      simp [h, Fin.rev_inj, left_ne_right, (left_ne_right _).symm]
  unfold closureEdge
  refine Prod.ext hc.symm ?_
  dsimp only [Prod.map, id_eq]
  rw [hc, hsign, hout, hpos, hr, Bool.not_not, ← hp, ← hd, slotAt_add_two, Bool.not_not]

/-- If the closure of a word draws a framed link, then the closure of the word read from the other
end in mirrored positions draws it with all components reversed. -/
theorem representsFramed_closureDiagram_turned {w : BraidWord n} {F : SpatialFramedLink}
    (h : w.closureDiagram.RepresentsFramed F) :
    (closureDiagram (w.reverse.map (Prod.map Fin.rev id) : BraidWord n)).RepresentsFramed
      (F.reverseComponents fun _ => true) :=
  h.reverse.of_isIso (isIso_closureDiagram_turned w)

end Canon.BraidWord
