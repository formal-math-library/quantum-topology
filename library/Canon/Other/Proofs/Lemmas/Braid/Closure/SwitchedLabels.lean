import Canon.Other.Proofs.Lemmas.Braid.Closure.Switch
import Canon.Other.Proofs.Lemmas.Braid.Labelled.Closure
import Canon.Other.Proofs.Lemmas.Knot.FramingHomotopy
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.SwitchProjection

/-!
# Switched closures keep their labels

If heights over the shadow of a closed braid switch the crossings of some letters, the link with
these heights is the closure of the word with these letters reversed, and each position lies on
the component on which it lay.

## Main results

* `Canon.BraidWord.LabelsPositions.isLabelledClosure_flipAt`
-/

noncomputable section

open scoped ContDiff

namespace Canon.BraidWord

open BraidGroup LinkDiagram

variable {n : ℕ} {w : BraidWord n} {L : Link}
  {strand : Fin w.closureDiagram.numCrossings × Bool → Fin L.numComponents × ℝ}
  {f : Fin n → Fin L.numComponents}

/-- Heights that switch the crossings of the letters in `T` give a closure of the word with these
letters reversed, with the same labels. -/
theorem LabelsPositions.isLabelledClosure_flipAt (hf : w.LabelsPositions L strand f)
    (hL : L.IsGeneric) (hs : w.closureDiagram.IsProjectionVia L strand)
    {h : Fin L.numComponents → ℝ → ℝ} {hh : ∀ i, ContDiff ℝ ∞ (h i)}
    {hp : ∀ i, Function.Periodic (h i) 1} {hsep : L.SeparatesDoublePoints h}
    (T : Finset (Fin w.length))
    (horder : ∀ c, h (strand (switchVisits T (c, false))).1 (strand (switchVisits T (c, false))).2 <
      h (strand (switchVisits T (c, true))).1 (strand (switchVisits T (c, true))).2) :
    (ofWord (w.flipAt T)).IsLabelledClosure ((L.withHeight hL h hh hp hsep).blackboard
      Link.isGeneric_withHeight.immersed) f := by
  obtain ⟨hinj, hrange, hcross, hedge, hfree⟩ := hs
  have hvia := (isProjectionVia_withHeight (hf := hh) (hp := hp) (hsep := hsep) hL hinj hrange
    hcross hedge hfree T horder).reindex (D' := (w.flipAt T).closureDiagram)
      (w.numFreeCircles_flipAt T).symm (w.flipEquiv T) (w.isPositive_flipEquiv T)
      (w.map_edge_flipEquiv T)
  refine ⟨w.flipAt T, rfl, _, Link.isGeneric_withHeight, _, Equiv.refl _, hvia,
    ⟨fun c b hmin => ?_, fun p hp q hq hpq => hf.2.1 ?_ ?_ hpq, fun p hp x => ?_⟩,
    SpatialFramedLink.isIsotopicVia_of_framingNumber_eq (F := Link.blackboard _ _)
      (G := Link.blackboard _ _) _ .refl (fun _ => .id) (fun _ _ => rfl) fun _ => rfl⟩
  · obtain ⟨d, rfl⟩ := (w.flipEquiv T).surjective c
    have hin : (w.flipAt T).closureDiagram.inSlot (w.flipEquiv T d) b +
        w.closureDiagram.switchTurn T d =
          w.closureDiagram.inSlot d (if d ∈ T then !b else b) := by
      refine Eq.trans (congrArg (· + _) ?_) (w.closureDiagram.inSlot_switchSet T d b)
      exact congrArg (fun q : Bool => if b then (if q then 3 else 1) else 0)
        (w.isPositive_flipEquiv T d)
    have hpos : (w.flipAt T).slotPos (w.flipEquiv T d,
        (w.flipAt T).closureDiagram.inSlot (w.flipEquiv T d) b) =
          w.slotPos (d, w.closureDiagram.inSlot d (if d ∈ T then !b else b)) :=
      (w.slotPos_flipEquiv T d _).1.trans (congrArg (fun s => w.slotPos (d, s)) hin)
    rw [hpos] at hmin ⊢
    refine (hf.1 d _ fun d' hd' => ?_).trans ?_
    · exact fun h => hmin (w.flipEquiv T d') hd' ((w.touches_flipEquiv T d' _).2 h)
    · show _ = (strand (switchVisits T ((w.flipEquiv T).symm (w.flipEquiv T d), b))).1
      rw [Equiv.symm_apply_apply]
      rfl
  · exact fun d h => hp (w.flipEquiv T d) ((w.touches_flipEquiv T d p).2 h)
  · exact fun d h => hq (w.flipEquiv T d) ((w.touches_flipEquiv T d q).2 h)
  · exact hf.2.2 p (fun d h => hp (w.flipEquiv T d) ((w.touches_flipEquiv T d p).2 h)) _

end Canon.BraidWord

end
