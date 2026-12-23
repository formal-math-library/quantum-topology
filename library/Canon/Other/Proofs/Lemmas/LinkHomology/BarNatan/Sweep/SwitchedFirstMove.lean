import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Sweep.Kink
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Sweep.SwitchedRelabel
import Canon.Other.Proofs.Lemmas.LinkHomology.Invariance.ReidemeisterOne

/-!
# Switched first moves

A first move between diagrams gives one between the diagrams with a set of old crossings and the
crossing of the curl switched: the loop is then cut off by the other smoothing. The two are a
pair of twin curls, and switched drawings of the sides of a drawn first move draw the switched one.

## Main definitions

* `LinkHomology.ReidemeisterOneData.switchSet`.

## Main results

* `LinkHomology.ReidemeisterOneData.isOneStep_switchSet`;
* `LinkHomology.ReidemeisterOneData.isDrawnOver_switchSet`.
-/

noncomputable section

namespace Canon.LinkHomology.ReidemeisterOneData

open LinkDiagram

variable {D E : LinkDiagram} (M : ReidemeisterOneData D E) (U : Finset (Fin D.numCrossings))

private theorem mem_insert_image_old (c : Fin D.numCrossings) :
    M.old c ∈ insert M.crossing (U.image M.old) ↔ c ∈ U := by
  have h : Function.Injective M.old := M.isErasure.1
  simp [(M.old_lt_crossing c).ne, h.eq_iff]

/-- The old crossings keep their turns. -/
theorem switchTurn_old (c : Fin D.numCrossings) :
    E.switchTurn (insert M.crossing (U.image M.old)) (M.old c) = D.switchTurn U c := by
  simp only [switchTurn, M.mem_insert_image_old, M.isPositive_eq]
  rfl

/-- The first move between the switched diagrams. -/
def switchSet :
    ReidemeisterOneData (D.switchSet U) (E.switchSet (insert M.crossing (U.image M.old))) where
  numCrossings_eq := M.numCrossings_eq
  s := M.s - E.switchTurn (insert M.crossing (U.image M.old)) M.crossing
  isKink := by
    show (E.rotateSlots (E.switchTurn (insert M.crossing (U.image M.old)))).symm
        (E.edge (E.rotateSlots (E.switchTurn (insert M.crossing (U.image M.old)))
          (M.crossing, M.s - E.switchTurn (insert M.crossing (U.image M.old)) M.crossing))) =
      (M.crossing, M.s - E.switchTurn (insert M.crossing (U.image M.old)) M.crossing + 1)
    generalize ht : E.switchTurn (insert M.crossing (U.image M.old)) = t
    rw [Equiv.symm_apply_eq, show E.rotateSlots t (M.crossing, M.s - t M.crossing) =
      (M.crossing, M.s) from Prod.ext rfl (sub_add_cancel _ _)]
    refine M.isKink.trans (Prod.ext rfl ?_)
    show M.s + 1 = M.s - t M.crossing + 1 + t M.crossing
    rw [add_right_comm, sub_add_cancel]
  isErasure := M.isErasure.rotate _ _ (M.switchTurn_old U)
  isPositive_eq (c : Fin D.numCrossings) := by
    show (if c ∈ U then !D.isPositive c else D.isPositive c) =
      if M.old c ∈ insert M.crossing (U.image M.old) then !E.isPositive (M.old c)
        else E.isPositive (M.old c)
    simp only [M.mem_insert_image_old, M.isPositive_eq]
    rfl

/-- The loop of the switched curl starts at a slot of the other parity. -/
theorem s_switchSet_ne : ((M.switchSet U).s : ℕ) % 2 ≠ (M.s : ℕ) % 2 := by
  have key : ∀ (s : Fin 4) (p : Bool),
      ((s - if p then 3 else 1 : Fin 4) : ℕ) % 2 ≠ (s : ℕ) % 2 := by decide
  show ((M.s - E.switchTurn (insert M.crossing (U.image M.old)) M.crossing : Fin 4) : ℕ) % 2 ≠ _
  rw [switchTurn, if_pos (Finset.mem_insert_self _ _)]
  exact key _ _

/-- The loops lie at the same place. -/
theorem switchPoint_loopPoint :
    E.switchPoint (insert M.crossing (U.image M.old)) M.loopPoint = (M.switchSet U).loopPoint :=
  rfl

/-- So do the strands. -/
theorem switchPoint_strandPoint :
    E.switchPoint (insert M.crossing (U.image M.old)) M.strandPoint =
      (M.switchSet U).strandPoint := by
  refine congrArg Sum.inl (Prod.ext rfl ?_)
  show M.s + 2 - E.switchTurn _ M.crossing = M.s - E.switchTurn _ M.crossing + 2
  exact add_sub_right_comm _ _ _

/-- So do the free circles. -/
theorem switchPoint_kinkPoint (i : Fin D.numFreeCircles) :
    E.switchPoint (insert M.crossing (U.image M.old)) (kinkPoint M.crossing M.s i) =
      kinkPoint (D := (D.switchSet U).toUnorientedDiagram)
        (D' := (E.switchSet (insert M.crossing (U.image M.old))).toUnorientedDiagram)
        (M.switchSet U).crossing (M.switchSet U).s i := by
  delta kinkPoint
  by_cases hi : (i : ℕ) < E.numFreeCircles
  · have hi' : (i : ℕ) < (E.switchSet (insert M.crossing (U.image M.old))).numFreeCircles := hi
    rw [dif_pos hi, dif_pos hi']
    rfl
  · have hi' : ¬(i : ℕ) < (E.switchSet (insert M.crossing (U.image M.old))).numFreeCircles := hi
    rw [dif_neg hi, dif_neg hi']
    exact M.switchPoint_strandPoint U

/-- So do all old points. -/
theorem switchPoint_curlPoint (p : MarkedPoint D.toUnorientedDiagram) :
    E.switchPoint (insert M.crossing (U.image M.old)) (M.curlPoint p) =
      (M.switchSet U).curlPoint (D.switchPoint U p) := by
  rcases p with x | i
  · refine congrArg Sum.inl (Prod.ext rfl ?_)
    show x.2 - E.switchTurn _ (M.old x.1) = x.2 - D.switchTurn U x.1
    rw [M.switchTurn_old]
  · exact M.switchPoint_kinkPoint U i

/-- **A first move and the switched one are twin curls.** -/
theorem isOneStep_switchSet (odd : Fin D.numCrossings → Bool) (odd' : Fin E.numCrossings → Bool)
    (hodd : ∀ c ∈ U, odd' (M.old c) = odd c) :
    Twin.IsOneStep (Twin.switchSet D U odd)
      (Twin.switchSet E (insert M.crossing (U.image M.old)) odd') M (M.switchSet U) where
  crossing_old _ := rfl
  crossing_crossing := rfl
  arc_eq := rfl
  odd_old := hodd
  s_ne := M.s_switchSet_ne U
  curlPoint _ p := congrArg (markedCircle · _) (M.switchPoint_curlPoint U p)
  loopPoint _ := congrArg (markedCircle · _) (M.switchPoint_loopPoint U)
  strandPoint _ := congrArg (markedCircle · _) (M.switchPoint_strandPoint U)

section Drawings

variable {L L' N N' : Link} {V : D.Drawing L} {V' : E.Drawing L'} {O : Set (ℝ × ℝ)}

/-- **Switched drawings of the sides of a drawn first move draw the switched move**, if the
switched links have the same points over the outside of the disc and agree where the first two
do. -/
theorem isDrawnOver_switchSet (h : (ReidemeisterMove.one M).IsDrawnOver V V' O)
    (S : V.Switching U N) (S' : V'.Switching (insert M.crossing (U.image M.old)) N')
    (himage : N.image \ cylinderOver O = N'.image \ cylinderOver O)
    (hpoint : ∀ (p : Fin L.numComponents × ℝ) (q : Fin L'.numComponents × ℝ),
      L.shadow p.1 p.2 ∉ O → L.curve p.1 p.2 = L'.curve q.1 q.2 →
        N.curve (S.component p.1) p.2 = N'.curve (S'.component q.1) q.2) :
    (ReidemeisterMove.one (M.switchSet U)).IsDrawnOver S.drawing S'.drawing O := by
  obtain ⟨hagree, -, hnew, hold, hnew'⟩ := h
  have hside : ∀ x : Fin E.numCrossings × Fin 4, x ∈ (ReidemeisterMove.one M).newSides →
      (E.rotateSlots (E.switchTurn (insert M.crossing (U.image M.old)))).symm x ∈
        (ReidemeisterMove.one (M.switchSet U)).newSides := fun x hx => by
    obtain rfl := List.mem_singleton.1 hx
    exact List.mem_singleton.2 rfl
  refine ⟨?_, fun x hx => absurd hx List.not_mem_nil, fun x hx => ?_,
    fun (x : Fin D.numCrossings × Fin 4) hx hin => ?_,
    fun (x : Fin E.numCrossings × Fin 4) hx hin => ?_⟩
  · obtain ⟨hcross, hs, hs', hcircle, hout⟩ := S.agreesOutside_drawing S' hagree himage hpoint
    refine ⟨hcross, hs, hs', fun i => ?_, hout⟩
    obtain ⟨p, q, hp, hq, hpq⟩ := hcircle i
    exact ⟨p, q, hp,
      (congrArg (S'.drawing.LiesOn · q) (M.switchPoint_kinkPoint U i)).mp hq, hpq⟩
  · obtain rfl := List.mem_singleton.1 hx
    exact (S'.edgeInside_drawing (M.crossing, M.s) O).2 (hnew _ (List.mem_singleton.2 rfl))
  · obtain ⟨y, rfl⟩ := (D.rotateSlots (D.switchTurn U)).symm.surjective x
    rcases hold y ((S.crossingPoint_drawing y.1).symm ▸ hx :)
      ((S.edgeInside_drawing y _).1 hin) with e | e <;> exact absurd e List.not_mem_nil
  · obtain ⟨y, rfl⟩ :=
      (E.rotateSlots (E.switchTurn (insert M.crossing (U.image M.old)))).symm.surjective x
    refine (hnew' y ((S'.crossingPoint_drawing y.1).symm ▸ hx :)
      ((S'.edgeInside_drawing y _).1 hin)).imp (hside y) fun e => ?_
    show (E.rotateSlots _).symm (E.edge (E.rotateSlots _ ((E.rotateSlots _).symm y))) ∈ _
    rw [Equiv.apply_symm_apply]
    exact hside _ e

end Drawings

end Canon.LinkHomology.ReidemeisterOneData

end
