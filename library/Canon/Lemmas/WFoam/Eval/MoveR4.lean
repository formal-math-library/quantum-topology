import Canon.Lemmas.WFoam.Eval.MoveR4Frames

/-!
# Invariance of the evaluation under the fourth Reidemeister move

The crossing next to a vertex on its stem slides across the vertex, which cables it to two
crossings; next to the vertex this is the equation R4 on three strands.

## Main results

* `WFoamB.ArrowSpace.value_eq_of_moveR4`: the standard values are invariant under R4.
-/

namespace WFoamB

open Diagram ArrowAlgebra R4Frame

variable {K : Type*} [Field K] [CharZero K] {up : Bool} {v c : ℕ} {d : Diagram Bool}

namespace ArrowAlgebra

/-- The series of a vertex and of a crossing numbered as before the move. -/
theorem boxProd_localBefore (up : Bool) (X : Fin 2 → Series K 2) {Y : Series K 2} {s : Bool}
    (h₀ : X 0 = Y) (h₁ : X 1 = crossingSeries K s) :
    boxProd (localBefore up).toEmbedding X Empty.elim = tensorSeries Y (crossOn K up s) := by
  cases up
  · rw [boxProd_two _ X (f₀ := ![0, 1]) (f₁ := ![2, 3]) (by decide) (by decide)
      (fun j => by fin_cases j <;> rfl) (fun j => by fin_cases j <;> rfl), h₀, h₁, tensorSeries]
    exact congrArg₂ (· * ·) (placeSeries_congr _ (by decide) _) (placeSeries_congr _ (by decide) _)
  · rw [boxProd_two _ X (f₀ := ![0, 1]) (f₁ := ![3, 2]) (by decide) (by decide)
      (fun j => by fin_cases j <;> rfl) (fun j => by fin_cases j <;> rfl), h₀, h₁, tensorSeries,
      placeSeries_crossOn, if_pos rfl]
    exact congrArg₂ (· * ·) (placeSeries_congr _ (by decide) _) (placeSeries_congr _ (by decide) _)

/-- The series of two crossings and of a vertex numbered as after the move. -/
theorem boxProd_localAfter (up : Bool) (X : Fin 3 → Series K 2) {Y : Series K 2} {s s' : Bool}
    (h₀ : X 0 = crossingSeries K s) (h₁ : X 1 = crossingSeries K s') (h₂ : X 2 = Y) :
    boxProd (localAfter up).toEmbedding X Empty.elim =
      tensorSeries (tensorSeries (crossOn K up s) (crossOn K up s')) Y := by
  cases up
  · rw [boxProd_three _ X (f₀ := ![0, 1]) (f₁ := ![2, 3]) (f₂ := ![4, 5]) (by decide) (by decide)
      (by decide) (fun j => by fin_cases j <;> rfl) (fun j => by fin_cases j <;> rfl)
      (fun j => by fin_cases j <;> rfl), h₀, h₁, h₂, tensorSeries, tensorSeries, map_mul,
      placeSeries_placeSeries, placeSeries_placeSeries]
    exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (placeSeries_congr _ (by decide) _)
      (placeSeries_congr _ (by decide) _)) (placeSeries_congr _ (by decide) _)
  · rw [boxProd_three _ X (f₀ := ![1, 0]) (f₁ := ![3, 2]) (f₂ := ![4, 5]) (by decide) (by decide)
      (by decide) (fun j => by fin_cases j <;> rfl) (fun j => by fin_cases j <;> rfl)
      (fun j => by fin_cases j <;> rfl), h₀, h₁, h₂, tensorSeries, tensorSeries, map_mul,
      placeSeries_placeSeries, placeSeries_placeSeries, placeSeries_crossOn, placeSeries_crossOn,
      if_pos rfl, if_pos rfl]
    exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (placeSeries_congr _ (by decide) _)
      (placeSeries_congr _ (by decide) _)) (placeSeries_congr _ (by decide) _)

end ArrowAlgebra

namespace ArrowSpace

variable (W : ℕ → Series K 2) (C : Series K 1)

/-- The series of the boxes away from the move. -/
noncomputable def awayFromR4 (d : Diagram Bool) (v c : ℕ) : Series K (restCount d v c) :=
  boxProd (Fintype.equivFin (BoxSlot (Rest d v c) (Fin d.caps))).toEmbedding
    (fun w => (BoxValues.standard W C).two d w.1) ((BoxValues.standard W C).one d)

variable (hd : d.Valid) (hv : v < d.vertices.length) (hc : c < d.chords.length)

include hd in
theorem not_isOut_leg (hv : v < d.vertices.length) (l : Leg) :
    (!d.isOut (End.leg v l)) = (d.strandFrom (End.leg v l)).isSome := by
  rw [(HasSkeleton.startsAt hd.1 _).isOut_eq (mem_strandEnds_leg hd.1 hv l), Bool.not_not]

include hd in
theorem boxProd_slotBefore :
    boxProd (slotBefore up hv hc).toEmbedding ((BoxValues.standard W C).two d)
        ((BoxValues.standard W C).one d) =
      tensorSeries (tensorSeries
        (vertexSeries K (W v) d.vertices[v] (d.strandFrom (End.leg v 1)).isSome
          (d.strandFrom (End.leg v 2)).isSome)
        (crossOn K up (sgn d c))) (awayFromR4 W C d v c) := by
  rw [slotBefore, boxProd_split]
  refine congrArg₂ tensorSeries (boxProd_localBefore up _ ?_
    (congrArg (crossingSeries K) (List.getD_eq_getElem _ _ hc).symm)) rfl
  change vertexSeries K (W v) d.vertices[v] (!d.isOut _) (!d.isOut _) = _
  rw [not_isOut_leg hd hv, not_isOut_leg hd hv]

include hd in
theorem boxProd_slotAfter (first : Bool) :
    boxProd (slotAfter up first hv hc).toEmbedding
        ((BoxValues.standard W C).two (moveR4 up v c d))
        ((BoxValues.standard W C).one (moveR4 up v c d)) =
      tensorSeries (tensorSeries (tensorSeries
          (crossOn K up (r4Sign v c d (if first then 1 else 2)))
          (crossOn K up (r4Sign v c d (if first then 2 else 1))))
        (vertexSeries K (W v) d.vertices[v] (d.strandFrom (End.leg v 1)).isSome
          (d.strandFrom (End.leg v 2)).isSome)) (awayFromR4 W C d v c) := by
  have hC : (moveR4 up v c d).chords[(chord (d := d) up v c c hc.le).1] = r4Sign v c d 1 := by
    simp [moveR4_eq, chord, List.getElem_append_left, hc]
  have hN : (moveR4 up v c d).chords[(chord (d := d) up v c d.chords.length le_rfl).1] =
      r4Sign v c d 2 := by
    simp [moveR4_eq, chord]
  refine (boxProd_split (boxesAfter up first hv hc) (localAfter up) _ _ _).trans ?_
  refine congrArg₂ tensorSeries (boxProd_localAfter up _ ?_ ?_ ?_) ?_
  · cases first
    · exact congrArg (crossingSeries K) hN
    · exact congrArg (crossingSeries K) hC
  · cases first
    · exact congrArg (crossingSeries K) hC
    · exact congrArg (crossingSeries K) hN
  · change vertexSeries K (W v) ((moveR4 up v c d).vertices[v]'hv)
      (!(moveR4 up v c d).isOut _) (!(moveR4 up v c d).isOut _) = _
    rw [isOut_moveR4, isOut_moveR4, not_isOut_leg hd hv, not_isOut_leg hd hv]
    rfl
  · refine congrArg₂ (boxProd _) (funext fun w => ?_) (funext fun k => ?_)
    · obtain ⟨k | u, hw, -⟩ := w
      · change crossingSeries K ((moveR4 up v c d).chords[k.1]'(by
          rw [chords_length_moveR4]; omega)) = crossingSeries K d.chords[k.1]
        simp [moveR4_eq, List.getElem_append_left, k.2, List.getElem_set_ne (Ne.symm (hw k rfl))]
      · change vertexSeries K (W u.1) ((moveR4 up v c d).vertices[u.1]'u.2)
          (!(moveR4 up v c d).isOut _) (!(moveR4 up v c d).isOut _) =
          vertexSeries K (W u.1) d.vertices[u.1] (!d.isOut _) (!d.isOut _)
        rw [isOut_moveR4, isOut_moveR4]
        rfl
    · change switchSeries K (fun _ => !(moveR4 up v c d).isOut _) C =
        switchSeries K (fun _ => !d.isOut _) C
      rw [isOut_moveR4]

/-- The map that cables the slot on the stem twice. -/
theorem copies_fibre (r : ℕ) (i : Fin (2 + 2 + r)) (j : Fin (2 + 3 + r)) :
    Fin.addCases
        (fun i => Fin.castAdd r ((Fin.addCases (fun j => Fin.castAdd 2 j)
          (fun j => Fin.natAdd 2 ((![0, 0, 1] : Fin 3 → Fin 2) j)) : Fin (2 + 3) → Fin (2 + 2)) i))
        (fun i => Fin.natAdd (2 + 2) i) j = i ↔
      j = copies r true i ∨ j = copies r false i := by
  have core : ∀ (i : Fin (2 + 2)) (j : Fin (2 + 3)),
      (Fin.addCases (fun j => Fin.castAdd 2 j)
        (fun j => Fin.natAdd 2 ((![0, 0, 1] : Fin 3 → Fin 2) j)) :
          Fin (2 + 3) → Fin (2 + 2)) j = i ↔
        j = (![0, 1, 3, 4] : Fin (2 + 2) → Fin (2 + 3)) i ∨
          j = (![0, 1, 2, 4] : Fin (2 + 2) → Fin (2 + 3)) i := by decide
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
    simp only [copies, Fin.addCases_left, Fin.addCases_right]
  · simp only [Fin.castAdd_inj]
    exact core i j
  all_goals simp [Fin.ext_iff] <;> omega

theorem copies_ne (r : ℕ) :
    copies r true (Fin.castAdd r 2) ≠ copies r false (Fin.castAdd r 2) := by
  simp only [copies, Fin.addCases_left]
  exact fun e => absurd (Fin.castAdd_injective _ _ e) (by decide)

theorem copies_eq (r : ℕ) (i : Fin (2 + 2 + r)) (hi : i ≠ Fin.castAdd r 2) :
    copies r true i = copies r false i := by
  refine Fin.addCases (fun i hi => ?_) (fun i _ => ?_) i hi
  · simp only [copies, Fin.addCases_left]
    have : i ≠ 2 := fun e => hi (by rw [e])
    fin_cases i <;> first | rfl | exact absurd rfl this
  · simp only [copies, Fin.addCases_right]

include hd hv hc in
/-- **Invariance under R4.** -/
theorem value_moveR4 (o : Bool) (hW : IsVertexSeries (W v))
    (hnext : NextTo (stemMark up c) (End.leg v 0) d) :
    value K o (BoxValues.standard W C) (moveR4 up v c d) =
      value K o (BoxValues.standard W C) d := by
  obtain ⟨first, hfirst⟩ : ∃ b, b = innerFirst up v c d := ⟨_, rfl⟩
  have hval := valid_moveR4 (up := up) hd hv hc
  have hG : (d.frameWith (sitesBefore up hv hc)).IsFrame (2 + 2 + restCount d v c) :=
    (hd.isLabelling_slotAt.map (slotBefore up hv hc)).isFrame
  rw [frameWith_before up hv hc hd hnext] at hG
  have hswL : (fun i => slideSwitch (openFrame up hv hc) v
      (copies (restCount d v c) true (Fin.castAdd _ 2))
      (copies (restCount d v c) false (Fin.castAdd _ 2)) (Fin.castAdd _ i)) =
      (![false, false, (d.strandFrom (End.leg v 2)).isSome == (d.strandFrom (End.leg v 0)).isSome,
        (d.strandFrom (End.leg v 1)).isSome == (d.strandFrom (End.leg v 0)).isSome, false] :
        Fin (2 + 3) → Bool) := by
    funext i
    simp only [slideSwitch, openFrame, isSome_strandFrom_frameWith, copies, Fin.addCases_left,
      Fin.castAdd_inj]
    fin_cases i <;> rfl
  have hswR : (fun i => slideSwitch (openFrame up hv hc) v
      (copies (restCount d v c) true (Fin.castAdd _ 2))
      (copies (restCount d v c) false (Fin.castAdd _ 2)) (Fin.natAdd (2 + 3) i)) =
      fun _ : Fin (restCount d v c) => false := by
    funext i
    unfold slideSwitch
    rw [if_neg, if_neg] <;> simp [copies, Fin.ext_iff] <;> omega
  unfold value
  rw [boxEval_eq K o _ _ hval.isLabelling_slotAt (slotAfter up first hv hc),
    boxEval_eq K o _ _ hd.isLabelling_slotAt (slotBefore up hv hc)]
  change fillSeries K o ((moveR4 up v c d).frameWith (sitesAfter up first hv hc)) _ =
    fillSeries K o (d.frameWith (sitesBefore up hv hc)) _
  rw [frameWith_after up first hv hc hd hfirst, frameWith_before up hv hc hd hnext,
    boxProd_slotBefore W C hd hv hc, boxProd_slotAfter W C hd hv hc first,
    fillSeries_vertexSlide K o (F₁ := openFrame up hv hc) (c₀ := copies _ true)
      (c₁ := copies _ false) hv hG (copies_fibre _) (copies_ne _) (copies_eq _),
    slideFrame_before up hv hc hd, cableSeries_tensorSeries _ (fun i => i), cableSeries_id,
    switchSeries_tensorSeries, hswL, hswR, switchSeries_false]
  refine (fillSeries_local K o (isFrame_mergedFrame up hv hc hd)
    (R4Local.isRewiring_before _ _) (R4Local.isRewiring_after first _ _) ?_ _).symm
  have ht : d.vertices.getD v true = d.vertices[v] := List.getD_eq_getElem _ _ hv
  refine (hW.r4_local _ up (sgn d c) (d.strandFrom (End.leg v 0)).isSome _ _ first
    (by rw [hfirst, innerFirst, ht])).trans ?_
  cases first <;> rfl

/-- **The standard values are invariant under R4.** -/
theorem value_eq_of_moveR4 (o : Bool) {W : ℕ → Series K 2} (hW : ∀ v, IsVertexSeries (W v))
    (C : Series K 1) {d d' : Diagram Bool} (hd : d.Valid) (h : MoveR4 d d') :
    value K o (BoxValues.standard W C) d' = value K o (BoxValues.standard W C) d := by
  obtain ⟨up, v, hv, c, hc, hnext, rfl⟩ := h
  exact value_moveR4 W C hd (List.mem_range.1 hv) (List.mem_range.1 hc) o (hW v) hnext

end ArrowSpace

end WFoamB
