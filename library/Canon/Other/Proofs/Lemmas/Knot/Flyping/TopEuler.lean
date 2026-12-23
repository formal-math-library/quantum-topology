import Canon.Other.Proofs.Lemmas.Knot.Flyping.TopRotation
import Canon.Other.Proofs.Lemmas.Knot.Tangle.ArcPlanarity

/-!
# Euler's inequality on the regions of the upper sphere

The turns of the map on the gaps keep the pieces, the clusters and the regions; going on from a
turn keeps the triangle or the side of a curve that it leads past. On each region the map has at
most the Euler characteristic of a sphere.
-/

namespace Canon.Flyping

open Equiv

variable {C : Type*} {F : Frame C}

namespace Marks

/-- The gap after a point of a white face lies on one. -/
theorem isFaceGap_faceAfter (S : ArcSystem F) (p : S.FaceItem) :
    S.IsFaceGap (S.faceAfter p) := by
  rcases p with p | v <;> trivial

/-- The gap after a point of a black face lies on one. -/
theorem isHoleGap_holeAfter (S : State F) (q : S.HoleItem) : S.IsHoleGap (S.holeAfter q) := by
  rcases q with q | v <;> trivial

end Marks

namespace State

variable (S : State F)

/-- The region at a gap. -/
def regionAt (g : S.Gap) : S.TopRegion := ⟦g⟧

/-- A piece of a white face lies in one region. -/
theorem regionAt_of_faceStep {g g' : S.Gap} (h : S.FaceStep g g') :
    S.regionAt g = S.regionAt g' :=
  Quotient.sound (.rel _ _ (.inl h))

/-- A piece of a black face lies in one region. -/
theorem regionAt_of_holeStep {g g' : S.Gap} (h : S.HoleStep g g') :
    S.regionAt g = S.regionAt g' :=
  Quotient.sound (.rel _ _ (.inr (.inl h)))

/-- Sides that meet lie in one region. -/
theorem regionAt_of_topGlue {g g' : S.Gap} (h : S.TopGlue g g') :
    S.regionAt g = S.regionAt g' :=
  Quotient.sound (.rel _ _ (.inr (.inr h)))

/-- The two sides of an edge between two points lie in one region. -/
theorem regionAt_rung {e : C × Bool} {i : Fin (S.numLetters e + 1)} {j : Fin (S.numEnds e + 1)}
    (h0 : S.listLength e ≠ 0) (h : (j : ℕ) + (if S.band e.1 then 1 else 0) = i + 1) :
    S.regionAt (.blackSide e i) = S.regionAt (.whiteSide e j) :=
  S.regionAt_of_topGlue (.rung e i j h0 h)

/-- The two sides of an edge at its under end lie in one region. -/
theorem regionAt_last (e : C × Bool) :
    S.regionAt (.blackSide e (Fin.last _)) = S.regionAt (.whiteSide e (Fin.last _)) :=
  S.regionAt_of_topGlue (.last e)

/-- Over an open crossing the first gaps on the two sides of a curve. -/
theorem regionAt_startTarget (e : C × Bool) (hb : S.band e.1 = false) :
    S.regionAt (S.startTarget e).1 = S.regionAt (.whiteSide e 0) := by
  have hover : S.regionAt (.whiteSide e 0) = S.regionAt (.blackSide (Frame.flip e) 0) := by
    rw [← S.whiteSide_flip_flip e]
    exact S.regionAt_of_topGlue (.over (Frame.flip e))
  rw [hover]
  unfold Marks.startTarget
  split <;> rename_i h
  · rfl
  · refine (S.regionAt_rung ?_ ?_).symm
    · rw [S.listLength_open (show S.band (Frame.flip e).1 = false from hb)]; exact h
    · simp [hb]

/-- Turning from a white side stays in its region. -/
theorem regionAt_whiteTurn (e : C × Bool) (j : Fin (S.numEnds e + 1)) :
    S.regionAt (S.whiteTurn e j).1 = S.regionAt (.whiteSide e j) := by
  unfold Marks.whiteTurn
  split_ifs with hb hj h0
  · refine S.regionAt_rung (by rw [S.listLength_band hb]; omega) ?_
    simp [hb]
  · obtain rfl : j = Fin.last _ := Fin.ext (by simp [h0, hj])
    exact S.regionAt_last e
  · obtain rfl : j = 0 := Fin.ext hj
    exact S.regionAt_startTarget e (eq_false_of_ne_true hb)
  · refine S.regionAt_rung ?_ ?_
    · have := j.isLt
      rw [S.listLength_open (eq_false_of_ne_true hb)]; omega
    · simp [hb]; omega

/-- Turning from a black side stays in its region. -/
theorem regionAt_blackTurn (e : C × Bool) (i : Fin (S.numLetters e + 1)) :
    S.regionAt (S.blackTurn e i).1 = S.regionAt (.blackSide e i) := by
  unfold Marks.blackTurn
  split_ifs with hi hb h0
  · obtain rfl : i = 0 := Fin.ext hi
    exact S.regionAt_of_topGlue (.over e)
  · refine (S.regionAt_rung (by rw [S.listLength_band hb]; omega) ?_).symm
    simp [hb]
  · have hl := S.numLetters_of_open (eq_false_of_ne_true hb)
    rw [if_pos h0] at hl
    obtain rfl : i = Fin.last _ := Fin.ext (by simp [hl]; omega)
    rw [S.regionAt_startTarget e (eq_false_of_ne_true hb), S.regionAt_last e]
    exact congrArg S.regionAt (by simp [Fin.ext_iff, h0])
  · refine (S.regionAt_rung ?_ ?_).symm
    · rw [S.listLength_open (eq_false_of_ne_true hb)]; exact h0
    · simp [hb]

/-- Turns stay in their region. -/
theorem regionAt_rotation : ∀ h, S.regionAt (S.rotation h).1 = S.regionAt h.1 := by
  rintro ⟨g, b⟩
  rcases g with ⟨k, i⟩ | ⟨e, j⟩ | ⟨e, i⟩ <;> cases b <;> simp only [rotation]
  · induction i using Fin.cases with
    | zero => simpa using (S.regionAt_of_holeStep (.inl (.over k))).symm
    | succ i =>
      simpa [Marks.holeBefore] using
        (S.regionAt_of_holeStep (.inr ⟨.inr ⟨k, i⟩, rfl, rfl⟩)).symm
  · induction i using Fin.lastCases with
    | last => simpa using (S.regionAt_of_faceStep (.inl (.under k))).symm
    | cast i =>
      simpa [Marks.faceBefore] using
        (S.regionAt_of_faceStep (.inr ⟨.inr ⟨k, i⟩, rfl, rfl⟩)).symm
  · exact S.regionAt_whiteTurn e j
  · induction j using Fin.cases with
    | zero =>
      have := S.regionAt_of_faceStep (.inl (.over (Frame.flip e)))
      rw [S.whiteSide_flip_flip] at this
      simpa using this.symm
    | succ j =>
      simpa [Marks.faceBefore] using
        (S.regionAt_of_faceStep (.inr ⟨.inl ⟨e, j⟩, rfl, rfl⟩)).symm
  · induction i using Fin.lastCases with
    | last => simpa using (S.regionAt_of_holeStep (.inl (.under e))).symm
    | cast i =>
      simpa [Marks.holeBefore] using
        (S.regionAt_of_holeStep (.inr ⟨.inl ⟨e, i⟩, rfl, rfl⟩)).symm
  · exact S.regionAt_blackTurn e i

/-- The region beyond an item is that before the item linked to it. -/
theorem regionAt_after (x : S.SideItem) :
    S.regionAt (S.after x) = S.regionAt (S.before (S.link x)) := by
  have hw : ∀ e j, S.regionAt (S.whiteTurn e j).1 = S.regionAt (.whiteSide e j) :=
    S.regionAt_whiteTurn
  rcases x with (⟨e, j⟩ | v) | (⟨e, i⟩ | v) <;> rw [Marks.link_apply]
  · rcases (S.band e.1).eq_false_or_eq_true.symm with hb | hb
    · by_cases hj : (j : ℕ) = 0
      · rw [S.linkFun_inl_of_zero j hb hj]
        refine Eq.trans ?_ (Eq.trans (S.regionAt_startTarget e hb).symm ?_)
        · exact congrArg S.regionAt (by simp [Marks.after, Marks.faceAfter, Fin.ext_iff, hj])
        · unfold Marks.startTarget Marks.firstItem
          split <;> rename_i h
          · rfl
          · rfl
      · obtain ⟨i, hi, h⟩ := S.linkFun_inl_of_ne j hb hj
        rw [h]
        refine (S.regionAt_rung ?_ ?_).symm
        · rw [S.listLength_open hb]; have := j.isLt; omega
        · simp [hb, hi]
    · rw [S.linkFun_inl_of_band j hb]
      refine (S.regionAt_rung (by rw [S.listLength_band hb]; omega) ?_).symm
      simp [hb]
  · rfl
  · rcases (S.band e.1).eq_false_or_eq_true.symm with hb | hb
    · by_cases h0 : S.numEnds e = 0
      · rw [S.linkFun_inr_of_empty i hb h0]
        have hl := S.numLetters_of_open hb
        rw [if_pos h0] at hl
        have hi : (Marks.Gap.blackSide e i.succ : S.Gap) = .blackSide e (Fin.last _) := by
          simp [Fin.ext_iff, hl]
          omega
        refine Eq.trans ?_ (Eq.trans (S.regionAt_startTarget e hb).symm ?_)
        · show S.regionAt (.blackSide e i.succ) = _
          rw [hi, S.regionAt_last e]
          exact congrArg S.regionAt (by simp [Fin.ext_iff, h0])
        · unfold Marks.startTarget Marks.firstItem
          split <;> rename_i h
          · rfl
          · rfl
      · obtain ⟨j, hj, h⟩ := S.linkFun_inr_of_ne i hb h0
        rw [h]
        refine S.regionAt_rung ?_ ?_
        · rwa [S.listLength_open hb]
        · simp [hb, hj]
    · rw [S.linkFun_inr_of_band i hb]
      refine S.regionAt_rung (by rw [S.listLength_band hb]; omega) ?_
      simp [hb]
  · rfl

/-- The gap before an item and that after its chord partner lie in one region. -/
theorem regionAt_before_chord (x : S.SideItem) :
    S.regionAt (S.before x) = S.regionAt (S.after (S.chord x)) := by
  rcases x with p | q
  · exact S.regionAt_of_faceStep (.inr ⟨p, rfl, rfl⟩)
  · exact S.regionAt_of_holeStep (.inr ⟨q, rfl, rfl⟩)

/-- The region on which a side of a curve lies. -/
def sideRegion : S.CurveSide → S.TopRegion :=
  Quotient.lift (fun x => S.regionAt (S.before x)) (by
    have hstep : ∀ x, S.regionAt (S.before ((S.link * S.chord) x)) = S.regionAt (S.before x) :=
      fun x => by rw [S.regionAt_before_chord x, S.regionAt_after]; rfl
    rintro x _ ⟨i, rfl⟩
    induction i using Int.induction_on generalizing x with
    | zero => rfl
    | succ j ih => rw [zpow_add_one, Perm.mul_apply, ← ih, hstep]
    | pred j ih =>
      rw [zpow_sub_one, Perm.mul_apply, ← ih]
      conv_lhs => rw [← show (S.link * S.chord) ((S.link * S.chord)⁻¹ x) = x from
        (S.link * S.chord).apply_symm_apply x, hstep])

/-- A side of a curve lies in the region before each of its items. -/
theorem sideRegion_mk (x : S.SideItem) : S.sideRegion ⟦x⟧ = S.regionAt (S.before x) := rfl

/-- A gap at a triangle. -/
def seamGap : S.Seam → S.Gap
  | (k, false) => .corner k 0
  | (k, true) => .corner k (Fin.last _)

/-- The region of a triangle or of a side of a curve. -/
def faceRegion : S.Seam ⊕ S.CurveSide → S.TopRegion :=
  Sum.elim (fun s => S.regionAt (S.seamGap s)) S.sideRegion

/-- The triangle or side of a curve beside an end of a gap. -/
def sideLabel (h : S.Gap × Bool) : S.Seam ⊕ S.CurveSide :=
  (S.label h).map id (Quotient.mk _)

/-- A label of an item stands for the side of the item. -/
theorem sideLabel_before (x : S.SideItem) :
    S.sideLabel (S.before x, S.sideEnd x) = .inr ⟦x⟧ := by
  rw [sideLabel, S.label_before]
  rfl

/-- The label of a gap lies in the region of the gap. -/
theorem faceRegion_gapLabel : ∀ g,
    S.faceRegion ((S.gapLabel g).map id (Quotient.mk _)) = S.regionAt g := by
  rintro (⟨k, i⟩ | ⟨e, j⟩ | ⟨e, i⟩)
  · induction i using Fin.lastCases <;>
      simp [Marks.gapLabel, faceRegion, sideRegion_mk, seamGap, Marks.before,
        Marks.faceBefore]
  · induction j using Fin.cases with
    | zero =>
      have h := S.regionAt_of_faceStep (.inl (.over (Frame.flip e)))
      rw [S.whiteSide_flip_flip] at h
      exact h.symm
    | succ j =>
      simp [Marks.gapLabel, Marks.whiteLabel, faceRegion, sideRegion_mk, Marks.before,
        Marks.faceBefore]
  · induction i using Fin.lastCases with
    | last =>
      have h := S.regionAt_of_holeStep (.inl (.under e))
      simpa [Marks.gapLabel, Marks.blackLabel, faceRegion, seamGap] using h.symm
    | cast i =>
      simp [Marks.gapLabel, Marks.blackLabel, faceRegion, sideRegion_mk, Marks.before,
        Marks.holeBefore]

/-- The triangle or side beside an end of a gap lies in the region of the gap. -/
theorem faceRegion_sideLabel : ∀ h, S.faceRegion (S.sideLabel h) = S.regionAt h.1 := by
  rintro ⟨g, b⟩
  rcases g with ⟨k, i⟩ | ⟨e, j⟩ | ⟨e, i⟩ <;> cases b
  · induction i using Fin.cases <;>
      simp [sideLabel, Marks.label, faceRegion, sideRegion_mk, seamGap, Marks.before,
        Marks.holeBefore]
  · exact S.faceRegion_gapLabel (.corner k i)
  · exact (S.faceRegion_gapLabel _).trans (S.regionAt_whiteTurn e j)
  · exact S.faceRegion_gapLabel (.whiteSide e j)
  · exact S.faceRegion_gapLabel (.blackSide e i)
  · exact (S.faceRegion_gapLabel _).trans (S.regionAt_blackTurn e i)

/-- Going on from a turn keeps the triangle or side. -/
theorem sideLabel_rotation : ∀ h : S.Gap × Bool,
    S.sideLabel ((S.rotation h).1, !(S.rotation h).2) = S.sideLabel h := by
  have hchord : ∀ x, S.sideLabel ((S.rotation (S.before x, S.sideEnd x)).1,
      !(S.rotation (S.before x, S.sideEnd x)).2) = S.sideLabel (S.before x, S.sideEnd x) := by
    intro x
    rw [S.sideLabel_before, S.rotation_before, sideLabel, S.label_after]
    exact congrArg Sum.inr (Quotient.sound (Perm.SameCycle.symm ⟨1, rfl⟩))
  have hstart : ∀ e, S.label ((S.startTarget e).1, !(S.startTarget e).2) =
      S.gapLabel (S.startTarget e).1 := by
    intro e
    unfold Marks.startTarget
    split <;> rfl
  have hwhite : ∀ e j, S.label ((S.whiteTurn e j).1, !(S.whiteTurn e j).2) =
      S.gapLabel (S.whiteTurn e j).1 := by
    intro e j
    unfold Marks.whiteTurn
    split_ifs <;> first | rfl | exact hstart e
  have hblack : ∀ e i, S.label ((S.blackTurn e i).1, !(S.blackTurn e i).2) =
      S.gapLabel (S.blackTurn e i).1 := by
    intro e i
    unfold Marks.blackTurn
    split_ifs <;> first | rfl | exact hstart e
  rintro ⟨g, b⟩
  rcases g with ⟨k, i⟩ | ⟨e, j⟩ | ⟨e, i⟩ <;> cases b
  · induction i using Fin.cases with
    | zero =>
      simp only [rotation, sideLabel, Fin.cases_zero, Bool.not_false, Marks.label,
        Marks.blackTurn, Fin.val_zero, if_true, Marks.gapLabel, Marks.whiteLabel, Frame.flip_flip]
    | succ i => exact hchord (.inr (.inr ⟨k, i⟩))
  · induction i using Fin.lastCases with
    | last =>
      simp [rotation, sideLabel, Marks.label, Marks.gapLabel, S.whiteTurn_last, Marks.blackLabel]
    | cast i => exact hchord (.inl (.inr ⟨k, i⟩))
  · exact congrArg (Sum.map id (Quotient.mk _)) (hwhite e j)
  · induction j using Fin.cases with
    | zero =>
      simp only [rotation, sideLabel, Fin.cases_zero, Bool.not_true, Marks.label, Marks.whiteLabel]
    | succ j => exact hchord (.inl (.inl ⟨e, j⟩))
  · induction i using Fin.lastCases with
    | last => simp [rotation, sideLabel, Marks.label, Marks.gapLabel, Marks.blackLabel]
    | cast i => exact hchord (.inr (.inl ⟨e, i⟩))
  · exact congrArg (Sum.map id (Quotient.mk _)) (hblack e i)

/-- The piece at the gap after a point of a white face. -/
theorem vertex_faceAfter (p : S.FaceItem) :
    S.vertex (S.faceAfter p, true) =
      .inl ⟦⟨S.faceAfter p, Marks.isFaceGap_faceAfter _ p⟩⟧ := by
  rcases p with p | v <;> rfl

/-- The piece at the gap after a point of a black face. -/
theorem vertex_holeAfter (q : S.HoleItem) :
    S.vertex (S.holeAfter q, false) =
      .inr (.inl ⟦⟨S.holeAfter q, Marks.isHoleGap_holeAfter _ q⟩⟧) := by
  rcases q with q | v <;> rfl

/-- The cluster reached over an open crossing. -/
theorem vertex_startTarget (e : C × Bool) (hb : S.band e.1 = false) :
    S.vertex (S.startTarget e) = .inr (.inr (.inr (.inr ⟨Frame.flip e, hb⟩))) := by
  have hb' : S.band (Frame.flip e).1 = false := hb
  unfold Marks.startTarget
  split
  · show Sum.inr (Sum.inr (S.blackCluster _ 0)) = _
    rw [Marks.blackCluster, dif_neg (Bool.not_eq_true _ ▸ hb'), dif_pos (Fin.val_zero _)]
  · show Sum.inr (Sum.inr (S.whiteCluster _ _)) = _
    rw [Marks.whiteCluster, dif_neg (Bool.not_eq_true _ ▸ hb'), dif_neg Nat.one_ne_zero,
      dif_pos rfl]

/-- Turns keep the piece or cluster. -/
theorem vertex_rotation : ∀ h, S.vertex (S.rotation h) = S.vertex h := by
  rintro ⟨g, b⟩
  rcases g with ⟨k, i⟩ | ⟨e, j⟩ | ⟨e, i⟩ <;> cases b <;> simp only [rotation]
  · induction i using Fin.cases with
    | zero =>
      simp only [Fin.cases_zero]
      exact congrArg (Sum.inr ∘ Sum.inl)
        (Quotient.sound (Relation.EqvGen.symm _ _ (.rel _ _ (.inl (.over k)))))
    | succ i =>
      rw [Fin.cases_succ, vertex_holeAfter]
      exact congrArg (Sum.inr ∘ Sum.inl) (Quotient.sound
        (Relation.EqvGen.symm _ _ (.rel _ _ (.inr ⟨.inr ⟨k, i⟩, rfl, rfl⟩))))
  · induction i using Fin.lastCases with
    | last =>
      simp only [Fin.lastCases_last]
      exact congrArg Sum.inl
        (Quotient.sound (Relation.EqvGen.symm _ _ (.rel _ _ (.inl (.under k)))))
    | cast i =>
      rw [Fin.lastCases_castSucc, vertex_faceAfter]
      exact congrArg Sum.inl (Quotient.sound
        (Relation.EqvGen.symm _ _ (.rel _ _ (.inr ⟨.inr ⟨k, i⟩, rfl, rfl⟩))))
  · show S.vertex (S.whiteTurn e j) = .inr (.inr (S.whiteCluster e j))
    unfold Marks.whiteTurn
    split_ifs with hb hj h0
    · show Sum.inr (Sum.inr (S.blackCluster _ _)) = _
      by_cases hj : (j : ℕ) = 0 <;> simp [Marks.blackCluster, Marks.whiteCluster, hb, hj]
    · have hl := S.numLetters_of_open (eq_false_of_ne_true hb)
      rw [if_pos h0] at hl
      show Sum.inr (Sum.inr (S.blackCluster _ _)) = _
      simp [Marks.blackCluster, Marks.whiteCluster, hb, hj, h0, hl]
    · rw [S.vertex_startTarget e (eq_false_of_ne_true hb)]
      simp [Marks.whiteCluster, hb, hj]
    · have := j.isLt
      show Sum.inr (Sum.inr (S.blackCluster _ _)) = _
      by_cases hj1 : (j : ℕ) = 1
      · simp [Marks.blackCluster, Marks.whiteCluster, hb, hj1]
      · simp [Marks.blackCluster, Marks.whiteCluster, hb, hj, hj1,
          show (j : ℕ) - 1 ≠ 0 by omega, show S.numEnds e ≠ 0 by omega, Fin.ext_iff]
        omega
  · induction j using Fin.cases with
    | zero =>
      simp only [Fin.cases_zero]
      refine congrArg Sum.inl (Quotient.sound (Relation.EqvGen.symm _ _ (.rel _ _ (.inl ?_))))
      have h := Marks.FaceSeam.over (S := S.toMarks) (Frame.flip e)
      rwa [S.whiteSide_flip_flip] at h
    | succ j =>
      rw [Fin.cases_succ, vertex_faceAfter]
      exact congrArg Sum.inl (Quotient.sound
        (Relation.EqvGen.symm _ _ (.rel _ _ (.inr ⟨.inl ⟨e, j⟩, rfl, rfl⟩))))
  · induction i using Fin.lastCases with
    | last =>
      simp only [Fin.lastCases_last]
      exact congrArg (Sum.inr ∘ Sum.inl)
        (Quotient.sound (Relation.EqvGen.symm _ _ (.rel _ _ (.inl (.under e)))))
    | cast i =>
      rw [Fin.lastCases_castSucc, vertex_holeAfter]
      exact congrArg (Sum.inr ∘ Sum.inl) (Quotient.sound
        (Relation.EqvGen.symm _ _ (.rel _ _ (.inr ⟨.inl ⟨e, i⟩, rfl, rfl⟩))))
  · show S.vertex (S.blackTurn e i) = .inr (.inr (S.blackCluster e i))
    unfold Marks.blackTurn
    split_ifs with hi hb h0
    · show Sum.inr (Sum.inr (S.whiteCluster _ _)) = _
      rcases (S.band e.1).eq_false_or_eq_true.symm with hb | hb <;>
        simp [Marks.blackCluster, Marks.whiteCluster, hb, hi]
    · show Sum.inr (Sum.inr (S.whiteCluster _ _)) = _
      simp [Marks.blackCluster, Marks.whiteCluster, hb, hi]
    · rw [S.vertex_startTarget e (eq_false_of_ne_true hb)]
      simp [Marks.blackCluster, hb, hi, h0]
    · show Sum.inr (Sum.inr (S.whiteCluster _ _)) = _
      simp [Marks.blackCluster, Marks.whiteCluster, hb, hi, h0]

/-- The region of a piece or cluster. -/
def vertexRegion : S.Vertex → S.TopRegion :=
  Sum.elim (Quotient.lift (fun g => S.regionAt g.1) fun _ _ h =>
      Setoid.eqvGen_le (s := Setoid.ker fun g : {g // S.IsFaceGap g} => S.regionAt g.1)
        (fun _ _ h => S.regionAt_of_faceStep h) h) <|
    Sum.elim (Quotient.lift (fun g => S.regionAt g.1) fun _ _ h =>
      Setoid.eqvGen_le (s := Setoid.ker fun g : {g // S.IsHoleGap g} => S.regionAt g.1)
        (fun _ _ h => S.regionAt_of_holeStep h) h)
      fun c => S.regionAt (S.clusterGap c)

end State

end Canon.Flyping
