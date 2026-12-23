import Canon.Other.Proofs.Lemmas.Knot.Flyping.SideItem

/-!
# The upper sphere as a map

Each gap joins two pieces: a corner a white to a black piece, the side of an edge a piece to a
cluster of sides that meet at a point of the link, away from the curves. The pieces and clusters
are the vertices of a map with an edge for each gap. Its faces are the triangles at the two ends
of each corner and the sides of the curves.
-/

namespace Canon.Flyping

variable {C : Type*} {F : Frame C}

namespace Marks

variable (S : Marks F)

/-- The gaps, by the kind of side they lie on. -/
def gapEquiv : S.Gap ≃ ((k : C × Bool) × Fin (S.numEvents k.1 + 1)) ⊕
    ((e : C × Bool) × Fin (S.numEnds e + 1)) ⊕
      ((e : C × Bool) × Fin (S.numLetters e + 1)) where
  toFun
    | .corner k i => .inl ⟨k, i⟩
    | .whiteSide e i => .inr (.inl ⟨e, i⟩)
    | .blackSide e i => .inr (.inr ⟨e, i⟩)
  invFun
    | .inl ⟨k, i⟩ => .corner k i
    | .inr (.inl ⟨e, i⟩) => .whiteSide e i
    | .inr (.inr ⟨e, i⟩) => .blackSide e i
  left_inv g := by cases g <;> rfl
  right_inv x := by rcases x with x | x | x <;> rfl

/-- Behind the curve over an open crossing, the side next in the cluster at the first point. -/
def startTarget (k : C × Bool) : S.Gap × Bool :=
  if h : S.numEnds (Frame.flip k) = 0 then (.blackSide (Frame.flip k) 0, true)
  else (.whiteSide (Frame.flip k) ⟨1, by omega⟩, false)

/-- The side after the white side of an edge going round its cluster. -/
def whiteTurn (e : C × Bool) (j : Fin (S.numEnds e + 1)) : S.Gap × Bool :=
  if hb : S.band e.1 = true then
    (.blackSide e (j.cast (by rw [S.numLetters_of_band hb])), true)
  else if hj : (j : ℕ) = 0 then
    if S.numEnds e = 0 then (.blackSide e (Fin.last _), true) else S.startTarget e
  else (.blackSide e ⟨j - 1, by
    have := j.isLt
    rw [S.numLetters_of_open (eq_false_of_ne_true hb), if_neg (by omega)]
    omega⟩, true)

/-- The side after the black side of an edge going round its cluster. -/
def blackTurn (e : C × Bool) (i : Fin (S.numLetters e + 1)) : S.Gap × Bool :=
  if (i : ℕ) = 0 then (.whiteSide (Frame.flip e) 0, false)
  else if hb : S.band e.1 = true then
    (.whiteSide e (i.cast (by rw [S.numLetters_of_band hb])), false)
  else if h0 : S.numEnds e = 0 then S.startTarget e
  else (.whiteSide e ⟨i + 1, by
    have := i.isLt
    have hl := S.numLetters_of_open (eq_false_of_ne_true hb)
    rw [if_neg h0] at hl
    omega⟩, false)

/-- Exchanging twice gives back the first gap on a white side. -/
theorem whiteSide_flip_flip (e : C × Bool) :
    (Gap.whiteSide (Frame.flip (Frame.flip e)) 0 : S.Gap) = .whiteSide e 0 := by
  have : ∀ e' (_ : e' = e), (Gap.whiteSide e' 0 : S.Gap) = .whiteSide e 0 := by rintro _ rfl; rfl
  exact this _ (Frame.flip_flip e)

/-- Exchanging twice gives back the first gap of a corner. -/
theorem corner_flip_flip (k : C × Bool) :
    (Gap.corner (Frame.flip (Frame.flip k)) 0 : S.Gap) = .corner k 0 := by
  have : ∀ k' (_ : k' = k), (Gap.corner k' 0 : S.Gap) = .corner k 0 := by rintro _ rfl; rfl
  exact this _ (Frame.flip_flip k)

/-- Going back and forth gives back the last gap of a corner. -/
theorem corner_under_symm (k : C × Bool) :
    (Gap.corner (F.under (F.under.symm k)) (Fin.last _) : S.Gap) = .corner k (Fin.last _) := by
  have : ∀ k' (_ : k' = k),
      (Gap.corner k' (Fin.last _) : S.Gap) = .corner k (Fin.last _) := by rintro _ rfl; rfl
  exact this _ (F.under.apply_symm_apply k)

/-- Going forth and back gives back the last gap on a white side. -/
theorem whiteSide_symm_under (e : C × Bool) :
    (Gap.whiteSide (F.under.symm (F.under e)) (Fin.last _) : S.Gap) =
      .whiteSide e (Fin.last _) := by
  have : ∀ e' (_ : e' = e),
      (Gap.whiteSide e' (Fin.last _) : S.Gap) = .whiteSide e (Fin.last _) := by rintro _ rfl; rfl
  exact this _ (F.under.symm_apply_apply e)

/-- At the under end the white side turns to the black side. -/
theorem whiteTurn_last (e : C × Bool) :
    S.whiteTurn e (Fin.last _) = (.blackSide e (Fin.last _), true) := by
  unfold whiteTurn
  split <;> rename_i hb
  · simp
  · have hl := S.numLetters_of_open (eq_false_of_ne_true hb)
    by_cases h0 : S.numEnds e = 0
    · simp [h0]
    · rw [if_neg h0] at hl
      simp [Fin.ext_iff, h0, hl]

/-- The two ends of each end of a corner: the triangles of the map. -/
abbrev Seam (_ : Marks F) : Type _ := (C × Bool) × Bool

/-- What the turn at the white piece beside a gap on a white side leads past. -/
def whiteLabel (e : C × Bool) (j : Fin (S.numEnds e + 1)) : S.Seam ⊕ S.SideItem :=
  j.cases (.inl (Frame.flip e, false)) fun j => .inr (.inl (.inl ⟨e, j⟩))

/-- What the turn at the black piece beside a gap on a black side leads past. -/
def blackLabel (e : C × Bool) (i : Fin (S.numLetters e + 1)) : S.Seam ⊕ S.SideItem :=
  Fin.lastCases (.inl (F.under e, true)) (fun i => .inr (.inr (.inl ⟨e, i⟩))) i

/-- What the turn in the white piece at a gap, or for a black side in the black one, leads past. -/
def gapLabel : S.Gap → S.Seam ⊕ S.SideItem
  | .corner k i => Fin.lastCases (.inl (k, true)) (fun i => .inr (.inl (.inr ⟨k, i⟩))) i
  | .whiteSide e j => S.whiteLabel e j
  | .blackSide e i => S.blackLabel e i

/-- What the turn at an end of a gap leads past; a turn in a cluster leads to the label of the
side it reaches. -/
def label : S.Gap × Bool → S.Seam ⊕ S.SideItem
  | (.corner k i, true) => S.gapLabel (.corner k i)
  | (.corner k i, false) => i.cases (.inl (k, false)) fun i => .inr (.inr (.inr ⟨k, i⟩))
  | (.whiteSide e j, true) => S.whiteLabel e j
  | (.whiteSide e j, false) => S.gapLabel (S.whiteTurn e j).1
  | (.blackSide e i, true) => S.gapLabel (S.blackTurn e i).1
  | (.blackSide e i, false) => S.blackLabel e i

/-- The end of a gap in the face that an item lies in. -/
def sideEnd : S.SideItem → Bool := Sum.elim (fun _ => true) fun _ => false

/-- Over an open crossing the turn leads past the first item of the other edge. -/
theorem gapLabel_startTarget (k : C × Bool) (hb : S.band k.1 = false) :
    S.gapLabel (S.startTarget k).1 = .inr (S.firstItem (Frame.flip k) hb) := by
  unfold startTarget
  split <;> rename_i h
  · have hl : S.numLetters (Frame.flip k) = 1 := by
      rw [S.numLetters_of_open (show S.band (Frame.flip k).1 = false from hb), if_pos h]
    simp only [firstItem, h, dite_true]
    show S.blackLabel _ _ = _
    rw [blackLabel, show (0 : Fin (S.numLetters (Frame.flip k) + 1)) =
      Fin.castSucc ⟨0, by omega⟩ from rfl, Fin.lastCases_castSucc]
  · simp only [firstItem, h, dite_false]
    show S.whiteLabel _ _ = _
    rw [whiteLabel, show (⟨1, _⟩ : Fin (S.numEnds (Frame.flip k) + 1)) =
      Fin.succ ⟨0, Nat.pos_of_ne_zero h⟩ from rfl, Fin.cases_succ]

/-- Beyond the gap after an item the turn leads past the item linked to it. -/
theorem label_after : ∀ x : S.SideItem,
    S.label (S.after x, !S.sideEnd x) = .inr (S.linkFun x) := by
  rintro ((⟨e, j⟩ | v) | (⟨e, i⟩ | v))
  · show S.gapLabel (S.whiteTurn e j.castSucc).1 = _
    unfold whiteTurn
    rcases (S.band e.1).eq_false_or_eq_true.symm with hb | hb
    · simp only [hb, Bool.false_eq_true, dite_false, Fin.val_castSucc]
      by_cases hj : (j : ℕ) = 0
      · rw [dif_pos hj, if_neg (fun h => by have := j.isLt; omega), S.linkFun_inl_of_zero j hb hj]
        exact S.gapLabel_startTarget e hb
      · obtain ⟨i, hi, h⟩ := S.linkFun_inl_of_ne j hb hj
        rw [dif_neg hj, h]
        show S.blackLabel e _ = _
        rw [blackLabel, show (⟨(j : ℕ) - 1, _⟩ : Fin (S.numLetters e + 1)) = i.castSucc from
          Fin.ext (by simp; omega), Fin.lastCases_castSucc]
    · rw [dif_pos hb, S.linkFun_inl_of_band j hb]
      show S.blackLabel e _ = _
      rw [blackLabel, show (j.castSucc.cast _ : Fin (S.numLetters e + 1)) =
        (j.cast (S.numLetters_of_band hb).symm).castSucc from rfl, Fin.lastCases_castSucc]
  · simp [label, after, sideEnd, faceAfter, linkFun]
  · show S.gapLabel (S.blackTurn e i.succ).1 = _
    unfold blackTurn
    rw [if_neg (by simp)]
    rcases (S.band e.1).eq_false_or_eq_true.symm with hb | hb
    · simp only [hb, Bool.false_eq_true, dite_false, Fin.val_succ]
      by_cases h0 : S.numEnds e = 0
      · rw [dif_pos h0, S.linkFun_inr_of_empty i hb h0]
        exact S.gapLabel_startTarget e hb
      · obtain ⟨j, hj, h⟩ := S.linkFun_inr_of_ne i hb h0
        rw [dif_neg h0, h]
        show S.whiteLabel e _ = _
        rw [whiteLabel, show (⟨(i : ℕ) + 1 + 1, _⟩ : Fin (S.numEnds e + 1)) = j.succ from
          Fin.ext (by simp; omega), Fin.cases_succ]
    · rw [dif_pos hb, S.linkFun_inr_of_band i hb]
      show S.whiteLabel e _ = _
      rw [whiteLabel, show (i.succ.cast _ : Fin (S.numEnds e + 1)) =
        (i.cast (S.numLetters_of_band hb)).succ from rfl, Fin.cases_succ]
  · simp [label, gapLabel, after, sideEnd, holeAfter, linkFun]

/-- At the gap before an item the turn leads past that item. -/
theorem label_before : ∀ x : S.SideItem, S.label (S.before x, S.sideEnd x) = .inr x := by
  rintro ((⟨e, j⟩ | v) | (⟨e, i⟩ | v)) <;>
    simp [label, gapLabel, whiteLabel, blackLabel, before, sideEnd, faceBefore, holeBefore]

/-- The clusters: pairs of sides along the edges, one at each band and one at each start of an
edge at an open crossing. -/
abbrev Cluster : Type _ :=
  ((e : C × Bool) × Fin (S.listLength e - 1)) ⊕
    {c : C // S.band c = true} ⊕ {k : C × Bool // S.band k.1 = false}

/-- The cluster at a gap on a white side. -/
def whiteCluster (e : C × Bool) (j : Fin (S.numEnds e + 1)) : S.Cluster :=
  if hb : S.band e.1 = true then
    if hj : (j : ℕ) = 0 then .inr (.inl ⟨e.1, hb⟩)
    else .inl ⟨e, ⟨j - 1, by have := j.isLt; rw [S.listLength_band hb]; omega⟩⟩
  else if hj₀ : (j : ℕ) = 0 then .inr (.inr ⟨Frame.flip e, eq_false_of_ne_true hb⟩)
  else if hj : (j : ℕ) = 1 then .inr (.inr ⟨e, eq_false_of_ne_true hb⟩)
  else .inl ⟨e, ⟨j - 2, by
    have := j.isLt
    rw [S.listLength_open (eq_false_of_ne_true hb)]
    omega⟩⟩

/-- The cluster at a gap on a black side. -/
def blackCluster (e : C × Bool) (i : Fin (S.numLetters e + 1)) : S.Cluster :=
  if hb : S.band e.1 = true then
    if hi : (i : ℕ) = 0 then .inr (.inl ⟨e.1, hb⟩)
    else .inl ⟨e, ⟨i - 1, by
      have := i.isLt
      have := S.numLetters_of_band hb
      rw [S.listLength_band hb]
      omega⟩⟩
  else if hi : (i : ℕ) = 0 then .inr (.inr ⟨e, eq_false_of_ne_true hb⟩)
  else if h0 : S.numEnds e = 0 then .inr (.inr ⟨Frame.flip e, eq_false_of_ne_true hb⟩)
  else .inl ⟨e, ⟨i - 1, by
    have := i.isLt
    have hl := S.numLetters_of_open (eq_false_of_ne_true hb)
    rw [if_neg h0] at hl
    rw [S.listLength_open (eq_false_of_ne_true hb)]
    omega⟩⟩

/-- A black side at each cluster. -/
def clusterGap : S.Cluster → S.Gap
  | .inl ⟨e, i⟩ => .blackSide e ⟨i + 1, by
      have := i.isLt
      unfold numLetters
      split <;> omega⟩
  | .inr (.inl c) => .blackSide (c.1, false) 0
  | .inr (.inr k) => .blackSide k.1 0

end Marks

namespace State

variable (S : State F)

/-- The pieces into which the chords cut the white faces. -/
abbrev FacePiece : Type _ :=
  Quotient (Relation.EqvGen.setoid fun g g' : {g : S.Gap // S.IsFaceGap g} => S.FaceStep g.1 g'.1)

/-- The pieces into which the chords cut the black faces. -/
abbrev HolePiece : Type _ :=
  Quotient (Relation.EqvGen.setoid fun g g' : {g : S.Gap // S.IsHoleGap g} => S.HoleStep g.1 g'.1)

/-- The pieces and clusters. -/
abbrev Vertex : Type _ := S.FacePiece ⊕ S.HolePiece ⊕ S.Cluster

/-- The turn round a piece or a cluster. -/
def rotation : S.Gap × Bool → S.Gap × Bool
  | (.corner k i, true) => Fin.lastCases (.whiteSide (F.under.symm k) (Fin.last _), true)
      (fun i => (S.faceAfter (S.faceMate (.inr ⟨k, i⟩)), true)) i
  | (.corner k i, false) => i.cases (.blackSide k 0, false)
      fun i => (S.holeAfter (S.holeMate (.inr ⟨k, i⟩)), false)
  | (.whiteSide e j, true) => j.cases (.corner (Frame.flip e) 0, true)
      fun j => (S.faceAfter (S.faceMate (.inl ⟨e, j⟩)), true)
  | (.whiteSide e j, false) => S.whiteTurn e j
  | (.blackSide e i, true) => S.blackTurn e i
  | (.blackSide e i, false) => Fin.lastCases (.corner (F.under e) (Fin.last _), false)
      (fun i => (S.holeAfter (S.holeMate (.inl ⟨e, i⟩)), false)) i

/-- The vertex at an end of a gap. -/
def vertex : S.Gap × Bool → S.Vertex
  | (.corner k i, true) => .inl ⟦⟨.corner k i, trivial⟩⟧
  | (.corner k i, false) => .inr (.inl ⟦⟨.corner k i, trivial⟩⟧)
  | (.whiteSide e j, true) => .inl ⟦⟨.whiteSide e j, trivial⟩⟧
  | (.whiteSide e j, false) => .inr (.inr (S.whiteCluster e j))
  | (.blackSide e i, true) => .inr (.inr (S.blackCluster e i))
  | (.blackSide e i, false) => .inr (.inl ⟦⟨.blackSide e i, trivial⟩⟧)

/-- The turn from the gap before an item leads to the gap after its partner. -/
theorem rotation_before : ∀ x : S.SideItem,
    S.rotation (S.before x, S.sideEnd x) = (S.after (S.chord x), S.sideEnd (S.chord x)) := by
  rintro ((⟨e, j⟩ | v) | (⟨e, i⟩ | v)) <;>
    simp [rotation, Marks.before, Marks.after, Marks.sideEnd, Marks.faceBefore, Marks.holeBefore]

/-- The turns reach every end of a gap. -/
theorem rotation_surjective : Function.Surjective S.rotation := by
  have hafter : ∀ x, ∃ y, S.rotation y = (S.after x, S.sideEnd x) := fun x =>
    ⟨_, (S.rotation_before (S.chord x)).trans (by rw [S.chord_chord])⟩
  rintro ⟨g, b⟩
  rcases g with ⟨k, i⟩ | ⟨e, j⟩ | ⟨e, i⟩ <;> cases b
  · induction i using Fin.lastCases with
    | last =>
      refine ⟨(.blackSide (F.under.symm k) (Fin.last _), false), ?_⟩
      simp only [rotation, Fin.lastCases_last, S.corner_under_symm]
    | cast i => exact hafter (.inr (.inr ⟨k, i⟩))
  · induction i using Fin.cases with
    | zero => exact ⟨(.whiteSide (Frame.flip k) 0, true), by
      simp only [rotation, Fin.cases_zero, S.corner_flip_flip]⟩
    | succ i => exact hafter (.inl (.inr ⟨k, i⟩))
  · cases hb : S.band e.1
    · by_cases hj : (j : ℕ) = 0
      · obtain rfl : j = 0 := Fin.ext hj
        exact ⟨(.blackSide (Frame.flip e) 0, true), by
          simp only [rotation, Marks.blackTurn, Fin.val_zero, if_true, S.whiteSide_flip_flip]⟩
      · by_cases hj1 : (j : ℕ) = 1
        · have hT : S.startTarget (Frame.flip e) = (.whiteSide e j, false) := by
            have := j.isLt
            unfold Marks.startTarget
            rw [dif_neg (by rw [Frame.flip_flip]; omega)]
            have : ∀ e' (h : e' = e) (hl : 1 < S.numEnds e' + 1),
                (Marks.Gap.whiteSide e' ⟨1, hl⟩ : S.Gap) = .whiteSide e j := by
              rintro e' rfl hl
              simp [Fin.ext_iff, hj1]
            exact congrArg (·, false) (this _ (Frame.flip_flip e) _)
          by_cases h0 : S.numEnds (Frame.flip e) = 0
          · refine ⟨(.blackSide (Frame.flip e) (Fin.last _), true), ?_⟩
            show S.blackTurn _ _ = _
            have hl := S.numLetters_of_open (show S.band (Frame.flip e).1 = false from hb)
            rw [if_pos h0] at hl
            rw [Marks.blackTurn, if_neg (by simp only [Fin.val_last]; omega),
              dif_neg (by simp [hb]), dif_pos h0, hT]
          · refine ⟨(.whiteSide (Frame.flip e) 0, false), ?_⟩
            show S.whiteTurn _ _ = _
            rw [Marks.whiteTurn, dif_neg (by simp [hb]), dif_pos (by simp), if_neg h0, hT]
        · have := j.isLt
          refine ⟨(.blackSide e ⟨j - 1, ?_⟩, true), ?_⟩
          · rw [S.numLetters_of_open hb, if_neg (by omega)]; omega
          · show S.blackTurn _ _ = _
            rw [Marks.blackTurn, if_neg (by simp only; omega), dif_neg (by simp [hb]),
              dif_neg (by omega)]
            simp [Fin.ext_iff]
            omega
    · by_cases hj : (j : ℕ) = 0
      · obtain rfl : j = 0 := Fin.ext hj
        exact ⟨(.blackSide (Frame.flip e) 0, true), by
          simp only [rotation, Marks.blackTurn, Fin.val_zero, if_true, S.whiteSide_flip_flip]⟩
      · refine ⟨(.blackSide e (j.cast (by rw [S.numLetters_of_band hb])), true), ?_⟩
        simp [rotation, Marks.blackTurn, hb, hj]
  · induction j using Fin.lastCases with
    | last =>
      refine ⟨(.corner (F.under e) (Fin.last _), true), ?_⟩
      simp only [rotation, Fin.lastCases_last, S.whiteSide_symm_under]
    | cast j => exact hafter (.inl (.inl ⟨e, j⟩))
  · induction i using Fin.cases with
    | zero => exact ⟨(.corner e 0, false), by simp [rotation]⟩
    | succ i => exact hafter (.inr (.inl ⟨e, i⟩))
  · cases hb : S.band e.1
    · by_cases h0 : S.numEnds e = 0
      · have hl := S.numLetters_of_open hb
        rw [if_pos h0] at hl
        rcases (show (i : ℕ) = 0 ∨ (i : ℕ) = 1 by omega) with hi | hi
        · have hT : S.startTarget (Frame.flip e) = (.blackSide e i, true) := by
            unfold Marks.startTarget
            rw [dif_pos (by rw [Frame.flip_flip, h0])]
            have : ∀ e' (h : e' = e), (Marks.Gap.blackSide e' 0 : S.Gap) = .blackSide e i := by
              rintro e' rfl
              simp [Fin.ext_iff, hi]
            exact congrArg (·, true) (this _ (Frame.flip_flip e))
          by_cases h1 : S.numEnds (Frame.flip e) = 0
          · refine ⟨(.blackSide (Frame.flip e) (Fin.last _), true), ?_⟩
            show S.blackTurn _ _ = _
            have hl' := S.numLetters_of_open (show S.band (Frame.flip e).1 = false from hb)
            rw [if_pos h1] at hl'
            rw [Marks.blackTurn, if_neg (by simp only [Fin.val_last]; omega),
              dif_neg (by simp [hb]), dif_pos h1, hT]
          · refine ⟨(.whiteSide (Frame.flip e) 0, false), ?_⟩
            show S.whiteTurn _ _ = _
            rw [Marks.whiteTurn, dif_neg (by simp [hb]), dif_pos (by simp), if_neg h1, hT]
        · refine ⟨(.whiteSide e (Fin.last _), false), ?_⟩
          show S.whiteTurn _ _ = _
          rw [S.whiteTurn_last]
          simp [Fin.ext_iff, hl, hi]
      · have := i.isLt
        have hl := S.numLetters_of_open hb
        rw [if_neg h0] at hl
        refine ⟨(.whiteSide e ⟨i + 1, by omega⟩, false), ?_⟩
        simp [rotation, Marks.whiteTurn, hb]
    · refine ⟨(.whiteSide e (i.cast (by rw [S.numLetters_of_band hb])), false), ?_⟩
      simp [rotation, Marks.whiteTurn, hb]

/-- The turns are a permutation. -/
theorem rotation_injective [Finite C] : Function.Injective S.rotation :=
  Finite.injective_iff_surjective.2 S.rotation_surjective

end State

end Canon.Flyping
