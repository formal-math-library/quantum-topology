/-
The chords of a regluing do not cross.
-/
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.ChordMarks

/-!
# The sides of a chord

Along the stack of a column the two layers of a regluing lie one above the other.  The marks of
one chord there are even round every curve between the arcs and the points, so colours of the
vertices of the face that differ along an edge by the ends of the chord extend to the intervals of
all other chords.  Along such a chord the colour is constant, and at its ends it is the number of
ends of the first chord below.  So no two chords separate each other.

## Main definitions

* `NormalSurfaces.Haken.Naming.Regluing.segmentColour`: the colour of an interval.

## Main results

* `NormalSurfaces.Haken.Naming.Regluing.segmentColour_eq_of_chord`: constant along other chords.
* `NormalSurfaces.Haken.Naming.Regluing.IsPairing.endsBelow_add_eq`: the two ends of a chord lie
  on one side of every other chord.
-/

open Equiv NormalSurface TetrahedralGluing

namespace NormalSurfaces.Haken

variable {τ : Type} {x : τ × Fin 10 → ℕ}

namespace Naming

variable {g : TetrahedralGluing τ}
  {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)} (N : Naming g hx)

namespace Regluing

variable {N} {u : τ → Fin 4 → ZMod 2} (R : N.Regluing u) {r : Bool × CellFlag x × ℕ}
  (hr : R.mem r.1 r.2 = true)

/-- A colour of the interval of a layer, read in a column, from colours of the corners. -/
noncomputable def columnColour (r : Bool × CellFlag x × ℕ) (β : Fin 4 → ZMod 2) (C : Column τ)
    (k h : ℕ) (ℓ : Bool) : ZMod 2 :=
  β C.edge.1.2.1 + intervalColour (R.positionMark r C) (N.columnTotal C) (N.arcPointNames C 0)
    k h (ℓ == R.copyAbove C k)

/-- The colour of an interval of a layer, read in the column of its flag. -/
noncomputable def segmentColour (r : Bool × CellFlag x × ℕ) (β : Fin 4 → ZMod 2)
    (s : Bool × CellFlag x × ℕ) : ZMod 2 :=
  R.columnColour r β (flagColumn s.2.1) s.2.1.index s.2.2 s.1

variable (hu : IsVertexColour g x u) {e : Perm R.Node} (he : R.IsPairing e)
variable {β : Fin 4 → ZMod 2} {n : R.Node}
  (hβ : ∀ C : Column τ, C.edge.1.1 = n.1.2.tetrahedron → C.face = n.1.2.face →
    β C.edge.1.2.1 + β C.edge.1.2.2 = R.endsBelow e n C (3 * edgeCount x C.edge))

include hu he hβ

/-- The marks along the arcs of a whole column are as many as the two ends there. -/
theorem pathParity_eq_add (C : Column τ) (ht : C.edge.1.1 = n.1.2.tetrahedron)
    (hf : C.face = n.1.2.face) :
    pathParity (layerSum (R.positionMark (R.nodeSeg n) C)) (N.arcPointNames C 0)
      (edgeCount x C.edge) = β C.edge.1.2.1 + β C.edge.1.2.2 := by
  have hW := R.isEvenAtCurves_positionMark (r := R.nodeSeg n) n.2 C
  have h := pathParity_add hW (N.count_arcPointNames C) 0 1 le_rfl
  rw [stripsBetween, Finset.sum_eq_zero fun c _ => if_pos
    (by rw [N.count_arcPointNames, N.count_arcPointNames])] at h
  rw [CharTwo.add_eq_zero.1 h, hβ C ht hf, R.endsBelow_eq_sum hu he n C, pathParity]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.1 hj
  rw [R.layerSum_positionMark _ C hj']
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [if_pos, layerMark, dif_pos hj']
  simp only [R.columnSlot_eq]
  split_ifs <;> omega

/-- **The colour of an unmarked interval does not depend on the column that it is read in.** -/
theorem segmentColour_columnRegion (C : Column τ) (ht : C.edge.1.1 = n.1.2.tetrahedron)
    (hf : C.face = n.1.2.face) {k h : ℕ} (hk : k < edgeCount x C.edge)
    (hh : N.ColumnSurrounds C 1 2 k h) {ℓ : Bool}
    (h0 : R.chordMark (R.nodeSeg n) (ℓ, N.columnRegion C k hk h) = 0) :
    R.segmentColour (R.nodeSeg n) β (ℓ, N.columnRegion C k hk h) =
      R.columnColour (R.nodeSeg n) β C k h ℓ := by
  by_cases hα : k < arcSum x (C.edge.1.1, C.face) C.edge.1.2.1
  · simp only [segmentColour, columnRegion, if_pos hα,
      flagAt_of_lt C.edge C.face C.face_ne_fst C.face_ne_snd k hk hα]
    rfl
  have h2T : h ≤ 2 * N.columnTotal C :=
    hh.2.trans (max_le (N.stackHeight_le C 1 hk) (N.stackHeight_le C 2 hk))
  have hk' : oppositeIndex (edgeCount x C.edge) k < edgeCount x C.reverse.edge :=
    (edgeCount_reverse x C.edge).symm ▸ (oppositeIndex_lt hk).1
  have hrev : R.segmentColour (R.nodeSeg n) β (ℓ, N.columnRegion C k hk h) =
      R.columnColour (R.nodeSeg n) β C.reverse (oppositeIndex (edgeCount x C.edge) k)
        (2 * N.columnTotal C - h) ℓ := by
    obtain ⟨h', e'⟩ := flagAt_of_not_lt C.edge C.face C.face_ne_fst C.face_ne_snd k hk hα
    simp only [segmentColour, columnRegion, if_neg hα, e']
    rfl
  rw [hrev, columnColour, columnColour, R.copyAbove_reverse hu C hk, N.columnTotal_reverse,
    show (ℓ == !R.copyAbove C k) = !(ℓ == R.copyAbove C k) by
      cases ℓ <;> cases R.copyAbove C k <;> rfl]
  have hop : ∀ j, edgeCount x C.edge - 1 - j = oppositeIndex (edgeCount x C.edge) j :=
    fun _ => rfl
  have hw : ∀ j h c, j < edgeCount x C.edge → h ≤ 2 * N.columnTotal C →
      R.positionMark (R.nodeSeg n) C.reverse (edgeCount x C.edge - 1 - j)
        (2 * N.columnTotal C - h) (!c) = R.positionMark (R.nodeSeg n) C j h c := by
    intro j h c hj hh
    have hj' : oppositeIndex (edgeCount x C.edge) j < edgeCount x C.reverse.edge :=
      (edgeCount_reverse x C.edge).symm ▸ (oppositeIndex_lt hj).1
    simp only [positionMark, layerMark, hop, dif_pos hj, dif_pos hj', R.copyAbove_reverse hu C hj,
      N.columnRegion_reverse C hj hj' hh]
    cases c <;> cases R.copyAbove C j <;> rfl
  have key := intervalColour_reverse (names := N.arcPointNames C) (a := 0) (a' := 1)
    (b := ℓ == R.copyAbove C k) (u' := N.arcPointNames C.reverse 0)
    (R.isEvenAtCurves_positionMark (r := R.nodeSeg n) n.2 C) (N.count_arcPointNames C) hk
    (fun j hj => edgeStack_reverse _ C.edge C.face C.face_ne_fst C.face_ne_snd hj) hh hw
    (by rw [positionMark, layer_position, layerMark, dif_pos hk]; exact h0)
  rw [hop, R.pathParity_eq_add hu he hβ C ht hf] at key
  show β C.edge.1.2.2 + _ = _
  rw [← key]
  generalize intervalColour _ _ _ _ _ _ = c
  generalize β C.edge.1.2.1 = p
  generalize β C.edge.1.2.2 = q
  revert c p q
  decide

omit he hβ hu

include hr in
/-- The interval next to an unmarked one in the same layer has the same colour. -/
theorem segmentColour_straight {φ : CellFlag x} {h : ℕ}
    (hp : CrossesSide φ N.arc N.point h) {ℓ : Bool} (ha : R.mem ℓ (φ, h) = true)
    (hb : R.mem ℓ (φ, h + 1) = true) (h0 : R.chordMark r (ℓ, φ, h) = 0) :
    R.segmentColour r β (ℓ, φ, h + 1) = R.segmentColour r β (ℓ, φ, h) := by
  have hk : φ.index < edgeCount x (flagColumn φ).edge := φ.index_lt_edgeCount
  have ht : N.IsTrace φ h := isTrace_of_crossesSide (a := 1) (b := 2) hp
  have hmid : ∀ {ℓ'}, jumpsIn (R.mem ℓ') (φ, h) →
      u φ.tetrahedron φ.corner + (φ.index + 1 : ℕ) + (h : ZMod 2) = R.side₀ := fun hj => by
    have e := R.middle _ (φ, h) ht hj
    rwa [middleColour_eq] at e
  have hmark : ∀ v ℓ', R.layerMark r (flagColumn φ) φ.index v ℓ' = R.chordMark r (ℓ', φ, v) :=
    fun v ℓ' => by rw [layerMark, dif_pos hk, N.columnRegion_flagColumn]
  have hnot : ¬ jumpsIn (R.mem ℓ) (φ, h) := fun hj => hj (ha.trans hb.symm)
  have hnext : R.chordMark r (ℓ, φ, h + 1) = 0 := R.chordMark_straight hr (p := (φ, h)) hp hnot ▸ h0
  -- the other layer
  have hother : R.chordMark r (!ℓ, φ, h) = R.chordMark r (!ℓ, φ, h + 1) ∨
      ℓ = false ∧ u φ.tetrahedron φ.corner + (φ.index + 1 : ℕ) + (h : ZMod 2) = R.side₀ := by
    by_cases hj : jumpsIn (R.mem (!ℓ)) (φ, h)
    · refine Or.inr ⟨?_, hmid hj⟩
      cases ℓ with
      | false => rfl
      | true =>
        have e := R.absent (φ, h) ht hj (decide (h % 2 = 1))
        simp only [traceSide, if_true] at e
        rw [ha] at e
        exact Bool.noConfusion e
    · exact Or.inl (R.chordMark_straight hr (p := (φ, h)) hp hj)
  refine congrArg (β φ.corner + ·) ?_
  symm
  obtain ⟨c, rfl | rfl⟩ := h.even_or_odd'
  · refine intervalColour_straight_even fun hpos => ?_
    simp only [positionMark, hmark]
    rcases hother with e | ⟨rfl, e⟩
    · have hlow : (false == R.copyAbove (flagColumn φ) φ.index) = !ℓ := by
        revert hpos
        cases ℓ <;> cases R.copyAbove (flagColumn φ) φ.index <;> simp
      rw [hlow]
      exact e
    · rw [show ((2 * c : ℕ) : ZMod 2) = 0 by simp [CharTwo.two_eq_zero],
        add_zero] at e
      rw [show R.copyAbove (flagColumn φ) φ.index = true from decide_eq_true e] at hpos
      simp at hpos
  · have hcr : Crosses (N.arcPointNames (flagColumn φ) 0) (N.arcPointNames (flagColumn φ) 1)
        φ.index c := crosses_iff_two_mul_succ_lt.2 hp
    refine intervalColour_straight_odd (R.isEvenAtCurves_positionMark hr _)
      (N.count_arcPointNames _) hk hcr 0
      ⟨by rw [positionMark, layer_position, hmark]; exact h0,
        by rw [positionMark, layer_position, hmark]; exact hnext⟩ fun hpos => ?_
    simp only [positionMark, hmark]
    rcases hother with e | ⟨rfl, e⟩
    · have hhigh : (true == R.copyAbove (flagColumn φ) φ.index) = !ℓ := by
        revert hpos
        cases ℓ <;> cases R.copyAbove (flagColumn φ) φ.index <;> simp
      rw [hhigh]
      exact e
    · rw [show ((2 * c + 1 : ℕ) : ZMod 2) = 1 by simp [CharTwo.two_eq_zero]] at e
      have hbelow : R.copyAbove (flagColumn φ) φ.index = false := decide_eq_false fun h => by
        change u φ.tetrahedron φ.corner + (φ.index + 1 : ℕ) = R.side₀ at h
        rw [← h] at e
        simp at e
      rw [hbelow] at hpos
      simp at hpos

include hr in
/-- An interval keeps its colour over the middle of an arc. -/
theorem segmentColour_endFlip (ℓ : Bool) (φ : CellFlag x) :
    R.segmentColour r β (ℓ, φ.endFlip, flagHeight N.arc φ) =
      R.segmentColour r β (ℓ, φ, flagHeight N.arc φ) := by
  have hsame : ∀ j ≤ φ.index,
      stackHeight (N.arcPointNames (flagColumn φ.endFlip) 0) j =
          stackHeight (N.arcPointNames (flagColumn φ) 0) j ∧
        ∀ c, R.positionMark r (flagColumn φ.endFlip) j
            (stackHeight (N.arcPointNames (flagColumn φ) 0) j) c =
          R.positionMark r (flagColumn φ) j (stackHeight (N.arcPointNames (flagColumn φ) 0) j) c :=
    fun j hj => by
    let ψ : CellFlag x := ⟨φ.tetrahedron, φ.face, φ.corner, φ.far, j, φ.face_ne_corner,
      φ.face_ne_far, φ.corner_ne_far, lt_of_le_of_lt hj φ.index_lt⟩
    refine ⟨(N.flagHeight_piece_endFlip ψ).2, fun c => ?_⟩
    have hk : j < edgeCount x (flagColumn φ).edge := ψ.index_lt_edgeCount
    have hk' : j < edgeCount x (flagColumn φ.endFlip).edge := ψ.endFlip.index_lt_edgeCount
    simp only [positionMark, layerMark, dif_pos hk, dif_pos hk']
    rw [show N.columnRegion (flagColumn φ) j hk
        (stackHeight (N.arcPointNames (flagColumn φ) 0) j) = (ψ, flagHeight N.arc ψ) from
        N.columnRegion_flagColumn ψ _,
      show N.columnRegion (flagColumn φ.endFlip) j hk'
        (stackHeight (N.arcPointNames (flagColumn φ) 0) j) = (ψ.endFlip, flagHeight N.arc ψ) from
        N.columnRegion_flagColumn ψ.endFlip _]
    exact R.chordMark_endFlip hr _ ψ
  have e₀ := (hsame φ.index le_rfl).1
  refine congrArg (β φ.corner + ·) ?_
  show intervalColour _ _ _ φ.index (flagHeight N.arc φ) (ℓ == R.copyAbove (flagColumn φ) φ.index) =
    intervalColour _ _ _ φ.index (flagHeight N.arc φ) (ℓ == R.copyAbove (flagColumn φ) φ.index)
  conv_lhs => rw [show flagHeight N.arc φ =
    stackHeight (N.arcPointNames (flagColumn φ.endFlip) 0) φ.index from e₀.symm,
    intervalColour_self, e₀]
  conv_rhs => rw [show flagHeight N.arc φ =
    stackHeight (N.arcPointNames (flagColumn φ) 0) φ.index from rfl, intervalColour_self]
  rw [(hsame φ.index le_rfl).2]
  refine congrArg (· + _) (Finset.sum_congr rfl fun j hj => ?_)
  have h := hsame j (Finset.mem_range.1 hj).le
  rw [h.1, layerSum, layerSum, h.2, h.2]

include hu he hβ

/-- An interval keeps its colour over to the twin at an even trace. -/
theorem segmentColour_jump {φ : CellFlag x} {c : ℕ}
    (ht : φ.tetrahedron = n.1.2.tetrahedron) (hf : φ.face = n.1.2.face)
    (hp : CrossesSide φ N.arc N.point (2 * c)) {ℓ ℓ' : Bool}
    (hj : jumpsIn (R.mem ℓ) (φ, 2 * c)) (hj' : jumpsIn (R.mem ℓ') (N.twin (φ, 2 * c)))
    (h0 : R.chordMark (R.nodeSeg n) (ℓ, traceSide (φ, 2 * c)
      (presentSide (R.mem ℓ) (φ, 2 * c))) = 0) :
    R.segmentColour (R.nodeSeg n) β (ℓ', traceSide (N.twin (φ, 2 * c))
        (presentSide (R.mem ℓ') (N.twin (φ, 2 * c)))) =
      R.segmentColour (R.nodeSeg n) β (ℓ, traceSide (φ, 2 * c)
        (presentSide (R.mem ℓ) (φ, 2 * c))) := by
  let C := flagColumn φ
  have hk : φ.index < edgeCount x C.edge := φ.index_lt_edgeCount
  have ht₀ : N.IsTrace φ (2 * c) := isTrace_of_crossesSide (a := 1) (b := 2) hp
  have hk₁ : φ.index + 1 < edgeCount x C.edge := N.index_add_one_lt ht₀
  have hT : 2 * c < 2 * N.columnTotal C :=
    N.lt_two_mul_columnTotal (C := C) (a := 1) (b := 2) hk hp
  have hcr : Crosses (N.arcPointNames C 0) (N.arcPointNames C 1) (φ.index + 1) c :=
    crosses_iff_two_mul_lt.2 hp
  have hb := R.chordMark_congr (R.nodeSeg n) (Relation.EqvGen.rel
    (ℓ, traceSide (φ, 2 * c) (presentSide (R.mem ℓ) (φ, 2 * c)))
    (ℓ', traceSide (N.twin (φ, 2 * c)) (presentSide (R.mem ℓ') (N.twin (φ, 2 * c))))
    (Or.inr (Or.inr ⟨(φ, 2 * c), hp, hj, hj', rfl, rfl⟩)))
  have hp₀ : N.columnTrace C φ.index hk (2 * c) = (φ, 2 * c) := N.columnTrace_flagColumn φ _
  have hq : N.twin (φ, 2 * c) = N.columnTrace C (φ.index + 1) hk₁ (2 * c + 1) := by
    rw [← hp₀]
    exact N.twin_columnTrace (a := 1) (b := 2) hk hk₁ hcr
  have htq := N.isTrace_twin (p := (φ, 2 * c)) ht₀
  have hmidp : R.copyAbove C φ.index = true := by
    have e := R.middle ℓ (φ, 2 * c) ht₀ hj
    rw [middleColour_eq,
      show ((2 * c : ℕ) : ZMod 2) = 0 by simp [CharTwo.two_eq_zero], add_zero] at e
    exact decide_eq_true e
  have hcross : ¬ (2 * c + 1 < stackHeight (N.arcPointNames C 0) (φ.index + 1) ↔
      2 * c + 1 < stackHeight (N.arcPointNames C 1) (φ.index + 1)) :=
    crosses_iff_two_mul_succ_lt.1 hcr
  have hmidq : R.copyAbove C (φ.index + 1) = false := decide_eq_false fun h => by
    rw [← of_decide_eq_true hmidp, Nat.cast_add (φ.index + 1) 1] at h
    simp at h
  have hreg : ∀ v, N.columnRegion C φ.index hk v = (φ, v) := N.columnRegion_flagColumn φ
  have hbal : layerSum (R.positionMark (R.nodeSeg n) C) φ.index (2 * c) =
      layerSum (R.positionMark (R.nodeSeg n) C) φ.index (2 * c + 1) := by
    rw [R.layerSum_positionMark _ C hk, R.layerSum_positionMark _ C hk, ← sub_eq_zero,
      CharTwo.sub_eq_add, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun ℓ₁ _ => ?_
    rw [hreg, hreg]
    by_cases h₁ : jumpsIn (R.mem ℓ₁) (φ, 2 * c)
    · obtain rfl : ℓ₁ = ℓ := R.layer_unique (p := (φ, 2 * c)) ht₀ h₁ hj
      exact (R.chordMark_jump (r := R.nodeSeg n) n.2 (p := (φ, 2 * c)) h₁).trans h0
    · rw [R.chordMark_straight (r := R.nodeSeg n) n.2 (p := (φ, 2 * c)) hp h₁]
      exact CharTwo.add_self_eq_zero _
  -- the two intervals in the column
  obtain ⟨h, hh, ea⟩ : ∃ h, (h = 2 * c ∨ h = 2 * c + 1) ∧
      traceSide (φ, 2 * c) (presentSide (R.mem ℓ) (φ, 2 * c)) =
        N.columnRegion C φ.index hk h := by
    rw [← hp₀]
    rcases N.traceSide_columnTrace C hk hT (presentSide (R.mem ℓ) (N.columnTrace C φ.index hk
      (2 * c))) with e | e
    exacts [⟨_, Or.inl rfl, e⟩, ⟨_, Or.inr rfl, e⟩]
  obtain ⟨h', hh', eb⟩ : ∃ h', (h' = 2 * c + 1 ∨ h' = 2 * c + 2) ∧
      traceSide (N.twin (φ, 2 * c)) (presentSide (R.mem ℓ') (N.twin (φ, 2 * c))) =
        N.columnRegion C (φ.index + 1) hk₁ h' := by
    rw [hq]
    rcases N.traceSide_columnTrace C hk₁ (N.lt_two_mul_columnTotal (C := C) (a := 1) (b := 2) hk₁
      hcross) (presentSide (R.mem ℓ') (N.columnTrace C (φ.index + 1) hk₁ (2 * c + 1))) with e | e
    exacts [⟨_, Or.inl rfl, e⟩, ⟨_, Or.inr rfl, e⟩]
  have hs : N.ColumnSurrounds C 1 2 φ.index h ∧ N.ColumnSurrounds C 1 2 (φ.index + 1) h' := by
    have hc₀ : ¬ (2 * c < stackHeight (N.arcPointNames C 0) φ.index ↔
      2 * c < stackHeight (N.arcPointNames C 1) φ.index) := hp
    simp only [ColumnSurrounds]
    simp only [arcPointNames, show (0 : Fin 2).succ = (1 : Fin 3) from rfl,
      show (1 : Fin 2).succ = (2 : Fin 3) from rfl] at hc₀ hcross
    omega
  rw [ea] at h0 hb
  rw [eb] at hb
  rw [ea, eb]
  rw [R.segmentColour_columnRegion hu he hβ C ht hf hk hs.1 h0,
    R.segmentColour_columnRegion hu he hβ C ht hf hk₁ hs.2 (hb ▸ h0)]
  refine congrArg (β φ.corner + ·) ?_
  symm
  refine intervalColour_jump (R.isEvenAtCurves_positionMark (r := R.nodeSeg n) n.2 C)
    (N.count_arcPointNames C) hk₁ hh hh' hcr 0 hbal
    (by rw [positionMark, layer_position, layerMark, dif_pos hk]; exact h0) (fun hpos => ?_)
    (fun hpos => ?_)
  · rw [hmidp] at hpos
    obtain rfl : ℓ = false := by cases ℓ <;> simp at hpos ⊢
    rw [positionMark, hmidp, layerMark, dif_pos hk]
    exact ea ▸ R.chordMark_absent (r := R.nodeSeg n) n.2 (p := (φ, 2 * c)) ht₀ hj _
  · rw [hmidq] at hpos
    obtain rfl : ℓ' = false := by cases ℓ' <;> simp at hpos ⊢
    rw [positionMark, hmidq, layerMark, dif_pos hk₁]
    exact eb ▸ R.chordMark_absent (r := R.nodeSeg n) n.2 htq hj' _

/-- **The colour is constant along every other chord of the face.** -/
theorem segmentColour_eq_of_chord {a b : Bool × CellFlag x × ℕ} (h : R.chordSetoid a b) :
    (b.2.1.tetrahedron = a.2.1.tetrahedron ∧ b.2.1.face = a.2.1.face) ∧
      (a.2.1.tetrahedron = n.1.2.tetrahedron → a.2.1.face = n.1.2.face →
        R.chordMark (R.nodeSeg n) a = 0 →
          R.segmentColour (R.nodeSeg n) β b = R.segmentColour (R.nodeSeg n) β a) := by
  induction h with
  | rel a b hl =>
    refine ⟨hl.face_eq R, fun ht hf h0 => ?_⟩
    have hl' := hl
    rcases hl with ⟨rfl, hp, ha, hb⟩ | ⟨he', rfl, -⟩ | ⟨⟨φ, v⟩, hp, hj, hj', ha, hb⟩
    · exact R.segmentColour_straight (r := R.nodeSeg n) n.2 hp ha hb h0
    · obtain ⟨ℓ, φ, v⟩ := a
      dsimp only at he' ⊢
      subst he'
      exact R.segmentColour_endFlip (r := R.nodeSeg n) n.2 ℓ φ
    · obtain ⟨ℓ, sa⟩ := a
      obtain ⟨ℓ', sb⟩ := b
      dsimp only at hp hj hj' ha hb
      subst ha hb
      obtain ⟨c, rfl | rfl⟩ := v.even_or_odd'
      · exact R.segmentColour_jump hu he hβ ht hf hp hj hj' h0
      · have ht₀ : N.IsTrace φ (2 * c + 1) := isTrace_of_crossesSide (a := 1) (b := 2) hp
        have hq := N.crossesSide_twin (s := 1) (t := 2) (p := (φ, 2 * c + 1)) hp
        have e₀ := R.chordMark_congr (R.nodeSeg n) (Relation.EqvGen.rel _ _ hl')
        rw [h0] at e₀
        have h2 := N.twin_twin (p := (φ, 2 * c + 1)) ht₀
        rw [N.twin_odd] at hq e₀ h2 hj' ⊢
        have key := R.segmentColour_jump (ℓ' := ℓ) hu he hβ (φ := lowerFlag φ) ht hf hq hj'
          (by rw [h2]; exact hj) e₀.symm
        rw [h2] at key
        exact key.symm
  | refl a => exact ⟨⟨rfl, rfl⟩, fun _ _ _ => rfl⟩
  | symm a b hab ih =>
    refine ⟨⟨ih.1.1.symm, ih.1.2.symm⟩, fun ht hf h0 => (ih.2 ?_ ?_ ?_).symm⟩
    exacts [ih.1.1 ▸ ht, ih.1.2 ▸ hf, R.chordMark_congr _ hab ▸ h0]
  | trans a b c hab _ ih ih' =>
    refine ⟨⟨ih'.1.1.trans ih.1.1, ih'.1.2.trans ih.1.2⟩, fun ht hf h0 => ?_⟩
    exact (ih'.2 (ih.1.1.trans ht) (ih.1.2.trans hf) (R.chordMark_congr _ hab ▸ h0)).trans
      (ih.2 ht hf h0)

omit hβ

/-- At a point of another chord the colour is the number of ends of the chord below it. -/
theorem segmentColour_point {m : R.Node} (hn : m ≠ n) (hen : m ≠ e n) :
    R.segmentColour (R.nodeSeg n) β (R.nodeSeg m) =
      β m.1.2.corner + R.endsBelow e n (flagColumn m.1.2) (R.slot m) := by
  let C := flagColumn m.1.2
  have hk : m.1.2.index < edgeCount x C.edge := m.1.2.index_lt_edgeCount
  have h0 : R.chordMark (R.nodeSeg n) (R.nodeSeg m) = 0 := by
    unfold chordMark
    exact if_neg fun h => (he.eq_or_eq n m h).elim hn hen
  refine congrArg (β m.1.2.corner + ·) ?_
  show intervalColour (R.positionMark (R.nodeSeg n) C) _ (N.arcPointNames C 0) m.1.2.index
    (stackHeight (N.arcPointNames C 1) m.1.2.index) (m.1.1 == R.copyAbove C m.1.2.index) = _
  rw [intervalColour, show (R.nodeSeg m).2.1 = m.1.2 from rfl, gapParity_eq
    (R.isEvenAtCurves_positionMark (r := R.nodeSeg n) n.2 C) (N.count_arcPointNames C) 0 1 hk.le,
    ← intervalColour, intervalColour_self,
    R.endsBelow_eq_sum hu he,
    show R.slot m = R.columnSlot (flagColumn m.1.2) m.1.1 m.1.2.index by
      simp [slot, columnSlot, upColour, flagColumn, CellFlag.edge],
    ← Finset.sum_range_add_sum_Ico _ hk.le, Finset.sum_eq_sum_Ico_succ_bot hk, pathParity,
    Finset.sum_eq_zero (s := Finset.Ico (m.1.2.index + 1) _) fun j hj => ?_, add_zero]
  · refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.1 hj
      rw [R.layerSum_positionMark _ C (hj'.trans hk)]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [if_pos, layerMark, dif_pos (hj'.trans hk)]
      simp only [R.columnSlot_eq]
      split_ifs <;> omega
    · have hm : R.layerMark (R.nodeSeg n) C m.1.2.index
          (stackHeight (N.arcPointNames C 1) m.1.2.index) m.1.1 = 0 := by
        rw [layerMark, dif_pos hk, N.columnRegion_flagColumn]
        exact h0
      simp only [C] at hm ⊢
      simp only [Fintype.sum_bool, positionMark, R.columnSlot_eq]
      rcases Bool.eq_false_or_eq_true m.1.1 with hl | hl <;>
        rcases Bool.eq_false_or_eq_true (R.copyAbove (flagColumn m.1.2) m.1.2.index) with
          ha | ha <;>
        simp [hl, ha] at hm ⊢
  · refine Finset.sum_eq_zero fun ℓ _ => if_neg ?_
    have := (Finset.mem_Ico.1 hj).1
    simp only [R.columnSlot_eq]
    split_ifs <;> omega

include hβ

/-- **The two ends of a chord lie on one side of every other chord of the face.** -/
theorem IsPairing.endsBelow_add_eq {m : R.Node} (ht : m.1.2.tetrahedron = n.1.2.tetrahedron)
    (hf : m.1.2.face = n.1.2.face) (hn : m ≠ n) (hen : m ≠ e n) :
    β m.1.2.corner + R.endsBelow e n (flagColumn m.1.2) (R.slot m) =
      β (e m).1.2.corner + R.endsBelow e n (flagColumn (e m).1.2) (R.slot (e m)) := by
  have h0 : R.chordMark (R.nodeSeg n) (R.nodeSeg m) = 0 := by
    unfold chordMark
    exact if_neg fun h => (he.eq_or_eq n m h).elim hn hen
  rw [← R.segmentColour_point hu he hn hen, ← R.segmentColour_point hu he
    (fun h => hen (by rw [← h, he.invol])) (fun h => hn (e.injective h))]
  exact ((R.segmentColour_eq_of_chord hu he hβ (he.chord m)).2 ht hf h0).symm

end Regluing

end Naming

end NormalSurfaces.Haken
