/-
The two halves of the segments of a regluing.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Arrangement.TwinSheet
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.Regluing

/-!
# Halves of segments

A segment of a layer between an arc and a point is split into the half toward the point and the
half toward the arc.  The steps from a half are the flip to the other half of its segment and the
turn: it stays at a point, goes round the middle of an arc, and at a trace goes straight on or,
where the layer ends, over to the layer that ends at the twin.  These are two involutions.

## Main definitions

* `NormalSurfaces.Haken.Naming.Regluing.IsHalf`, `halfFlip`, `halfTurn`: halves and steps.
* `NormalSurfaces.Haken.Naming.Regluing.traceHalf`: the half at a side of a trace.

## Main results

* `NormalSurfaces.Haken.Naming.Regluing.halfTurn_halfTurn`: the turn is an involution.
* `NormalSurfaces.Haken.Naming.Regluing.isNodeHalf_of_halfTurn_eq`: it fixes only points.
* `NormalSurfaces.Haken.Naming.Regluing.chordSetoid_halfTurn`, `Link.exists_half`: turns and links.
-/

open Equiv NormalSurface TetrahedralGluing

namespace NormalSurfaces.Haken.Naming

variable {τ : Type} {x : τ × Fin 10 → ℕ} {g : TetrahedralGluing τ}
  {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)} {N : Naming g hx}

/-- The twin of a trace has another flag. -/
theorem twin_fst_ne {p : CellFlag x × ℕ} (hp : N.IsTrace p.1 p.2) : (N.twin p).1 ≠ p.1 := by
  obtain ⟨φ, h⟩ := p
  dsimp only at hp ⊢
  obtain ⟨c, rfl | rfl⟩ := h.even_or_odd'
  · rw [N.twin_even hp]
    intro e
    replace e : upperFlag φ (N.index_add_one_lt hp) = φ := e
    rcases upperFlag_cases φ (N.index_add_one_lt hp) with ⟨_, e', -⟩ | ⟨-, _, e'⟩ <;> rw [e'] at e
    · have := congrArg CellFlag.index e
      simp at this
    · exact φ.corner_ne_far (congrArg CellFlag.corner e).symm
  · rw [N.twin_odd]
    intro e
    have := congrArg CellFlag.index e
    have := N.index_pos hp
    simp only [lowerFlag] at *
    omega

/-- The twin of a trace lies in the tetrahedron and the face of the trace. -/
theorem twin_face_eq (p : CellFlag x × ℕ) :
    (N.twin p).1.tetrahedron = p.1.tetrahedron ∧ (N.twin p).1.face = p.1.face := by
  unfold Naming.twin
  split_ifs with h₀ h₁
  · rcases upperFlag_cases p.1 h₁ with ⟨_, e, -⟩ | ⟨-, _, e⟩
    all_goals
      show (upperFlag p.1 h₁).tetrahedron = _ ∧ (upperFlag p.1 h₁).face = _
      rw [e]
      exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

/-- A trace between the arc and the point has both sides between them. -/
theorem surrounds_traceSide {p : CellFlag x × ℕ} (hc : CrossesSide p.1 N.arc N.point p.2)
    (j : Bool) : Surrounds (traceSide p j).1 N.arc N.point (traceSide p j).2 := by
  obtain ⟨h₁, h₂⟩ := surrounds_of_crossesSide hc
  unfold traceSide
  dsimp only
  split_ifs
  exacts [h₁, h₂]

namespace Regluing

variable {u : τ → Fin 4 → ZMod 2} (R : N.Regluing u)

/-- A segment of a layer with one of its halves, the half toward the point for `true`. -/
def IsHalf (v : Bool × CellFlag x × ℕ × Bool) : Prop :=
  Surrounds v.2.1 N.arc N.point v.2.2.1 ∧ R.mem v.1 (v.2.1, v.2.2.1) = true

/-- The segment of a half. -/
def halfSeg (v : Bool × CellFlag x × ℕ × Bool) : Bool × CellFlag x × ℕ := (v.1, v.2.1, v.2.2.1)

/-- The other half of the segment. -/
def halfFlip (v : Bool × CellFlag x × ℕ × Bool) : Bool × CellFlag x × ℕ × Bool :=
  (v.1, v.2.1, v.2.2.1, !v.2.2.2)

/-- The half toward the trace `p` of the segment on its side `j`. -/
def traceHalf (N : Naming g hx) (ℓ : Bool) (p : CellFlag x × ℕ) (j : Bool) :
    Bool × CellFlag x × ℕ × Bool :=
  (ℓ, p.1, (traceSide p j).2,
    !decide (p.2 < flagHeight N.point p.1 ↔ p.2 < (traceSide p j).2))

open scoped Classical in
/-- Straight on at a trace, or over to the layer that ends at the twin. -/
noncomputable def traceJoin (ℓ : Bool) (p : CellFlag x × ℕ) (j : Bool) :
    Bool × CellFlag x × ℕ × Bool :=
  if R.mem ℓ (traceSide p (!j)) = true then traceHalf N ℓ p (!j)
  else
    let ℓ' : Bool := if jumpsIn (R.mem false) (N.twin p) then false else true
    traceHalf N ℓ' (N.twin p) (presentSide (R.mem ℓ') (N.twin p))

/-- The turn at the end of a half. -/
noncomputable def halfTurn (v : Bool × CellFlag x × ℕ × Bool) : Bool × CellFlag x × ℕ × Bool :=
  let T := if v.2.2.2 then flagHeight N.point v.2.1 else flagHeight N.arc v.2.1
  if v.2.2.1 = T then if v.2.2.2 then v else (v.1, v.2.1.endFlip, v.2.2.1, v.2.2.2)
  else R.traceJoin v.1 (v.2.1, if v.2.2.1 < T then v.2.2.1 else v.2.2.1 - 1)
    (decide (v.2.2.1 % 2 = 1))

/-- A half is toward a point. -/
def IsNodeHalf (N : Naming g hx) (v : Bool × CellFlag x × ℕ × Bool) : Prop :=
  v.2.2.2 = true ∧ v.2.2.1 = flagHeight N.point v.2.1

/-- Changing the end of a half twice gives it back. -/
theorem halfFlip_halfFlip (v : Bool × CellFlag x × ℕ × Bool) : halfFlip (halfFlip v) = v := by
  obtain ⟨ℓ, φ, h, b⟩ := v
  simp [halfFlip]

variable {R}

/-- The half at a side of a trace where the layer is. -/
theorem isHalf_traceHalf {ℓ : Bool} {p : CellFlag x × ℕ} {j : Bool}
    (hc : CrossesSide p.1 N.arc N.point p.2) (hm : R.mem ℓ (traceSide p j) = true) :
    R.IsHalf (traceHalf N ℓ p j) :=
  ⟨surrounds_traceSide hc j, hm⟩

/-- The turn from a half at a trace. -/
theorem halfTurn_traceHalf {ℓ : Bool} {p : CellFlag x × ℕ} {j : Bool}
    (hc : CrossesSide p.1 N.arc N.point p.2) :
    R.halfTurn (traceHalf N ℓ p j) = R.traceJoin ℓ p j := by
  obtain ⟨φ, h⟩ := p
  have hodd := odd_traceSide (φ, h) j
  rw [Nat.odd_iff] at hodd
  have hr : (traceSide (φ, h) j).2 = h ∨ (traceSide (φ, h) j).2 = h + 1 := by
    unfold traceSide
    dsimp only
    split_ifs <;> omega
  have hj : decide ((traceSide (φ, h) j).2 % 2 = 1) = j := by
    cases j <;> simp_all
  simp only [CrossesSide] at hc
  dsimp only [halfTurn, traceHalf]
  generalize (traceSide (φ, h) j).2 = r at hr hj ⊢
  by_cases hP : h < flagHeight N.point φ ↔ h < r
  · simp only [decide_eq_true hP, Bool.not_true, Bool.false_eq_true, if_false]
    rw [if_neg (by omega), hj]
    congr 2
    split_ifs <;> omega
  · simp only [decide_eq_false hP, Bool.not_false, if_true]
    rw [if_neg (by omega), hj]
    congr 2
    split_ifs <;> omega

/-- A half that is not at its end is at a trace. -/
theorem exists_traceHalf {v : Bool × CellFlag x × ℕ × Bool} (hv : R.IsHalf v)
    (hne : v.2.2.1 ≠ if v.2.2.2 then flagHeight N.point v.2.1 else flagHeight N.arc v.2.1) :
    ∃ p j, CrossesSide p.1 N.arc N.point p.2 ∧ R.mem v.1 (traceSide p j) = true ∧
      v = traceHalf N v.1 p j := by
  obtain ⟨ℓ, φ, h, b⟩ := v
  obtain ⟨hs, hm⟩ := hv
  simp only [Surrounds] at hs
  dsimp only at hne hm ⊢
  let p : CellFlag x × ℕ :=
    (φ, if h < (if b then flagHeight N.point φ else flagHeight N.arc φ) then h else h - 1)
  have hside : traceSide p (decide (h % 2 = 1)) = (φ, h) := by
    refine Prod.ext rfl ?_
    simp only [traceSide, p]
    cases b <;> rcases Nat.mod_two_eq_zero_or_one h with hh | hh <;>
      simp only [hh, Bool.false_eq_true, if_false, if_true] at hne ⊢ <;>
      split_ifs <;> simp_all <;> omega
  refine ⟨p, decide (h % 2 = 1), ?_, by rw [hside]; exact hm, ?_⟩
  · simp only [CrossesSide, p]
    cases b <;> simp only [Bool.false_eq_true, if_false, if_true] at hne ⊢ <;> split_ifs <;> omega
  · simp only [traceHalf, hside, p]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
    dsimp only
    cases b <;> simp only [Bool.false_eq_true, if_false, if_true] at hne ⊢
    · rw [eq_comm, Bool.not_eq_false', decide_eq_true_eq]
      split_ifs <;> omega
    · rw [eq_comm, Bool.not_eq_true', decide_eq_false_iff_not]
      split_ifs <;> omega

/-- Where a layer ends it goes over to the layer that ends at the twin. -/
theorem traceJoin_jump {ℓ ℓ' : Bool} {p : CellFlag x × ℕ}
    (hc : CrossesSide p.1 N.arc N.point p.2) (hj : jumpsIn (R.mem ℓ) p)
    (hj' : jumpsIn (R.mem ℓ') (N.twin p)) :
    R.traceJoin ℓ p (presentSide (R.mem ℓ) p) =
      traceHalf N ℓ' (N.twin p) (presentSide (R.mem ℓ') (N.twin p)) := by
  have htr := N.isTrace_twin (isTrace_of_crossesSide (a := 1) (b := 2) hc)
  have hm := hj.mem_presentSide.2
  rw [traceJoin, if_neg (by simp [hm])]
  by_cases h : jumpsIn (R.mem false) (N.twin p)
  · simp only [if_pos h]
    rw [R.layer_unique htr hj' h]
  · obtain rfl : ℓ' = true := by
      cases ℓ'
      exacts [absurd hj' h, rfl]
    simp only [if_neg h]

/-- At a trace the layer goes straight on or ends on that side. -/
theorem straight_or_jump {ℓ : Bool} {p : CellFlag x × ℕ} {j : Bool}
    (hc : CrossesSide p.1 N.arc N.point p.2) (hm : R.mem ℓ (traceSide p j) = true) :
    (R.mem ℓ (traceSide p (!j)) = true ∧ R.traceJoin ℓ p j = traceHalf N ℓ p (!j)) ∨
      ∃ ℓ', jumpsIn (R.mem ℓ) p ∧ jumpsIn (R.mem ℓ') (N.twin p) ∧
        presentSide (R.mem ℓ) p = j := by
  by_cases h : R.mem ℓ (traceSide p (!j)) = true
  · exact Or.inl ⟨h, if_pos h⟩
  · have hj : jumpsIn (R.mem ℓ) p := (jumpsIn_iff _ p j).2 fun e => h (e ▸ hm)
    obtain ⟨ℓ', hj'⟩ := R.twin ℓ p (isTrace_of_crossesSide (a := 1) (b := 2) hc) hj
    refine Or.inr ⟨ℓ', hj, hj', ?_⟩
    have hs := hj.mem_presentSide.1
    rcases Bool.eq_or_eq_not (presentSide (R.mem ℓ) p) j with e | e
    · exact e
    · exact absurd (e ▸ hs) h

/-- The segment at the other side of the middle of an arc. -/
theorem isHalf_middle {ℓ : Bool} {φ : CellFlag x}
    (hm : R.mem ℓ (φ, flagHeight N.arc φ) = true) :
    R.IsHalf (ℓ, φ.endFlip, flagHeight N.arc φ, false) := by
  refine ⟨?_, ?_⟩
  · show Surrounds φ.endFlip N.arc N.point (flagHeight N.arc φ)
    rw [← (N.flagHeight_piece_endFlip φ).2]
    exact ⟨min_le_left _ _, le_max_left _ _⟩
  · exact (R.patch ℓ _ _ (Relation.EqvGen.rel (φ, flagHeight N.arc φ) _
      (Or.inl ⟨⟨min_le_right _ _, le_max_right _ _⟩, rfl⟩))).symm.trans hm

/-- The turn leads from halves to halves. -/
theorem isHalf_halfTurn {v : Bool × CellFlag x × ℕ × Bool} (hv : R.IsHalf v) :
    R.IsHalf (R.halfTurn v) := by
  by_cases hne : v.2.2.1 = if v.2.2.2 then flagHeight N.point v.2.1 else flagHeight N.arc v.2.1
  · obtain ⟨ℓ, φ, h, b⟩ := v
    cases b
    · obtain rfl : h = flagHeight N.arc φ := hne
      simpa [halfTurn] using isHalf_middle hv.2
    · obtain rfl : h = flagHeight N.point φ := hne
      simpa [halfTurn] using hv
  · obtain ⟨p, j, hc, hm, e⟩ := exists_traceHalf hv hne
    rw [e, halfTurn_traceHalf hc]
    rcases straight_or_jump hc hm with ⟨h, e'⟩ | ⟨ℓ', hj, hj', rfl⟩
    · rw [e']
      exact isHalf_traceHalf hc h
    · rw [traceJoin_jump hc hj hj']
      exact isHalf_traceHalf (N.crossesSide_twin (s := 1) (t := 2) hc) hj'.mem_presentSide.1

/-- **The turn is an involution.** -/
theorem halfTurn_halfTurn {v : Bool × CellFlag x × ℕ × Bool} (hv : R.IsHalf v) :
    R.halfTurn (R.halfTurn v) = v := by
  by_cases hne : v.2.2.1 = if v.2.2.2 then flagHeight N.point v.2.1 else flagHeight N.arc v.2.1
  · obtain ⟨ℓ, φ, h, b⟩ := v
    cases b
    · obtain rfl : h = flagHeight N.arc φ := hne
      simp [halfTurn, (N.flagHeight_piece_endFlip φ).2,
        show φ.endFlip.endFlip = φ from (g.isFlagSurface hx).invol₀ φ]
    · obtain rfl : h = flagHeight N.point φ := hne
      simp [halfTurn]
  · obtain ⟨p, j, hc, hm, e⟩ := exists_traceHalf hv hne
    rw [e, halfTurn_traceHalf hc]
    rcases straight_or_jump hc hm with ⟨h, e'⟩ | ⟨ℓ', hj, hj', rfl⟩
    · rw [e', halfTurn_traceHalf hc, traceJoin, Bool.not_not, if_pos hm]
    · have htt := N.twin_twin (isTrace_of_crossesSide (a := 1) (b := 2) hc)
      rw [traceJoin_jump hc hj hj', halfTurn_traceHalf (N.crossesSide_twin (s := 1) (t := 2) hc),
        traceJoin_jump (N.crossesSide_twin (s := 1) (t := 2) hc) hj' (htt.symm ▸ hj), htt]

/-- **The turn moves every half that is not toward a point.** -/
theorem isNodeHalf_of_halfTurn_eq {v : Bool × CellFlag x × ℕ × Bool} (hv : R.IsHalf v)
    (h : R.halfTurn v = v) : IsNodeHalf N v := by
  by_cases hne : v.2.2.1 = if v.2.2.2 then flagHeight N.point v.2.1 else flagHeight N.arc v.2.1
  · obtain ⟨ℓ, φ, h', b⟩ := v
    cases b
    · obtain rfl : h' = flagHeight N.arc φ := hne
      simp [halfTurn] at h
      exact absurd h ((g.isFlagSurface hx).ne₀ φ)
    · exact ⟨rfl, hne⟩
  · obtain ⟨p, j, hc, hm, e⟩ := exists_traceHalf hv hne
    rw [e, halfTurn_traceHalf hc] at h
    rcases straight_or_jump hc hm with ⟨-, e'⟩ | ⟨ℓ', hj, hj', rfl⟩
    · rw [e'] at h
      have h₂ := congrArg (fun w : Bool × CellFlag x × ℕ × Bool => w.2.2.1) h
      dsimp only [traceHalf] at h₂
      unfold traceSide at h₂
      cases j <;> rcases Nat.mod_two_eq_zero_or_one p.2 with hh | hh <;> simp [hh] at h₂
    · rw [traceJoin_jump hc hj hj'] at h
      exact absurd (congrArg (fun w : Bool × CellFlag x × ℕ × Bool => w.2.1) h)
        (twin_fst_ne (isTrace_of_crossesSide (a := 1) (b := 2) hc))

/-- The turn stays in the face. -/
theorem halfTurn_face_eq {v : Bool × CellFlag x × ℕ × Bool} (hv : R.IsHalf v) :
    (R.halfTurn v).2.1.tetrahedron = v.2.1.tetrahedron ∧
      (R.halfTurn v).2.1.face = v.2.1.face := by
  by_cases hne : v.2.2.1 = if v.2.2.2 then flagHeight N.point v.2.1 else flagHeight N.arc v.2.1
  · obtain ⟨ℓ, φ, h, b⟩ := v
    cases b <;> simp_all [halfTurn]; exact ⟨rfl, rfl⟩
  · obtain ⟨p, j, hc, hm, e⟩ := exists_traceHalf hv hne
    rw [e, halfTurn_traceHalf hc]
    rcases straight_or_jump hc hm with ⟨-, e'⟩ | ⟨ℓ', hj, hj', rfl⟩
    · rw [e']
      exact ⟨rfl, rfl⟩
    · rw [traceJoin_jump hc hj hj']
      exact twin_face_eq p

/-- **A turn stays on the chord.** -/
theorem chordSetoid_halfTurn {v : Bool × CellFlag x × ℕ × Bool} (hv : R.IsHalf v) :
    R.chordSetoid (halfSeg v) (halfSeg (R.halfTurn v)) := by
  by_cases hne : v.2.2.1 = if v.2.2.2 then flagHeight N.point v.2.1 else flagHeight N.arc v.2.1
  · obtain ⟨ℓ, φ, h, b⟩ := v
    cases b
    · obtain rfl : h = flagHeight N.arc φ := hne
      refine Relation.EqvGen.rel _ _ (Or.inr (Or.inl ⟨rfl, ?_, hv.2⟩))
      simp [halfTurn, halfSeg]
    · obtain rfl : h = flagHeight N.point φ := hne
      simp only [halfTurn, if_true]
      exact Setoid.refl' _ _
  · obtain ⟨p, j, hc, hm, e⟩ := exists_traceHalf hv hne
    rw [e, halfTurn_traceHalf hc]
    rcases straight_or_jump hc hm with ⟨h, e'⟩ | ⟨ℓ', hj, hj', rfl⟩
    · rw [e']
      by_cases hp : decide (p.2 % 2 = 1) = j
      · have e₁ : (traceSide p j).2 = p.2 := if_pos hp
        have e₂ : (traceSide p (!j)).2 = p.2 + 1 := if_neg (by simp [hp])
        exact Relation.EqvGen.rel _ _ (Or.inl ⟨by simp [halfSeg, traceHalf, e₁, e₂],
          by show CrossesSide p.1 _ _ (traceSide p j).2; rw [e₁]; exact hc, hm, h⟩)
      · have e₁ : (traceSide p j).2 = p.2 + 1 := if_neg hp
        have e₂ : (traceSide p (!j)).2 = p.2 := if_pos (Bool.eq_not.2 hp)
        exact Setoid.symm' _ (Relation.EqvGen.rel _ _ (Or.inl
          ⟨by simp [halfSeg, traceHalf, e₁, e₂],
            by show CrossesSide p.1 _ _ (traceSide p (!j)).2; rw [e₂]; exact hc, h, hm⟩))
    · rw [traceJoin_jump hc hj hj']
      exact Relation.EqvGen.rel _ _ (Or.inr (Or.inr ⟨p, hc, hj, hj', rfl, rfl⟩))

/-- **A link is a turn.** -/
theorem Link.exists_half {a b : Bool × CellFlag x × ℕ} (h : R.Link a b) :
    ∃ v, R.IsHalf v ∧ halfSeg v = a ∧ halfSeg (R.halfTurn v) = b := by
  rcases h with ⟨rfl, hc, hm, hm'⟩ | ⟨ha, rfl, hm⟩ | ⟨p, hc, hj, hj', ha, hb⟩
  · obtain ⟨ℓ, φ, h⟩ := a
    dsimp only at hc hm hm'
    have e₁ : traceSide (φ, h) (decide (h % 2 = 1)) = (φ, h) := Prod.ext rfl (if_pos rfl)
    have e₂ : traceSide (φ, h) (!decide (h % 2 = 1)) = (φ, h + 1) :=
      Prod.ext rfl (if_neg (by simp))
    refine ⟨traceHalf N ℓ (φ, h) (decide (h % 2 = 1)),
      isHalf_traceHalf (p := (φ, h)) hc (by rw [e₁]; exact hm), ?_, ?_⟩
    · simp [halfSeg, traceHalf, e₁]
    · rw [halfTurn_traceHalf (p := (φ, h)) hc, traceJoin, if_pos (by rw [e₂]; exact hm')]
      simp [halfSeg, traceHalf, e₂]
  · obtain ⟨ℓ, φ, h⟩ := a
    obtain rfl : h = flagHeight N.arc φ := ha
    refine ⟨(ℓ, φ, flagHeight N.arc φ, false), ⟨⟨min_le_left _ _, le_max_left _ _⟩, hm⟩, rfl, ?_⟩
    simp [halfTurn, halfSeg]
  · refine ⟨traceHalf N a.1 p (presentSide (R.mem a.1) p),
      isHalf_traceHalf hc hj.mem_presentSide.1, ?_, ?_⟩
    · exact (congrArg (fun s => (a.1, s)) ha).symm
    · rw [halfTurn_traceHalf hc, traceJoin_jump hc hj hj']
      exact (congrArg (fun s => (b.1, s)) hb).symm

end Regluing

end NormalSurfaces.Haken.Naming
