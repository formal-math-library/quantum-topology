import Canon.Other.Proofs.Lemmas.Knot.TwoBridge.EndTraces

/-!
# The moves on the traces at the ends of a rational tangle

Half twists and quarter turns act on the triples of traces on the quadric of four matrices with
one trace and product one. The composite of the moves of a continued fraction, applied to the
triple of a free pair, gives the traces of the tangle, and it has an inverse of the same kind. A
property of a trace and its slope that one half twist hands on holds along all moves.

## Main results

* `Canon.UnorientedVirtualTangleDiagram.endTraces_eq_moveTraces`
* `Canon.UnorientedVirtualTangleDiagram.exists_slopes_moveTraces`
-/

noncomputable section

namespace Canon.UnorientedVirtualTangleDiagram

variable {R : Type*} [CommRing R] {c : R}

/-- The moves of a continued fraction. -/
def moveTraces (c : R) : Bool → List ℤ → R × R × R → R × R × R
  | true, [], x => x
  | false, [], x => turnTraces c (addBandTraces c 1 x)
  | true, a :: l, x => addBandTraces c a (moveTraces c false l x)
  | false, a :: l, x => turnTraces c (addBandTraces c (-a) (turnTraces c (moveTraces c true l x)))

/-- The moves of a continued fraction taken back. -/
def undoTraces (c : R) : Bool → List ℤ → R × R × R → R × R × R
  | true, [], x => x
  | false, [], x => addBandTraces c (-1) (turnTraces c x)
  | true, a :: l, x => undoTraces c false l (addBandTraces c (-a) x)
  | false, a :: l, x => undoTraces c true l (turnTraces c (addBandTraces c a (turnTraces c x)))

theorem endTraces_eq_moveTraces (c y : R) : ∀ (h : Bool) (l : List ℤ),
    endTraces c y h l = moveTraces c h l (2, y, c - y)
  | true, [] => rfl
  | false, [] => by
    simp only [endTraces, moveTraces, turnTraces, addBandTraces, zpow_neg_one, Equiv.Perm.inv_def]
    simp only [twistTraces, Equiv.coe_fn_symm_mk]
    exact Prod.ext (by ring) (Prod.ext rfl (by ring))
  | true, a :: l => by rw [endTraces, moveTraces, endTraces_eq_moveTraces c y false l]
  | false, a :: l => by rw [endTraces, moveTraces, endTraces_eq_moveTraces c y true l]

theorem turnTraces_turnTraces (c : R) (x : R × R × R) : turnTraces c (turnTraces c x) = x :=
  Prod.ext rfl (Prod.ext rfl (by simp only [turnTraces]; ring))

theorem addBandTraces_neg (c : R) (a : ℤ) (x : R × R × R) :
    addBandTraces c (-a) (addBandTraces c a x) = x := by
  simp only [addBandTraces, neg_neg]
  refine Prod.ext rfl ?_
  rw [← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, Equiv.Perm.one_apply]

theorem addBandTraces_neg' (c : R) (a : ℤ) (x : R × R × R) :
    addBandTraces c a (addBandTraces c (-a) x) = x := by
  simpa using addBandTraces_neg c (-a) x

theorem undoTraces_moveTraces (c : R) : ∀ (h : Bool) (l : List ℤ) (x : R × R × R),
    undoTraces c h l (moveTraces c h l x) = x
  | true, [], x => rfl
  | false, [], x => by rw [undoTraces, moveTraces, turnTraces_turnTraces, addBandTraces_neg]
  | true, a :: l, x => by
    rw [undoTraces, moveTraces, addBandTraces_neg, undoTraces_moveTraces c false l]
  | false, a :: l, x => by
    rw [undoTraces, moveTraces, turnTraces_turnTraces, addBandTraces_neg', turnTraces_turnTraces,
      undoTraces_moveTraces c true l]

theorem moveTraces_undoTraces (c : R) : ∀ (h : Bool) (l : List ℤ) (x : R × R × R),
    moveTraces c h l (undoTraces c h l x) = x
  | true, [], x => rfl
  | false, [], x => by rw [undoTraces, moveTraces, addBandTraces_neg', turnTraces_turnTraces]
  | true, a :: l, x => by
    rw [undoTraces, moveTraces, moveTraces_undoTraces c false l, addBandTraces_neg']
  | false, a :: l, x => by
    rw [undoTraces, moveTraces, moveTraces_undoTraces c true l, turnTraces_turnTraces,
      addBandTraces_neg, turnTraces_turnTraces]

section Map

variable {S : Type*} [CommRing S] (φ : R →+* S)

theorem map_turnTraces (c : R) (x : R × R × R) :
    Prod.map φ (Prod.map φ φ) (turnTraces c x) =
      turnTraces (φ c) (Prod.map φ (Prod.map φ φ) x) := by
  simp [turnTraces, map_ofNat]

theorem map_addBandTraces (c : R) (a : ℤ) (x : R × R × R) :
    Prod.map φ (Prod.map φ φ) (addBandTraces c a x) =
      addBandTraces (φ c) a (Prod.map φ (Prod.map φ φ) x) :=
  congrArg (Prod.mk _) (map_twistTraces_zpow φ c _ (-a) _)

theorem map_undoTraces (c : R) : ∀ (h : Bool) (l : List ℤ) (x : R × R × R),
    Prod.map φ (Prod.map φ φ) (undoTraces c h l x) =
      undoTraces (φ c) h l (Prod.map φ (Prod.map φ φ) x)
  | true, [], x => rfl
  | false, [], x => by simp only [undoTraces, map_addBandTraces, map_turnTraces]
  | true, a :: l, x => by simp only [undoTraces, map_undoTraces c false l, map_addBandTraces]
  | false, a :: l, x => by
    simp only [undoTraces, map_undoTraces c true l, map_addBandTraces, map_turnTraces]

end Map

/-- The traces of products of four matrices of one trace with product one satisfy this equation. -/
def IsTraceTriple (c : R) (x : R × R × R) : Prop :=
  x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2 + x.1 * x.2.1 * x.2.2 - 2 * c * (x.1 + x.2.1 + x.2.2) + c ^ 2
    + 4 * c - 4 = 0

theorem isTraceTriple_base (c y : R) : IsTraceTriple c (2, y, c - y) := by
  unfold IsTraceTriple; ring

/-- With two at the left ends the last trace is determined by the second. -/
theorem IsTraceTriple.eq_sub [IsDomain R] {x : R × R × R} (h : IsTraceTriple c x) (h₁ : x.1 = 2) :
    x = (2, x.2.1, c - x.2.1) := by
  refine Prod.ext h₁ (Prod.ext rfl ?_)
  have : (x.2.2 - (c - x.2.1)) ^ 2 = 0 := by
    unfold IsTraceTriple at h
    rw [h₁] at h
    linear_combination h
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)

/-- The determinant of two slopes. -/
def slopeDet (v w : ℤ × ℤ) : ℤ := v.1 * w.2 - w.1 * v.2

/-- A property of a trace and its slope at the three ends of a triple. -/
structure HasSlopes (c : R) (G : ℤ × ℤ → R → Prop) (x : R × R × R) (v w : ℤ × ℤ) : Prop where
  det : (slopeDet v w).natAbs = 1
  quadric : IsTraceTriple c x
  fst : G v x.1
  snd : G w x.2.1
  thd : G (v + w) x.2.2

/-- A property that one half twist hands on. -/
structure IsTwistStable (c : R) (G : ℤ × ℤ → R → Prop) : Prop where
  neg : ∀ v f, G v f → G (-v) f
  step : ∀ (v w : ℤ × ℤ) (x : R × R × R), HasSlopes c G x v w →
    G (v + v + w) (2 * c - x.1 * x.2.2 - x.2.1)

namespace IsTwistStable

variable {G : ℤ × ℤ → R → Prop} {x : R × R × R} {v w : ℤ × ℤ}

theorem twist (hG : IsTwistStable c G) (h : HasSlopes c G x v w) :
    HasSlopes c G (x.1, twistTraces c x.1 x.2) v (v + w) := by
  refine ⟨?_, ?_, h.fst, h.thd, ?_⟩
  · rw [← h.det]; congr 1; simp only [slopeDet, Prod.fst_add, Prod.snd_add]; ring
  · have := h.quadric
    unfold IsTraceTriple at *
    simp only [twistTraces, Equiv.coe_fn_mk]
    linear_combination this
  · rw [← add_assoc]; exact hG.step v w x h

/-- The two last traces exchanged. -/
theorem swap (hG : IsTwistStable c G) (h : HasSlopes c G x v w) :
    HasSlopes c G (x.1, x.2.2, x.2.1) v (-(v + w)) := by
  refine ⟨?_, ?_, h.fst, hG.neg _ _ h.thd, ?_⟩
  · rw [← h.det, ← Int.natAbs_neg]; congr 1
    simp only [slopeDet, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg]; ring
  · have := h.quadric
    unfold IsTraceTriple at *
    linear_combination this
  · rw [neg_add_rev, add_comm (-w), ← add_assoc, add_neg_cancel, zero_add]
    exact hG.neg _ _ h.snd

/-- The trace at the difference of the slopes. -/
theorem diff (hG : IsTwistStable c G) (h : HasSlopes c G x v w) :
    G (v - w) (2 * c - x.1 * x.2.1 - x.2.2) := by
  have := hG.step _ _ _ (hG.swap h)
  rwa [show v + v + -(v + w) = v - w by abel] at this

theorem turn (hG : IsTwistStable c G) (h : HasSlopes c G x v w) :
    HasSlopes c G (turnTraces c x) w (-v) := by
  refine ⟨?_, ?_, h.snd, hG.neg _ _ h.fst, ?_⟩
  · rw [← h.det]; congr 1; simp only [slopeDet, Prod.fst_neg, Prod.snd_neg]; ring
  · have := h.quadric
    unfold IsTraceTriple at *
    simp only [turnTraces]
    linear_combination this
  · rw [← sub_eq_add_neg, ← neg_sub]
    exact hG.neg _ _ (hG.diff h)

theorem untwist (hG : IsTwistStable c G) (h : HasSlopes c G x v w) :
    HasSlopes c G (x.1, (twistTraces c x.1).symm x.2) v (w - v) := by
  refine ⟨?_, ?_, h.fst, ?_, ?_⟩
  · rw [← h.det]; congr 1; simp only [slopeDet, Prod.fst_sub, Prod.snd_sub]; ring
  · have := h.quadric
    unfold IsTraceTriple at *
    simp only [twistTraces, Equiv.coe_fn_symm_mk]
    linear_combination this
  · rw [← neg_sub]
    exact hG.neg _ _ (hG.diff h)
  · rw [add_sub_cancel]
    exact h.snd

theorem negSlopes (hG : IsTwistStable c G) (h : HasSlopes c G x v w) :
    HasSlopes c G x (-v) (-w) := by
  refine ⟨?_, h.quadric, hG.neg _ _ h.fst, hG.neg _ _ h.snd, ?_⟩
  · rw [← h.det]; congr 1; simp only [slopeDet, Prod.fst_neg, Prod.snd_neg]; ring
  · rw [← neg_add]; exact hG.neg _ _ h.thd

theorem addBand (hG : IsTwistStable c G) (h : HasSlopes c G x v w) (a : ℤ) :
    HasSlopes c G (addBandTraces c a x) v (w - a • v) := by
  have key : ∀ k : ℤ, HasSlopes c G (x.1, (twistTraces c x.1 ^ k) x.2) v (w + k • v) := by
    intro k
    induction k using Int.induction_on with
    | zero => simpa using h
    | succ i ih =>
      rw [add_comm (i : ℤ) 1, zpow_add, zpow_one, Equiv.Perm.mul_apply, add_zsmul, one_zsmul,
        show w + (v + (i : ℤ) • v) = v + (w + (i : ℤ) • v) by abel]
      exact hG.twist ih
    | pred i ih =>
      rw [sub_eq_neg_add (-(i : ℤ)), zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, add_zsmul,
        neg_one_zsmul, show w + (-v + -(i : ℤ) • v) = w + -(i : ℤ) • v - v by abel]
      exact hG.untwist ih
  rw [sub_eq_add_neg, ← neg_zsmul]
  exact key (-a)

end IsTwistStable

/-- Along the moves of a continued fraction the slopes change by a matrix of determinant one up to
sign, whose bottom row is the pair of the fraction; along the moves taken back they change by its
adjugate. -/
theorem exists_slopes_moveTraces : ∀ (h : Bool) (l : List ℤ), ∃ A B C D : ℤ,
    (A * D - B * C).natAbs = 1 ∧
    (if h then B = (continuedFractionPair l).2 ∧ D = -(continuedFractionPair l).1
      else B = (continuedFractionPair l).1 ∧ D = -(continuedFractionPair l).2) ∧
    ∀ (G : ℤ × ℤ → R → Prop), IsTwistStable c G → ∀ (x : R × R × R) (v w : ℤ × ℤ),
      HasSlopes c G x v w →
        HasSlopes c G (moveTraces c h l x) (A • v + B • w) (C • v + D • w) ∧
        HasSlopes c G (undoTraces c h l x) (D • v - B • w) (-(C • v) + A • w)
  | true, [] => ⟨-1, 0, 0, -1, by simp, by simp [continuedFractionPair], fun G hG x v w hx => by
      simpa [moveTraces, undoTraces] using hG.negSlopes hx⟩
  | false, [] => ⟨-1, 1, -1, 0, by simp, by simp [continuedFractionPair], fun G hG x v w hx => by
      refine ⟨?_, ?_⟩
      · simp only [moveTraces]
        convert hG.turn (hG.addBand hx 1) using 1 <;> module
      · simp only [undoTraces]
        convert hG.negSlopes (hG.addBand (hG.turn hx) (-1)) using 1 <;> module⟩
  | true, a :: l => by
    obtain ⟨A, B, C, D, hdet, hB, hG'⟩ := exists_slopes_moveTraces false l
    simp only [Bool.false_eq_true, if_false] at hB
    refine ⟨A, B, C - a * A, D - a * B, ?_, ?_, fun G hG x v w hx => ⟨?_, ?_⟩⟩
    · rw [← hdet]; congr 1; ring
    · simp only [if_true, continuedFractionPair, hB.1, hB.2]; exact ⟨trivial, by ring⟩
    · simp only [moveTraces]
      convert hG.addBand (hG' G hG x v w hx).1 a using 1; module
    · simp only [undoTraces]
      convert (hG' G hG _ _ _ (hG.addBand hx (-a))).2 using 1 <;> module
  | false, a :: l => by
    obtain ⟨A, B, C, D, hdet, hB, hG'⟩ := exists_slopes_moveTraces true l
    simp only [if_true] at hB
    refine ⟨A - a * C, B - a * D, C, D, ?_, ?_, fun G hG x v w hx => ⟨?_, ?_⟩⟩
    · rw [← hdet]; congr 1; ring
    · simp only [Bool.false_eq_true, if_false, continuedFractionPair, hB.1, hB.2]
      exact ⟨by ring, trivial⟩
    · simp only [moveTraces]
      convert hG.negSlopes (hG.turn (hG.addBand (hG.turn (hG' G hG x v w hx).1) (-a))) using 1 <;>
        module
    · simp only [undoTraces]
      convert (hG' G hG _ _ _ (hG.negSlopes (hG.turn (hG.addBand (hG.turn hx) a)))).2 using 1 <;>
        module

end Canon.UnorientedVirtualTangleDiagram

end
