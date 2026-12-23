import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.EulerFormula
import Canon.Other.Proofs.Lemmas.KnotPolynomial.QHolonomicity.CableLoops

/-!
# The faces of a cable

When every component has at least one parallel, the grid of a crossing with `A` lower and `B`
upper parallels has `(A + 1) (B + 1)` points, one for each corner region. In the frame of a visit
a point is given by its gap among the parallels, counted from the left, and by its place along
the strand. A function of the points that agrees where the grids of consecutive visits meet is
constant round the faces of the cable. Counting the squares, the bands between neighbouring
parallels and the faces of the diagram shows that the cable of a planar diagram is planar.
-/

open Finset

namespace Canon

namespace UnorientedDiagram

/-- A code has at most `n + 2k` faces, for `n` crossings in `k` pieces. -/
theorem numFaces_le_euler (D : UnorientedDiagram) :
    D.numFaces ≤ D.numCrossings + 2 * numClassesUnder D.edge D.turn := by
  have h := D.finrank_range_faceDifference
  have h' := Submodule.finrank_mono (R := ℝ)
    (show LinearMap.range D.faceDifference ≤ D.circulations from
      fun z ⟨f, hf⟩ => hf ▸ D.faceDifference_mem_circulations f)
  rw [D.finrank_circulations] at h'
  omega

end UnorientedDiagram

namespace LinkDiagram

open QHolonomicity (slotPoint slotPoint_edge_symm)

variable (D : LinkDiagram) (j : D.Component → ℕ)

/-- The point at gap `g` and place `q` in the frame of a visit, as a crossing with the gap among
the lower parallels and the height along them. -/
def framePoint (v : Fin D.numCrossings × Bool) (g q : ℕ) : Fin D.numCrossings × ℕ × ℕ :=
  if v.2 then
    if D.isPositive v.1 then (v.1, q, D.strandCopies j v - g)
    else (v.1, D.crossedCopies j v - q, g)
  else (v.1, g, q)

/-- The point in the corner just before a slot of the cable. -/
def cornerPoint (x : Fin (D.cable j).numCrossings × Fin 4) : Fin D.numCrossings × ℕ × ℕ :=
  match (D.cableNumbering j).symm x.1 with
  | ⟨c, a, b⟩ => (c, (a : ℕ) + ![0, 1, 1, 0] x.2,
      ((D.crossingOrder c false b : Fin _) : ℕ) + ![0, 0, 1, 1] x.2)

variable {D j}

/-- The slot at either end of a visit of the cable. -/
theorem slotPoint_symm_apply (e : D.CableCrossing j) (b o : Bool) :
    (slotPoint D j).symm (D.cableVisitEquiv j (e, b), o) =
      ((D.cableNumbering j e : Fin (D.cable j).numCrossings),
        if o then (if b then (if D.isPositive e.1 then 1 else 3) else 2)
        else if b then (if D.isPositive e.1 then 3 else 1) else 0) := by
  change (slotEquiv fun x => D.isPositive ((D.cableNumbering j).symm x).1).symm
    ((D.cableNumbering j).prodCongr (Equiv.refl Bool)
      ((D.cableVisitEquiv j).symm (D.cableVisitEquiv j (e, b))), o) = _
  rw [Equiv.symm_apply_apply]
  refine Prod.ext rfl ?_
  have hp : D.isPositive ((D.cableNumbering j).symm (D.cableNumbering j e)).1 =
      D.isPositive e.1 := by rw [Equiv.symm_apply_apply]
  cases b <;> cases o <;> cases h : D.isPositive e.1 <;>
    simp [slotEquiv, h]

/-- The corners of a crossing of the cable. -/
theorem cornerPoint_numbering (c : Fin D.numCrossings) (k : Fin (D.strandCopies j (c, false)))
    (p : Fin (D.strandCopies j (c, true))) (s : Fin 4) :
    D.cornerPoint j ((D.cableNumbering j ⟨c, k, p⟩ : Fin (D.cable j).numCrossings), s) =
      (c, (k : ℕ) + ![0, 1, 1, 0] s, (D.crossingOrder c false p : ℕ) + ![0, 0, 1, 1] s) := by
  unfold cornerPoint
  erw [Equiv.symm_apply_apply]

/-- The two ends of a visit of the cable, with the corners on either side of them. -/
theorem cornerPoint_slotPoint (a : D.CableVisit j) (o : Bool) :
    D.cornerPoint j ((slotPoint D j).symm (a, o)) =
        D.framePoint j a.1 (a.2.1 + o.toNat) (a.2.2 + o.toNat) ∧
      D.cornerPoint j ((D.cable j).turn ((slotPoint D j).symm (a, o))) =
        D.framePoint j a.1 (a.2.1 + (!o).toNat) (a.2.2 + o.toNat) := by
  obtain ⟨⟨⟨c, k, p⟩, b⟩, rfl⟩ := (D.cableVisitEquiv j).surjective a
  have hx := slotPoint_symm_apply (j := j) ⟨c, k, p⟩ b o
  have hk := k.isLt
  have hp := p.isLt
  rw [hx]
  refine (and_congr (Eq.congr_left (cornerPoint_numbering c k p _))
    (Eq.congr_left (cornerPoint_numbering c k p _))).2 ?_
  cases b
  · change _ = D.framePoint j (c, false) _ ((D.crossingOrder c false p : ℕ) + _) ∧
      _ = D.framePoint j (c, false) _ ((D.crossingOrder c false p : ℕ) + _)
    change _ = D.framePoint j (c, false) ((k : ℕ) + _) _ ∧
      _ = D.framePoint j (c, false) ((k : ℕ) + _) _
    cases o <;> simp [framePoint]
  · change _ = D.framePoint j (c, true) ((p : ℕ) + _) ((D.crossingOrder c true k : ℕ) + _) ∧
      _ = D.framePoint j (c, true) ((p : ℕ) + _) ((D.crossingOrder c true k : ℕ) + _)
    cases o <;> cases h : D.isPositive c <;>
      simp [framePoint, crossingOrder, crossedCopies, h, Fin.val_rev] <;> omega

variable (D j)

/-- A function of the points agrees where the grids of consecutive visits meet. -/
def IsGlued {α : Type*} (F : Fin D.numCrossings × ℕ × ℕ → α) : Prop :=
  ∀ v, ∀ g ≤ D.strandCopies j v,
    F (D.framePoint j v g (D.crossedCopies j v)) = F (D.framePoint j (D.nextVisit v) g 0)

variable {D j}

theorem crossedCopies_pos (hj : ∀ i, 0 < j i) (v : Fin D.numCrossings × Bool) :
    0 < D.crossedCopies j v := hj _

theorem nextCrossed_eq_nextVisit (hj : ∀ i, 0 < j i)
    (v : {v // 0 < D.crossedCopies j v}) : (D.nextCrossed j v).1 = D.nextVisit v.1 := by
  change D.nextVisit^[returnTime D.nextVisit (fun w => 0 < D.crossedCopies j w) v.1 + 1] v.1 =
    D.nextVisit v.1
  rw [returnTime_eq_zero D.nextVisit (fun w => 0 < D.crossedCopies j w) v.2
    (crossedCopies_pos hj _)]
  rfl

/-- Where a parallel leaves a grid it enters that of the next visit. -/
theorem cableSuccessor_last (hj : ∀ i, 0 < j i) {a : D.CableVisit j}
    (h : ¬ (a.2.2 : ℕ) + 1 < D.crossedCopies j a.1) :
    (D.cableSuccessor j a).1 = D.nextVisit a.1 ∧
      ((D.cableSuccessor j a).2.1 : ℕ) = a.2.1 ∧ ((D.cableSuccessor j a).2.2 : ℕ) = 0 := by
  rw [show D.cableSuccessor j a = _ from dif_neg h]
  exact ⟨nextCrossed_eq_nextVisit hj _, rfl, rfl⟩

theorem IsGlued.cableSuccessor {α : Type*} {F : Fin D.numCrossings × ℕ × ℕ → α}
    (hF : D.IsGlued j F) (hj : ∀ i, 0 < j i) (a : D.CableVisit j) (e : ℕ) (he : e ≤ 1) :
    F (D.framePoint j a.1 (a.2.1 + e) (a.2.2 + 1)) =
      F (D.framePoint j (D.cableSuccessor j a).1 ((D.cableSuccessor j a).2.1 + e)
        (D.cableSuccessor j a).2.2) := by
  by_cases h : (a.2.2 : ℕ) + 1 < D.crossedCopies j a.1
  · rw [show D.cableSuccessor j a = ⟨a.1, a.2.1, ⟨a.2.2 + 1, h⟩⟩ from dif_pos h]
  · obtain ⟨h1, h2, h3⟩ := cableSuccessor_last hj h
    have := a.2.2.isLt
    have := a.2.1.isLt
    rw [show (a.2.2 : ℕ) + 1 = D.crossedCopies j a.1 by omega, h2, h3, h1]
    exact hF _ _ (by omega)

/-- A glued function of the points is constant round the faces of the cable. -/
theorem IsGlued.cornerPoint_turn_edge {α : Type*} {F : Fin D.numCrossings × ℕ × ℕ → α}
    (hF : D.IsGlued j F) (hj : ∀ i, 0 < j i) (x : Fin (D.cable j).numCrossings × Fin 4) :
    F (D.cornerPoint j ((D.cable j).turn ((D.cable j).edge x))) = F (D.cornerPoint j x) := by
  obtain ⟨⟨a, o⟩, rfl⟩ := (slotPoint D j).symm.surjective x
  cases o
  · obtain ⟨b, rfl⟩ := (D.cableSuccessor j).surjective a
    rw [← slotPoint_edge_symm D j b, UnorientedDiagram.edge_edge, slotPoint_edge_symm D j b,
      (cornerPoint_slotPoint _ _).1, (cornerPoint_slotPoint _ _).2]
    simpa using hF.cableSuccessor hj b 0 zero_le_one
  · rw [slotPoint_edge_symm D j a, (cornerPoint_slotPoint _ _).1, (cornerPoint_slotPoint _ _).2]
    simpa using (hF.cableSuccessor hj a 1 le_rfl).symm

section Planar

variable (D j)

/-- The slot of a crossing of the diagram in whose corner an extreme point of its grid lies. -/
def extremeSlot (z : Fin D.numCrossings × ℕ × ℕ) : Fin D.numCrossings × Fin 4 :=
  (z.1, if z.2.1 = 0 then (if z.2.2 = 0 then 0 else 3) else if z.2.2 = 0 then 1 else 2)

/-- The square, the band between neighbouring parallels or the face of the diagram that a point
lies in. -/
def regionLabel (z : Fin D.numCrossings × ℕ × ℕ) :
    (Fin D.numCrossings × ℕ × ℕ) ⊕ (((Fin D.numCrossings × Bool) × ℕ) ⊕ Quotient D.faceSetoid) :=
  if 0 < z.2.1 ∧ z.2.1 < D.strandCopies j (z.1, false) then
    if z.2.2 = 0 then .inr (.inl (D.nextVisit.symm (z.1, false), z.2.1))
    else if z.2.2 = D.strandCopies j (z.1, true) then .inr (.inl ((z.1, false), z.2.1))
    else .inl z
  else if 0 < z.2.2 ∧ z.2.2 < D.strandCopies j (z.1, true) then
    if D.isPositive z.1 then
      if z.2.1 = 0 then
        .inr (.inl (D.nextVisit.symm (z.1, true), D.strandCopies j (z.1, true) - z.2.2))
      else .inr (.inl ((z.1, true), D.strandCopies j (z.1, true) - z.2.2))
    else if z.2.1 = 0 then .inr (.inl ((z.1, true), z.2.2))
      else .inr (.inl (D.nextVisit.symm (z.1, true), z.2.2))
  else .inr (.inr (Quotient.mk'' (extremeSlot D z)))

variable {D j}

theorem mk_turn_outSlot (v : Fin D.numCrossings × Bool) :
    (Quotient.mk'' (D.turn (v.1, D.outSlot v.1 v.2)) : Quotient D.faceSetoid) =
        Quotient.mk'' ((D.nextVisit v).1, D.inSlot (D.nextVisit v).1 (D.nextVisit v).2) ∧
      (Quotient.mk'' (v.1, D.outSlot v.1 v.2) : Quotient D.faceSetoid) =
        Quotient.mk'' (D.turn ((D.nextVisit v).1, D.inSlot (D.nextVisit v).1 (D.nextVisit v).2)) := by
  have he : D.edge (v.1, D.outSlot v.1 v.2) =
      ((D.nextVisit v).1, D.inSlot (D.nextVisit v).1 (D.nextVisit v).2) := D.edge_outSlot v.1 v.2
  have hrel : ∀ x y, D.turn (D.edge x) = y →
      (Quotient.mk'' x : Quotient D.faceSetoid) = Quotient.mk'' y := fun x y h =>
    Quotient.sound (Relation.EqvGen.rel x y (Or.inl h : (fun y => D.turn (D.edge y)) x = y ∨ _))
  exact ⟨(hrel _ _ (by rw [← he, D.edge_edge])).symm, hrel _ _ (by rw [he])⟩

theorem strandCopies_nextVisit (v : Fin D.numCrossings × Bool) :
    D.strandCopies j (D.nextVisit v) = D.strandCopies j v :=
  congrArg j (D.componentAt_nextVisit v)

theorem regionLabel_framePoint (hj : ∀ i, 0 < j i) (v : Fin D.numCrossings × Bool) {g : ℕ}
    (hg : g ≤ D.strandCopies j v) :
    D.regionLabel j (D.framePoint j v g 0) =
      (if g = 0 then .inr (.inr (Quotient.mk'' (v.1, D.inSlot v.1 v.2)))
        else if g = D.strandCopies j v then
          .inr (.inr (Quotient.mk'' (D.turn (v.1, D.inSlot v.1 v.2))))
        else .inr (.inl (D.nextVisit.symm v, g))) ∧
    D.regionLabel j (D.framePoint j v g (D.crossedCopies j v)) =
      (if g = 0 then .inr (.inr (Quotient.mk'' (D.turn (v.1, D.outSlot v.1 v.2))))
        else if g = D.strandCopies j v then .inr (.inr (Quotient.mk'' (v.1, D.outSlot v.1 v.2)))
        else .inr (.inl (v, g))) := by
  obtain ⟨c, b⟩ := v
  have hA : 0 < D.strandCopies j (c, false) := hj _
  have hB : 0 < D.strandCopies j (c, true) := hj _
  rcases Nat.eq_zero_or_pos g with rfl | h0
  · cases b <;> cases h : D.isPositive c <;>
      simp [regionLabel, framePoint, crossedCopies, extremeSlot, inSlot, outSlot,
        UnorientedDiagram.turn, h, hA.ne', hB.ne']
  rcases hg.eq_or_lt with rfl | hlt
  · cases b <;> cases h : D.isPositive c <;>
      simp [regionLabel, framePoint, crossedCopies, extremeSlot, inSlot, outSlot,
        UnorientedDiagram.turn, h, hA.ne', hB.ne']
  · cases b <;> cases h : D.isPositive c <;>
      simp [regionLabel, framePoint, crossedCopies, h, h0, h0.ne', hlt, hlt.ne, hA.ne', hB.ne',
        Nat.sub_sub_self hlt.le, Nat.sub_pos_of_lt hlt]

theorem isGlued_regionLabel (hj : ∀ i, 0 < j i) : D.IsGlued j (D.regionLabel j) := by
  intro v g hg
  rw [(regionLabel_framePoint hj v hg).2,
    (regionLabel_framePoint hj (D.nextVisit v) (hg.trans_eq (strandCopies_nextVisit v).symm)).1,
    strandCopies_nextVisit, Equiv.symm_apply_apply]
  obtain ⟨h1, h2⟩ := mk_turn_outSlot v
  split_ifs <;> simp [h1, h2]

theorem exists_cornerPoint_eq (hj : ∀ i, 0 < j i) (v : Fin D.numCrossings × Bool) :
    (∀ g, g < D.strandCopies j v →
        ∃ x, D.cornerPoint j x = D.framePoint j v g 0) ∧
      ∀ g, 0 < g → g ≤ D.strandCopies j v →
        ∃ x, D.cornerPoint j x = D.framePoint j v g (D.crossedCopies j v) := by
  have hC := crossedCopies_pos hj v
  refine ⟨fun g hg => ⟨_, (cornerPoint_slotPoint ⟨v, ⟨g, hg⟩, ⟨0, hC⟩⟩ false).1.trans ?_⟩,
    fun g h0 hg => ⟨_, (cornerPoint_slotPoint
      ⟨v, ⟨g - 1, by omega⟩, ⟨D.crossedCopies j v - 1, by omega⟩⟩ true).1.trans ?_⟩⟩
  · simp
  · simp [Nat.sub_add_cancel h0, Nat.sub_add_cancel hC]

theorem numClassesUnder_turn_cable_le (hj : ∀ i, 0 < j i) :
    numClassesUnder (D.cable j).edge (D.cable j).turn ≤ numClassesUnder D.edge D.turn := by
  classical
  set R := (D.cable j).pieceSetoid with hR
  let pt : D.CableVisit j → Bool → Fin (D.cable j).numCrossings × Fin 4 :=
    fun a o => (slotPoint D j).symm (a, o)
  have hsame : ∀ x y : Fin (D.cable j).numCrossings × Fin 4, x.1 = y.1 → R x y := by
    rintro ⟨c, s⟩ ⟨c', s'⟩ rfl
    have h : ∀ u, R (c, u) (c, u + 1) := fun u => .rel _ _ (Or.inr rfl)
    have h' : ∀ u, R (c, 0) (c, u) := by
      intro u
      fin_cases u
      exacts [R.refl' _, h 0, R.trans' (h 0) (h 1), R.trans' (R.trans' (h 0) (h 1)) (h 2)]
    exact R.trans' (R.symm' (h' s)) (h' s')
  have hfst : ∀ (e : D.CableCrossing j) (b o : Bool),
      (pt (D.cableVisitEquiv j (e, b)) o).1 = D.cableNumbering j e := by
    exact fun e b o => congrArg Prod.fst (slotPoint_symm_apply e b o)
  have hends : ∀ a, R (pt a false) (pt a true) := fun a => by
    obtain ⟨⟨e, b⟩, rfl⟩ := (D.cableVisitEquiv j).surjective a
    exact hsame _ _ ((hfst e b false).trans (hfst e b true).symm)
  have hnext : ∀ a, R (pt a false) (pt (D.cableSuccessor j a) false) := fun a =>
    R.trans' (hends a) (.rel _ _ (Or.inl (slotPoint_edge_symm D j a)))
  have hline : ∀ v (k : Fin (D.strandCopies j v)) (p : Fin (D.crossedCopies j v)),
      R (pt ⟨v, k, ⟨0, p.pos⟩⟩ false) (pt ⟨v, k, p⟩ false) := by
    intro v k
    suffices ∀ (m : ℕ) (hm : m < D.crossedCopies j v),
        R (pt ⟨v, k, ⟨0, by omega⟩⟩ false) (pt ⟨v, k, ⟨m, hm⟩⟩ false) from
      fun p => this p p.isLt
    intro m
    induction m with
    | zero => exact fun _ => R.refl' _
    | succ m ih =>
      intro hm
      refine R.trans' (ih (by omega)) ?_
      have := hnext ⟨v, k, ⟨m, by omega⟩⟩
      rwa [show D.cableSuccessor j ⟨v, k, ⟨m, by omega⟩⟩ = ⟨v, k, ⟨m + 1, hm⟩⟩ from dif_pos hm]
        at this
  let rep : Fin D.numCrossings → Fin (D.cable j).numCrossings × Fin 4 :=
    fun c => (D.cableNumbering j ⟨c, ⟨0, hj _⟩, ⟨0, hj _⟩⟩, 0)
  -- all crossings of a grid are joined along its parallels
  have hgrid : ∀ (e : D.CableCrossing j) (s : Fin 4),
      R (D.cableNumbering j e, s) (rep e.1) := by
    rintro ⟨c, k, p⟩ s
    have hlow : ∀ (k : Fin (D.strandCopies j (c, false))) (p p' : Fin (D.strandCopies j (c, true))),
        R (D.cableNumbering j ⟨c, k, p⟩, 0) (D.cableNumbering j ⟨c, k, p'⟩, 0) := fun k p p' => by
      refine R.trans' (hsame _ _ (hfst ⟨c, k, p⟩ false false).symm) ?_
      refine R.trans' (R.trans' (R.symm' (hline (c, false) k _))
        (hline (c, false) k (D.crossingOrder c false p'))) ?_
      exact hsame _ _ (hfst ⟨c, k, p'⟩ false false)
    have hup : ∀ (k k' : Fin (D.strandCopies j (c, false))) (p : Fin (D.strandCopies j (c, true))),
        R (D.cableNumbering j ⟨c, k, p⟩, 0) (D.cableNumbering j ⟨c, k', p⟩, 0) := fun k k' p => by
      refine R.trans' (hsame _ _ (hfst ⟨c, k, p⟩ true false).symm) ?_
      refine R.trans' (R.trans' (R.symm' (hline (c, true) p _))
        (hline (c, true) p (D.crossingOrder c true k'))) ?_
      exact hsame _ _ (hfst ⟨c, k', p⟩ true false)
    exact R.trans' (hsame _ (D.cableNumbering j ⟨c, k, p⟩, 0) rfl) (R.trans' (hlow k p ⟨0, hj _⟩) (hup k ⟨0, hj _⟩ _))
  have hpt : ∀ a o, R (pt a o) (rep a.1.1) := by
    intro a o
    obtain ⟨⟨⟨c, k, p⟩, b⟩, rfl⟩ := (D.cableVisitEquiv j).surjective a
    rw [show ((D.cableVisitEquiv j (⟨c, k, p⟩, b)).1).1 = c by cases b <;> rfl]
    exact R.trans' (hsame (pt _ o) (D.cableNumbering j ⟨c, k, p⟩, 0) (hfst _ _ _))
      (hgrid ⟨c, k, p⟩ 0)
  have hcross : ∀ v, R (rep v.1) (rep (D.nextVisit v).1) := by
    intro v
    have hC := crossedCopies_pos hj v
    let a : D.CableVisit j := ⟨v, ⟨0, hj _⟩, ⟨D.crossedCopies j v - 1, by omega⟩⟩
    have hnot : ¬ (a.2.2 : ℕ) + 1 < D.crossedCopies j a.1 := by simp only [a]; omega
    refine R.trans' (R.symm' (hpt a true)) (R.trans' (.rel _ _ (Or.inl (slotPoint_edge_symm D j a))) ?_)
    rw [← (cableSuccessor_last hj hnot).1]
    exact hpt _ false
  have hmap : D.pieceSetoid ≤ Setoid.ker fun x => Quotient.mk R (rep x.1) := by
    refine Setoid.eqvGen_le ?_
    rintro x y (rfl | rfl)
    · refine Quotient.sound ?_
      cases ho : D.isOutgoing x
      · have h : D.isOutgoing (D.edge x) = true := by rw [isOutgoing_edge, ho]; rfl
        have he : D.nextVisit (D.visitOfSlot (D.edge x)) = D.visitOfSlot x := by
          refine (congrArg (fun z => D.visitOfSlot (D.edge z)) (D.outSlot_visitOfSlot h)).trans ?_
          rw [D.edge_edge]
        have := hcross (D.visitOfSlot (D.edge x))
        rw [he] at this
        exact R.symm' this
      · have he : D.nextVisit (D.visitOfSlot x) = D.visitOfSlot (D.edge x) :=
          congrArg (fun z => D.visitOfSlot (D.edge z)) (D.outSlot_visitOfSlot ho)
        have := hcross (D.visitOfSlot x)
        rwa [he] at this
    · rfl
  let Φ : Quotient D.pieceSetoid → Quotient R := Quotient.lift _ fun _ _ h => hmap h
  have hsurj : Function.Surjective Φ := fun q => Quotient.inductionOn q fun y => by
    refine ⟨Quotient.mk _ (((D.cableNumbering j).symm y.1).1, 0), Quotient.sound ?_⟩
    refine R.symm' ?_
    have := hgrid ((D.cableNumbering j).symm y.1) y.2
    erw [Equiv.apply_symm_apply] at this
    exact this
  rw [numClassesUnder_eq_card_quotient (D.cable j).edge_injective (D.cable j).turn_injective,
    numClassesUnder_eq_card_quotient D.edge_injective D.turn_injective]
  exact Nat.card_le_card_of_surjective Φ hsurj

/-- In the cable of a planar diagram the regions that meet the squares, the bands and the faces
of the diagram are all the faces, one each, and the pieces are those of the diagram. -/
theorem isPlanar_cable_and_regionLabel (hD : D.IsPlanar) (hj : ∀ i, 0 < j i) :
    ((D.cable j).IsPlanar ∧
        numClassesUnder (D.cable j).edge (D.cable j).turn = numClassesUnder D.edge D.turn) ∧
      ∀ x y, D.regionLabel j (D.cornerPoint j x) = D.regionLabel j (D.cornerPoint j y) →
        (D.cable j).faceSetoid x y := by
  classical
  set E := (D.cable j).toUnorientedDiagram
  let lab : Quotient E.faceSetoid →
      (Fin D.numCrossings × ℕ × ℕ) ⊕ (((Fin D.numCrossings × Bool) × ℕ) ⊕ Quotient D.faceSetoid) :=
    Quotient.lift (fun x => D.regionLabel j (D.cornerPoint j x)) fun x y h => by
      have : E.faceSetoid ≤ Setoid.ker fun x => D.regionLabel j (D.cornerPoint j x) := by
        refine Setoid.eqvGen_le ?_
        rintro x y (rfl | rfl)
        · exact ((isGlued_regionLabel hj).cornerPoint_turn_edge hj x).symm
        · rfl
      exact this h
  let squares : Finset (Fin D.numCrossings × ℕ × ℕ) := univ.biUnion fun c =>
    ({c} : Finset _) ×ˢ (Ioo 0 (D.strandCopies j (c, false)) ×ˢ Ioo 0 (D.strandCopies j (c, true)))
  let bands : Finset ((Fin D.numCrossings × Bool) × ℕ) := univ.biUnion fun v =>
    ({v} : Finset _) ×ˢ Ioo 0 (D.strandCopies j v)
  have hsub : squares.disjSum (bands.disjSum univ) ⊆ univ.image lab := by
    intro z hz
    rw [mem_image]
    suffices ∃ x, D.regionLabel j (D.cornerPoint j x) = z by
      obtain ⟨x, hx⟩ := this
      exact ⟨Quotient.mk _ x, mem_univ _, hx⟩
    rcases mem_disjSum.1 hz with ⟨⟨c, X, Y⟩, hc, rfl⟩ | ⟨r, hr, rfl⟩
    · simp only [squares, mem_biUnion, mem_univ, true_and, mem_product, mem_singleton,
        mem_Ioo] at hc
      obtain ⟨c, rfl, ⟨hX, hX'⟩, hY, hY'⟩ := hc
      refine ⟨(slotPoint D j).symm (⟨(c, false), ⟨X, hX'⟩, ⟨Y, hY'⟩⟩, false), ?_⟩
      rw [(cornerPoint_slotPoint _ _).1]
      simp [framePoint, regionLabel, hX, hX', hY.ne', hY'.ne]
    rcases mem_disjSum.1 hr with ⟨⟨v, g⟩, hv, rfl⟩ | ⟨q, -, rfl⟩
    · simp only [bands, mem_biUnion, mem_univ, true_and, mem_product, mem_singleton,
        mem_Ioo] at hv
      obtain ⟨v, rfl, hg, hg'⟩ := hv
      obtain ⟨x, hx⟩ := (exists_cornerPoint_eq hj v).2 g hg hg'.le
      exact ⟨x, by rw [hx, (regionLabel_framePoint hj v hg'.le).2, if_neg hg.ne', if_neg hg'.ne]⟩
    · induction q using Quotient.inductionOn with | _ x => ?_
      have hS : 0 < D.strandCopies j (D.visitOfSlot x) := hj _
      cases ho : D.isOutgoing x
      · obtain ⟨y, hy⟩ := (exists_cornerPoint_eq hj (D.visitOfSlot x)).1 0 hS
        refine ⟨y, ?_⟩
        rw [hy, (regionLabel_framePoint hj _ (Nat.zero_le _)).1, if_pos rfl,
          D.inSlot_visitOfSlot ho]
      · obtain ⟨y, hy⟩ := (exists_cornerPoint_eq hj (D.visitOfSlot x)).2 _ hS le_rfl
        refine ⟨y, ?_⟩
        rw [hy, (regionLabel_framePoint hj _ le_rfl).2, if_neg hS.ne', if_pos rfl,
          D.outSlot_visitOfSlot ho]
  have hcount := (card_le_card hsub).trans card_image_le
  rw [card_disjSum, card_disjSum, card_univ, card_univ, ← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card] at hcount
  have hsq : squares.card = ∑ c,
      (D.strandCopies j (c, false) - 1) * (D.strandCopies j (c, true) - 1) := by
    rw [card_biUnion]
    · simp [card_product]
    · intro c _ c' _ hne
      exact disjoint_left.2 fun x hx hx' => hne
        ((mem_singleton.1 (mem_product.1 hx).1).symm.trans (mem_singleton.1 (mem_product.1 hx').1))
  have hbd : bands.card = ∑ c,
      ((D.strandCopies j (c, false) - 1) + (D.strandCopies j (c, true) - 1)) := by
    rw [card_biUnion]
    · simp [Fintype.sum_prod_type, add_comm]
    · intro c _ c' _ hne
      exact disjoint_left.2 fun x hx hx' => hne
        ((mem_singleton.1 (mem_product.1 hx).1).symm.trans (mem_singleton.1 (mem_product.1 hx').1))
  have hsum : squares.card + bands.card + D.numCrossings = (D.cable j).numCrossings := by
    rw [hsq, hbd, ← sum_add_distrib]
    refine Eq.trans (b := ∑ c, ((D.strandCopies j (c, false) - 1) *
      (D.strandCopies j (c, true) - 1) + ((D.strandCopies j (c, false) - 1) +
        (D.strandCopies j (c, true) - 1)) + 1)) (by simp [sum_add_distrib]) ?_
    refine sum_congr rfl fun c _ => ?_
    obtain ⟨A, hA⟩ : ∃ A, D.strandCopies j (c, false) = A + 1 :=
      ⟨_, (Nat.succ_pred_eq_of_pos (hj _)).symm⟩
    obtain ⟨B, hB⟩ : ∃ B, D.strandCopies j (c, true) = B + 1 :=
      ⟨_, (Nat.succ_pred_eq_of_pos (hj _)).symm⟩
    rw [hA, hB]
    simp
    ring
  have hfaces : ∀ U : UnorientedDiagram, Nat.card (Quotient U.faceSetoid) = U.numFaces := fun U =>
    (numClassesUnder_eq_card_quotient (U.turn_injective.comp U.edge_injective)
      Function.injective_id).symm
  rw [hfaces D.toUnorientedDiagram] at hcount
  have h0 := (card_image_le (s := univ) (f := lab))
  rw [card_univ, ← Nat.card_eq_fintype_card, hfaces] at h0
  have hle := card_le_card hsub
  rw [card_disjSum, card_disjSum, card_univ, ← Nat.card_eq_fintype_card, hfaces] at hle
  have h1 := E.numFaces_le_euler
  simp only [E] at hle h0 h1
  have h2 := numClassesUnder_turn_cable_le (D := D) hj
  unfold UnorientedDiagram.IsPlanar at hD
  refine ⟨⟨show (D.cable j).numFaces = (D.cable j).numCrossings + 2 * numClassesUnder
    (D.cable j).edge (D.cable j).turn by omega, by omega⟩, fun x y h => Quotient.exact
      (card_image_iff.1 (show (univ.image lab).card = (univ : Finset (Quotient E.faceSetoid)).card
        from ?_) (mem_coe.2 (mem_univ _)) (mem_coe.2 (mem_univ _)) h)⟩
  rw [card_univ, ← Nat.card_eq_fintype_card, hfaces]
  simp only [E]
  omega

/-- The cable of a planar diagram, every component with at least one parallel, is planar. -/
theorem isPlanar_cable (hD : D.IsPlanar) (hj : ∀ i, 0 < j i) : (D.cable j).IsPlanar :=
  (isPlanar_cable_and_regionLabel hD hj).1.1

/-- The cable of a planar diagram has as many pieces with crossings as the diagram. -/
theorem numClassesUnder_turn_cable (hD : D.IsPlanar) (hj : ∀ i, 0 < j i) :
    numClassesUnder (D.cable j).edge (D.cable j).turn = numClassesUnder D.edge D.turn :=
  (isPlanar_cable_and_regionLabel hD hj).1.2

/-- Two corners of the cable of a planar diagram in one region lie in one face. -/
theorem faceSetoid_of_regionLabel_eq (hD : D.IsPlanar) (hj : ∀ i, 0 < j i)
    {x y : Fin (D.cable j).numCrossings × Fin 4}
    (h : D.regionLabel j (D.cornerPoint j x) = D.regionLabel j (D.cornerPoint j y)) :
    (D.cable j).faceSetoid x y :=
  (isPlanar_cable_and_regionLabel hD hj).2 x y h

end Planar

end LinkDiagram

end Canon
