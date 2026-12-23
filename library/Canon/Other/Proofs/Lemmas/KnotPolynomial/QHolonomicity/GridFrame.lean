import Canon.Other.Proofs.Lemmas.Knot.Cable.Symmetry
import Canon.Other.Proofs.Lemmas.KnotPolynomial.QHolonomicity.CableFrame

/-!
# The grid of a cabled crossing, partly refined

When the crossings of the cable in a set that is closed downwards in every grid are not yet
separated, a grid shows the parallels at a height: each of them has left the crossings below and
meets those above. The places of the parallels at this height are distinct.
-/

namespace Canon.QHolonomicity

open LinkDiagram

variable {D : LinkDiagram} {j : D.Component → ℕ}

/-- The crossing of a visit of the cable. -/
def visitCrossing (a : D.CableVisit j) : Fin (D.cable j).numCrossings :=
  D.cableNumbering j ((D.cableVisitEquiv j).symm a).1

/-- The visit of the left or of the right strand of a crossing of the cable. -/
def sideVisit (x : Fin (D.cable j).numCrossings) (left : Bool) : D.CableVisit j :=
  D.cableVisitEquiv j ((D.cableNumbering j).symm x,
    if left then D.isPositive ((D.cableNumbering j).symm x).1
    else !D.isPositive ((D.cableNumbering j).symm x).1)

@[simp] theorem visitCrossing_sideVisit (x : Fin (D.cable j).numCrossings) (o : Bool) :
    visitCrossing (sideVisit x o) = x := by
  simp only [visitCrossing, sideVisit, Equiv.symm_apply_apply]
  exact (D.cableNumbering j).apply_symm_apply x

theorem isLeftVisit_sideVisit (x : Fin (D.cable j).numCrossings) (o : Bool) :
    isLeftVisit D (sideVisit x o).1 = o := by
  obtain ⟨⟨c, a, b⟩, rfl⟩ := (D.cableNumbering j).surjective x
  simp only [sideVisit, Equiv.symm_apply_apply, isLeftVisit]
  cases o <;> cases hp : D.isPositive c <;> simp [cableVisitEquiv, hp]

theorem sideVisit_visitCrossing (a : D.CableVisit j) :
    sideVisit (visitCrossing a) (isLeftVisit D a.1) = a := by
  obtain ⟨⟨⟨c, u, w⟩, o⟩, rfl⟩ := (D.cableVisitEquiv j).surjective a
  simp only [visitCrossing, sideVisit, Equiv.symm_apply_apply, isLeftVisit]
  cases o <;> cases hp : D.isPositive c <;> simp [cableVisitEquiv, hp]

theorem sideVisit_fst_fst (x : Fin (D.cable j).numCrossings) (o : Bool) :
    (sideVisit x o).1.1 = ((D.cableNumbering j).symm x).1 := by
  obtain ⟨⟨c, a, b⟩, rfl⟩ := (D.cableNumbering j).surjective x
  simp only [sideVisit, Equiv.symm_apply_apply]
  cases o <;> cases D.isPositive c <;> rfl

theorem crossedCopies_eq_of_ne {v v' : Fin D.numCrossings × Bool} (hc : v.1 = v'.1)
    (h : isLeftVisit D v ≠ isLeftVisit D v') : D.crossedCopies j v = D.strandCopies j v' := by
  obtain ⟨c, o⟩ := v
  obtain ⟨c', o'⟩ := v'
  obtain rfl : c = c' := hc
  cases o <;> cases o' <;> simp [isLeftVisit] at h <;> rfl

/-- The left strand meets the right ones from the left, the right strand the left ones from the
right. -/
theorem sideVisit_facts (x : Fin (D.cable j).numCrossings) :
    ((sideVisit x true).2.2 : ℕ) = (sideVisit x false).2.1 ∧
      ((sideVisit x false).2.2 : ℕ) + (sideVisit x true).2.1 + 1 =
        D.crossedCopies j (sideVisit x false).1 := by
  obtain ⟨⟨c, a, b⟩, rfl⟩ := (D.cableNumbering j).surjective x
  have key : ∀ o, sideVisit (D.cableNumbering j ⟨c, a, b⟩) o =
      D.cableVisitEquiv j (⟨c, a, b⟩, if o then D.isPositive c else !D.isPositive c) := by
    intro o
    simp only [sideVisit]
    erw [Equiv.symm_apply_apply]
  have ha := a.isLt
  have hb := b.isLt
  obtain ⟨e1, e2, e3⟩ := D.cableVisitEquiv_val j c a b (D.isPositive c)
  obtain ⟨e4, e5, e6⟩ := D.cableVisitEquiv_val j c a b (!D.isPositive c)
  have kt : sideVisit (D.cableNumbering j ⟨c, a, b⟩) true =
      D.cableVisitEquiv j (⟨c, a, b⟩, D.isPositive c) := key true
  have kf : sideVisit (D.cableNumbering j ⟨c, a, b⟩) false =
      D.cableVisitEquiv j (⟨c, a, b⟩, !D.isPositive c) := key false
  rw [kt, kf, e2, e3, e5, e6, e4]
  cases hp : D.isPositive c <;> simp [crossedCopies, Fin.val_rev] <;> omega

/-- How far a parallel has come: the number of crossings it has left. -/
def pointHeight : ModelPoint D j → ℕ
  | .inl _ => 0
  | .inr (a, _) => (a.2.2 : ℕ) + 1

/-- The parallel of a point. -/
def pointParallel : ModelPoint D j → Parallel D j
  | .inl (q, _) => q
  | .inr (a, _) => ⟨a.1, a.2.1⟩

/-- The place of a parallel that has left a number of crossings, at that height of the grid. -/
def heightPlace (q : Parallel D j) (h : ℕ) : ℤ :=
  if isLeftVisit D q.1 then ((q.2 : ℕ) : ℤ) + h
  else (D.crossedCopies j q.1 : ℤ) + (q.2 : ℕ) - h

/-- A point at the bottom end of an edge inside the grids, above the crossings of `U`. -/
def IsHeightPoint (U : Finset (Fin (D.cable j).numCrossings)) : ModelPoint D j → Prop
  | .inl (_, o) => o = true
  | .inr (a, o) => o = true ∧ visitCrossing a ∈ U

instance (U : Finset (Fin (D.cable j).numCrossings)) :
    DecidablePred (IsHeightPoint (D := D) (j := j) U)
  | .inl _ => inferInstanceAs (Decidable (_ = _))
  | .inr _ => inferInstanceAs (Decidable (_ ∧ _))

/-- The two ends of an edge into a crossing of `U` are hidden. -/
def IsHidden (U : Finset (Fin (D.cable j).numCrossings)) (z : ModelPoint D j) : Prop :=
  ∃ a : D.CableVisit j, visitCrossing a ∈ U ∧
    (z = .inr (a, false) ∨ z = modelEdge (.inr (a, false)))

/-- A set of crossings of the cable closed downwards along the parallels in every grid. -/
def IsLower (U : Finset (Fin (D.cable j).numCrossings)) : Prop :=
  ∀ a b : D.CableVisit j, visitCrossing a ∈ U → b.1 = a.1 → (b.2.1 : ℕ) = a.2.1 →
    (b.2.2 : ℕ) + 1 = a.2.2 → visitCrossing b ∈ U

theorem IsLower.mem_of_le {U : Finset (Fin (D.cable j).numCrossings)} (hU : IsLower U)
    {a b : D.CableVisit j} (ha : visitCrossing a ∈ U) (hv : b.1 = a.1)
    (hk : (b.2.1 : ℕ) = a.2.1) (hle : (b.2.2 : ℕ) ≤ a.2.2) : visitCrossing b ∈ U := by
  obtain ⟨d, hd⟩ := Nat.le.dest hle
  induction d generalizing a with
  | zero => rw [D.cableVisit_ext j hv hk (by omega)]; exact ha
  | succ d ih =>
    let a' : D.CableVisit j := ⟨a.1, a.2.1, ⟨(b.2.2 : ℕ) + d, by have := a.2.2.isLt; omega⟩⟩
    exact ih (a := a') (hU a a' ha rfl rfl (by simp [a']; omega)) hv hk (by simp [a'])
      (by simp [a'])

/-- A visible point at a height has exactly the crossings below it in `U`. -/
theorem mem_iff_lt_pointHeight {U : Finset (Fin (D.cable j).numCrossings)} (hU : IsLower U)
    {z : ModelPoint D j} (hz : IsHeightPoint U z) (hv : ¬ IsHidden U z) {b : D.CableVisit j}
    (hb : b.1 = (pointParallel z).1) (hk : (b.2.1 : ℕ) = (pointParallel z).2) :
    visitCrossing b ∈ U ↔ (b.2.2 : ℕ) < pointHeight z := by
  obtain ⟨q, o⟩ | ⟨a, o⟩ := z
  · obtain rfl : o = true := hz
    simp only [pointHeight, Nat.not_lt_zero, iff_false]
    intro hbU
    simp only [pointParallel] at hb hk
    have h0 : 0 < D.crossedCopies j q.1 := hb ▸ b.2.2.pos
    let a : D.CableVisit j := ⟨q.1, q.2, ⟨0, h0⟩⟩
    exact hv ⟨a, hU.mem_of_le hbU hb.symm (by simp [a, hk]) (Nat.zero_le _), .inr (by
      simp [a, modelEdge])⟩
  · obtain ⟨rfl, haU⟩ := hz
    simp only [pointParallel] at hb hk
    simp only [pointHeight, Nat.lt_succ_iff]
    refine ⟨fun hbU => ?_, fun h => hU.mem_of_le haU hb hk h⟩
    by_contra hlt
    have hp : (a.2.2 : ℕ) + 1 < D.crossedCopies j a.1 := by
      have h1 := b.2.2.isLt
      have h2 := congrArg (D.crossedCopies j) hb
      omega
    let a' : D.CableVisit j := ⟨a.1, a.2.1, ⟨a.2.2 + 1, hp⟩⟩
    refine hv ⟨a', hU.mem_of_le hbU hb.symm (by simp [a', hk]) (by simp [a']; omega), .inr ?_⟩
    simp only [a', modelEdge, Nat.succ_ne_zero, if_false]
    exact congrArg (fun r => Sum.inr (r, true)) (D.cableVisit_ext j rfl rfl (by simp))

theorem pointHeight_le {z : ModelPoint D j} :
    pointHeight z ≤ D.crossedCopies j (pointParallel z).1 := by
  obtain ⟨q, o⟩ | ⟨a, o⟩ := z
  · exact Nat.zero_le _
  · exact a.2.2.isLt

theorem heightPoint_ext {U : Finset (Fin (D.cable j).numCrossings)} {z w : ModelPoint D j}
    (hz : IsHeightPoint U z) (hw : IsHeightPoint U w) (hq : pointParallel z = pointParallel w)
    (hh : pointHeight z = pointHeight w) : z = w := by
  obtain ⟨q, o⟩ | ⟨a, o⟩ := z <;> obtain ⟨q', o'⟩ | ⟨a', o'⟩ := w <;>
    simp only [pointHeight, pointParallel, IsHeightPoint] at hz hw hq hh
  · subst hz hw hq; rfl
  · omega
  · omega
  · obtain ⟨rfl, -⟩ := hz
    obtain ⟨rfl, -⟩ := hw
    have h1 := congrArg Sigma.fst hq
    have h2 : (a.2.1 : ℕ) = a'.2.1 := congrArg (fun r : Parallel D j => (r.2 : ℕ)) hq
    simp only at h1
    exact congrArg (fun r => Sum.inr (r, true)) (D.cableVisit_ext j h1 h2 (by omega))

/-- Visible points at a height in one grid have different places. -/
theorem heightPlace_injective {U : Finset (Fin (D.cable j).numCrossings)} (hU : IsLower U)
    {z w : ModelPoint D j} (hz : IsHeightPoint U z) (hw : IsHeightPoint U w)
    (hzv : ¬ IsHidden U z) (hwv : ¬ IsHidden U w)
    (hc : (pointParallel z).1.1 = (pointParallel w).1.1)
    (he : heightPlace (pointParallel z) (pointHeight z) =
      heightPlace (pointParallel w) (pointHeight w)) : z = w := by
  have lz := pointHeight_le (z := z)
  have lw := pointHeight_le (z := w)
  have kz := (pointParallel z).2.isLt
  have kw := (pointParallel w).2.isLt
  have key := fun {b : D.CableVisit j} h h' => mem_iff_lt_pointHeight hU hz hzv (b := b) h h'
  have key' := fun {b : D.CableVisit j} h h' => mem_iff_lt_pointHeight hU hw hwv (b := b) h h'
  by_cases hs : isLeftVisit D (pointParallel z).1 = isLeftVisit D (pointParallel w).1
  · have hvv : (pointParallel z).1 = (pointParallel w).1 := by
      refine Prod.ext hc ?_
      simp only [isLeftVisit, hc] at hs
      revert hs
      generalize (pointParallel z).1.2 = u
      generalize (pointParallel w).1.2 = u'
      generalize D.isPositive _ = r
      cases r <;> cases u <;> cases u' <;> simp
    rcases lt_trichotomy ((pointParallel z).2 : ℕ) (pointParallel w).2 with hk | hk | hk
    rotate_left
    · refine heightPoint_ext hz hw (Parallel.ext hvv hk) ?_
      have e1 := congrArg (D.crossedCopies j) hvv
      simp only [heightPlace, hvv] at he
      split at he <;> omega
    all_goals exfalso
    all_goals
      have e1 := congrArg (D.crossedCopies j) hvv
      have e2 := congrArg (D.strandCopies j) hvv
      simp only [heightPlace, hvv] at he
    · exact no_overtake hU hw hz hwv hzv hvv.symm hk (by simp only [heightPlace, hvv, he])
    · exact no_overtake hU hz hw hzv hwv hvv hk (by simp only [heightPlace, hvv, he])
  · exfalso
    have hc1 := crossedCopies_eq_of_ne (j := j) hc hs
    have hc2 := crossedCopies_eq_of_ne (j := j) hc.symm (Ne.symm hs)
    rcases hL : isLeftVisit D (pointParallel z).1 with _ | _
    · have hL' : isLeftVisit D (pointParallel w).1 = true := by
        cases h : isLeftVisit D (pointParallel w).1 <;> simp_all
      simp only [heightPlace, hL, hL', Bool.false_eq_true, if_false, if_true] at he
      let a : D.CableVisit j := ⟨(pointParallel w).1, (pointParallel w).2,
        ⟨(pointParallel z).2, by omega⟩⟩
      have ha : sideVisit (visitCrossing a) true = a := by
        conv_rhs => rw [← sideVisit_visitCrossing a, show isLeftVisit D a.1 = true from hL']
      obtain ⟨f1, f2⟩ := sideVisit_facts (visitCrossing a)
      rw [ha] at f1 f2
      have hv' : (sideVisit (visitCrossing a) false).1 = (pointParallel z).1 :=
        eq_of_side hc (by rw [sideVisit_fst_fst, ← sideVisit_fst_fst _ true, ha])
          (hL.trans (isLeftVisit_sideVisit _ false).symm)
      have e1 := congrArg (D.crossedCopies j) hv'
      have hA := key' (b := a) rfl rfl
      have hB := key (b := sideVisit (visitCrossing a) false) hv' (by simpa [a] using f1.symm)
      rw [visitCrossing_sideVisit] at hB
      have p1 : (a.2.1 : ℕ) = (pointParallel w).2 := rfl
      have p2 : (a.2.2 : ℕ) = (pointParallel z).2 := rfl
      have := hA.symm.trans hB
      omega
    · have hL' : isLeftVisit D (pointParallel w).1 = false := by
        cases h : isLeftVisit D (pointParallel w).1 <;> simp_all
      simp only [heightPlace, hL, hL', Bool.false_eq_true, if_false, if_true] at he
      let a : D.CableVisit j := ⟨(pointParallel z).1, (pointParallel z).2,
        ⟨(pointParallel w).2, by omega⟩⟩
      have ha : sideVisit (visitCrossing a) true = a := by
        conv_rhs => rw [← sideVisit_visitCrossing a, show isLeftVisit D a.1 = true from hL]
      obtain ⟨f1, f2⟩ := sideVisit_facts (visitCrossing a)
      rw [ha] at f1 f2
      have hv' : (sideVisit (visitCrossing a) false).1 = (pointParallel w).1 :=
        eq_of_side hc.symm (by rw [sideVisit_fst_fst, ← sideVisit_fst_fst _ true, ha])
          (hL'.trans (isLeftVisit_sideVisit _ false).symm)
      have e1 := congrArg (D.crossedCopies j) hv'
      have hA := key (b := a) rfl rfl
      have hB := key' (b := sideVisit (visitCrossing a) false) hv' (by simpa [a] using f1.symm)
      rw [visitCrossing_sideVisit] at hB
      have p1 : (a.2.1 : ℕ) = (pointParallel z).2 := rfl
      have p2 : (a.2.2 : ℕ) = (pointParallel w).2 := rfl
      have := hA.symm.trans hB
      omega
where
  eq_of_side {v v₁ v₂ : Fin D.numCrossings × Bool} (hc : v₁.1 = v₂.1) (hv : v.1 = v₂.1)
      (hs : isLeftVisit D v₁ = isLeftVisit D v) : v = v₁ := by
    obtain ⟨c, o⟩ := v
    obtain ⟨c₁, o₁⟩ := v₁
    obtain rfl : c = c₁ := hv.trans hc.symm
    cases o <;> cases o₁ <;> simp [isLeftVisit] at hs ⊢
  no_overtake {U : Finset (Fin (D.cable j).numCrossings)} (hU : IsLower U) {z w : ModelPoint D j}
      (hz : IsHeightPoint U z) (hw : IsHeightPoint U w) (hzv : ¬ IsHidden U z)
      (hwv : ¬ IsHidden U w) (hvv : (pointParallel z).1 = (pointParallel w).1)
      (hk : ((pointParallel z).2 : ℕ) < (pointParallel w).2)
      (he : heightPlace (pointParallel z) (pointHeight z) =
        heightPlace (pointParallel w) (pointHeight w)) : False := by
    have lz := pointHeight_le (z := z)
    have lw := pointHeight_le (z := w)
    have kw := (pointParallel w).2.isLt
    have e1 := congrArg (D.crossedCopies j) hvv
    have e2 := congrArg (D.strandCopies j) hvv
    rcases hL : isLeftVisit D (pointParallel z).1 with _ | _
    · have hL' : isLeftVisit D (pointParallel w).1 = false := hvv ▸ hL
      simp only [heightPlace, hL, hL', Bool.false_eq_true, if_false] at he
      -- both are right strands: the lower place is to the right
      let b : D.CableVisit j := ⟨(pointParallel w).1, (pointParallel w).2,
        ⟨pointHeight z, by omega⟩⟩
      let x := visitCrossing b
      have hb : sideVisit x false = b := by
        conv_rhs => rw [← sideVisit_visitCrossing b, show isLeftVisit D b.1 = false from hL']
      obtain ⟨f1, f2⟩ := sideVisit_facts x
      rw [hb] at f1 f2
      let a : D.CableVisit j := sideVisit x true
      let a' : D.CableVisit j := ⟨a.1, a.2.1, ⟨(pointParallel z).2, by
        have := a.2.2.isLt
        simp only [b] at f1
        simp only [a]
        omega⟩⟩
      have hbU : x ∈ U := (mem_iff_lt_pointHeight hU hw hwv (b := b) rfl rfl).2 (by simp [b]; omega)
      have ha'U : visitCrossing a' ∈ U := hU.mem_of_le (a := a) (by simp [a, hbU]) rfl rfl
        (by simp [a', a, b] at f1 ⊢; omega)
      have ha' : sideVisit (visitCrossing a') true = a' := by
        conv_rhs => rw [← sideVisit_visitCrossing a',
          show isLeftVisit D a'.1 = true from isLeftVisit_sideVisit x true]
      obtain ⟨g1, g2⟩ := sideVisit_facts (visitCrossing a')
      rw [ha'] at g1 g2
      have hv' : (sideVisit (visitCrossing a') false).1 = (pointParallel z).1 := by
        refine eq_of_side (congrArg Prod.fst hvv) ?_ (hL.trans (isLeftVisit_sideVisit _ false).symm)
        rw [sideVisit_fst_fst, ← sideVisit_fst_fst _ true, ha']
        show a.1.1 = _
        rw [show a.1.1 = ((D.cableNumbering j).symm x).1 from sideVisit_fst_fst x true,
          ← sideVisit_fst_fst x false, hb]
      have e3 := congrArg (D.crossedCopies j) hv'
      have p1 : (a'.2.1 : ℕ) = (sideVisit x true).2.1 := rfl
      have p2 : (a'.2.2 : ℕ) = (pointParallel z).2 := rfl
      have q1 : (b.2.1 : ℕ) = (pointParallel w).2 := rfl
      have q2 : (b.2.2 : ℕ) = pointHeight z := rfl
      have e4 : D.crossedCopies j b.1 = D.crossedCopies j (pointParallel w).1 := rfl
      have := (mem_iff_lt_pointHeight hU hz hzv (b := sideVisit (visitCrossing a') false) hv'
        (by omega)).1 (by rw [visitCrossing_sideVisit]; exact ha'U)
      omega
    · have hL' : isLeftVisit D (pointParallel w).1 = true := hvv ▸ hL
      simp only [heightPlace, hL, hL', if_true] at he
      let b : D.CableVisit j := ⟨(pointParallel z).1, (pointParallel z).2,
        ⟨pointHeight w, by omega⟩⟩
      let x := visitCrossing b
      have hb : sideVisit x true = b := by
        conv_rhs => rw [← sideVisit_visitCrossing b, show isLeftVisit D b.1 = true from hL]
      obtain ⟨f1, f2⟩ := sideVisit_facts x
      rw [hb] at f1 f2
      let a : D.CableVisit j := sideVisit x false
      let a' : D.CableVisit j := ⟨a.1, a.2.1,
        ⟨D.crossedCopies j a.1 - 1 - (pointParallel w).2, by have := a.2.2.isLt; omega⟩⟩
      have hbU : x ∈ U := (mem_iff_lt_pointHeight hU hz hzv (b := b) rfl rfl).2 (by simp [b]; omega)
      have ha'U : visitCrossing a' ∈ U := hU.mem_of_le (a := a) (by simp [a, hbU]) rfl rfl
        (by simp [a', a, b] at f2 ⊢; omega)
      have ha' : sideVisit (visitCrossing a') false = a' := by
        conv_rhs => rw [← sideVisit_visitCrossing a',
          show isLeftVisit D a'.1 = false from isLeftVisit_sideVisit x false]
      obtain ⟨g1, g2⟩ := sideVisit_facts (visitCrossing a')
      rw [ha'] at g1 g2
      have hv' : (sideVisit (visitCrossing a') true).1 = (pointParallel w).1 := by
        refine eq_of_side rfl ?_ (hL'.trans (isLeftVisit_sideVisit _ true).symm)
        rw [sideVisit_fst_fst, ← sideVisit_fst_fst _ false, ha']
        show a.1.1 = _
        rw [show a.1.1 = ((D.cableNumbering j).symm x).1 from sideVisit_fst_fst x false,
          ← sideVisit_fst_fst x true, hb]
        exact congrArg Prod.fst hvv
      have hcr : D.crossedCopies j a.1 = D.strandCopies j (pointParallel w).1 :=
        crossedCopies_eq_of_ne (by
          rw [show a.1.1 = ((D.cableNumbering j).symm x).1 from sideVisit_fst_fst x false,
            ← sideVisit_fst_fst x true, hb]
          exact congrArg Prod.fst hvv)
          (by rw [isLeftVisit_sideVisit, hL']; exact Bool.false_ne_true)
      have p1 : (a'.2.1 : ℕ) = (sideVisit x false).2.1 := rfl
      have p2 : (a'.2.2 : ℕ) = D.crossedCopies j a.1 - 1 - (pointParallel w).2 := rfl
      have p3 : D.crossedCopies j a'.1 = D.crossedCopies j a.1 := rfl
      have p4 :
          D.crossedCopies j (sideVisit (visitCrossing a') false).1 = D.crossedCopies j a.1 := by
        rw [ha']
      have p5 : D.crossedCopies j (sideVisit x false).1 = D.crossedCopies j a.1 := rfl
      have q1 : (b.2.1 : ℕ) = (pointParallel z).2 := rfl
      have q2 : (b.2.2 : ℕ) = pointHeight w := rfl
      have := (mem_iff_lt_pointHeight hU hw hwv (b := sideVisit (visitCrossing a') true) hv'
        (by omega)).1 (by rw [visitCrossing_sideVisit]; exact ha'U)
      omega

end Canon.QHolonomicity
