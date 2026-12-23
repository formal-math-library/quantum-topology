import Canon.Other.Proofs.Knot.Diagram.Components
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sigma

/-!
# Blackboard cables of link diagrams

A diagram is rebuilt from the signs of its crossings and the order in which they are visited; the
cable replaces each component by parallels in the plane, so that each crossing becomes a grid of
crossings of the same sign.
-/

namespace Canon

namespace LinkDiagram

section OfSuccessor

variable {n : ℕ} (pos : Fin n → Bool)

/-- A slot as a visit of its crossing together with whether it is left (`true`) or entered. -/
def slotEquiv : Fin n × Fin 4 ≃ (Fin n × Bool) × Bool where
  toFun x := ((x.1, decide (x.2 = 1 ∨ x.2 = 3)), ![false, pos x.1, true, !pos x.1] x.2)
  invFun e := (e.1.1, if e.1.2 then (if pos e.1.1 = e.2 then 1 else 3) else (if e.2 then 2 else 0))
  left_inv x := by
    have key : ∀ (p : Bool) (s : Fin 4), (if decide (s = 1 ∨ s = 3) then
        (if p = ![false, p, true, !p] s then (1 : Fin 4) else 3)
        else (if ![false, p, true, !p] s then 2 else 0)) = s := by decide
    exact Prod.ext rfl (key _ _)
  right_inv e := by
    obtain ⟨⟨c, b⟩, o⟩ := e
    cases b <;> cases o <;> cases h : pos c <;> simp [h]

/-- The pairing of the ends of the edges that follows a successor of visits. -/
def endSwap (σ : Equiv.Perm (Fin n × Bool)) : Equiv.Perm ((Fin n × Bool) × Bool) where
  toFun e := if e.2 then (σ e.1, false) else (σ.symm e.1, true)
  invFun e := if e.2 then (σ e.1, false) else (σ.symm e.1, true)
  left_inv e := by obtain ⟨v, o⟩ := e; cases o <;> simp
  right_inv e := by obtain ⟨v, o⟩ := e; cases o <;> simp

/-- The diagram with the given crossing signs and free circles in which the visit of a crossing
(`true` on the upper strand) is followed by its image under `σ`. -/
def ofSuccessor (free : ℕ) (σ : Equiv.Perm (Fin n × Bool)) : LinkDiagram where
  numCrossings := n
  numFreeCircles := free
  edge := (slotEquiv pos).trans ((endSwap σ).trans (slotEquiv pos).symm)
  edge_edge x := by
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
    rw [show endSwap σ (endSwap σ (slotEquiv pos x)) = slotEquiv pos x from
      (endSwap σ).left_inv _, Equiv.symm_apply_apply]
  edge_ne x h := by
    have h' := congrArg (fun y => (slotEquiv pos y).2) h
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply] at h'
    revert h'
    generalize slotEquiv pos x = e
    obtain ⟨v, o⟩ := e
    cases o <;> simp [endSwap]
  isPositive := pos
  edge_outgoing x := by
    change (slotEquiv pos _).2 = !(slotEquiv pos x).2
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
    generalize slotEquiv pos x = e
    obtain ⟨v, o⟩ := e
    cases o <;> simp [endSwap]

end OfSuccessor

section FirstReturn

variable {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) (p : α → Prop) [DecidablePred p]

omit [DecidableEq α] [DecidablePred p] in
theorem exists_iterate_succ {x : α} (hx : p x) : ∃ i < Fintype.card α, p (σ^[i + 1] x) := by
  obtain ⟨a, b, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (Fintype.card α + 1) => σ^[k] x) (by simp)
  wlog hab : (a : ℕ) < b generalizing a b
  · exact this b a hne.symm heq.symm (by have := Fin.val_ne_of_ne hne; omega)
  refine ⟨b - a - 1, by omega, ?_⟩
  have : σ^[(a : ℕ)] (σ^[(b : ℕ) - a] x) = σ^[(a : ℕ)] x := by
    rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hab.le]
    exact heq.symm
  rw [show (b : ℕ) - a - 1 + 1 = b - a by omega, (σ.injective.iterate _) this]
  exact hx

/-- The number of points passed over before a permutation returns to a set. -/
def returnTime (x : α) : ℕ :=
  (List.range (Fintype.card α)).findIdx fun i => decide (p (σ^[i + 1] x))

omit [DecidableEq α] in
theorem returnTime_spec {x : α} (hx : p x) :
    p (σ^[returnTime σ p x + 1] x) ∧ ∀ k < returnTime σ p x, ¬ p (σ^[k + 1] x) := by
  obtain ⟨i, hi, hp⟩ := exists_iterate_succ σ p hx
  have hlt : returnTime σ p x < (List.range (Fintype.card α)).length :=
    List.findIdx_lt_length.2 ⟨i, List.mem_range.2 hi, decide_eq_true hp⟩
  refine ⟨?_, fun k hk => ?_⟩
  · have h := List.findIdx_getElem (w := hlt)
    simpa [returnTime] using h
  · have h := List.not_of_lt_findIdx (p := fun i => decide (p (σ^[i + 1] x))) hk
    simpa using h

omit [DecidableEq α] in
theorem returnTime_eq_zero {x : α} (hx : p x) (h : p (σ x)) : returnTime σ p x = 0 :=
  Nat.eq_zero_of_not_pos fun h0 => (returnTime_spec σ p hx).2 0 h0 h

/-- The first return of a permutation to a set of points. -/
def firstReturn (x : {x // p x}) : {x // p x} :=
  ⟨σ^[returnTime σ p x + 1] x, (returnTime_spec σ p x.2).1⟩

omit [DecidableEq α] in
theorem firstReturn_firstReturn_symm (x : {x // p x}) :
    firstReturn σ.symm p (firstReturn σ p x) = x := by
  set i := returnTime σ p x.1 with hi
  have hinv : ∀ (k : ℕ) y, σ.symm^[k] (σ^[k] y) = y := fun k =>
    Function.LeftInverse.iterate σ.symm_apply_apply k
  have hback : ∀ k ≤ i + 1, σ.symm^[k] (σ^[i + 1] x.1) = σ^[i + 1 - k] x.1 := by
    intro k hk
    conv_lhs => rw [← Nat.add_sub_cancel' hk, Function.iterate_add_apply]
    rw [hinv]
  have hsum := returnTime_spec σ.symm p (firstReturn σ p x).2
  set t := returnTime σ.symm p (firstReturn σ p x).1 with ht
  have hti : t = i := by
    rcases lt_trichotomy t i with h | h | h
    · exfalso
      have h1 : p (σ.symm^[t + 1] (σ^[i + 1] x.1)) := hsum.1
      rw [hback (t + 1) (by omega), show i + 1 - (t + 1) = (i - t - 1) + 1 by omega] at h1
      exact (returnTime_spec σ p x.2).2 (i - t - 1) (by omega) h1
    · exact h
    · exfalso
      refine hsum.2 i h ?_
      show p (σ.symm^[i + 1] (σ^[i + 1] x.1))
      rw [hinv]
      exact x.2
  refine Subtype.ext ?_
  change σ.symm^[t + 1] (σ^[i + 1] x.1) = x.1
  rw [hti, hinv]

/-- The first return as a permutation of the points of the set. -/
def firstReturnPerm : Equiv.Perm {x // p x} where
  toFun := firstReturn σ p
  invFun := firstReturn σ.symm p
  left_inv := firstReturn_firstReturn_symm σ p
  right_inv x := by simpa using firstReturn_firstReturn_symm σ.symm p x

omit [DecidableEq α] in
theorem apply_firstReturn {β : Type*} (f : α → β) (hf : ∀ x, f (σ x) = f x) (x : {x // p x}) :
    f (firstReturn σ p x) = f x := by
  have : ∀ k, f (σ^[k] x.1) = f x.1 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', hf, ih]
  exact this _

end FirstReturn

section Cable

variable (D : LinkDiagram) (j : D.Component → ℕ)

/-- The number of parallels of the strand on which a visit lies. -/
def strandCopies (v : Fin D.numCrossings × Bool) : ℕ := j (D.componentAt v)

/-- The number of parallels that a visit crosses. -/
def crossedCopies (v : Fin D.numCrossings × Bool) : ℕ := D.strandCopies j (v.1, !v.2)

/-- A visit of the cable: a visit of the diagram, the parallel (numbered from the left in the
direction of travel) and the place among the strands crossed there, in the order of travel. -/
abbrev CableVisit : Type :=
  Σ v : Fin D.numCrossings × Bool, Fin (D.strandCopies j v) × Fin (D.crossedCopies j v)

theorem cableVisit_ext {a b : D.CableVisit j} (h : a.1 = b.1) (hk : (a.2.1 : ℕ) = b.2.1)
    (hp : (a.2.2 : ℕ) = b.2.2) : a = b := by
  obtain ⟨v, k, p⟩ := a
  obtain ⟨w, k', p'⟩ := b
  obtain rfl : v = w := h
  obtain rfl : k = k' := Fin.ext hk
  obtain rfl : p = p' := Fin.ext hp
  rfl

/-- The next visit at which something is crossed. -/
def nextCrossed : Equiv.Perm {v // 0 < D.crossedCopies j v} :=
  firstReturnPerm D.nextVisit fun v => 0 < D.crossedCopies j v

theorem strandCopies_nextCrossed (v : {v // 0 < D.crossedCopies j v}) :
    D.strandCopies j (D.nextCrossed j v) = D.strandCopies j v :=
  apply_firstReturn _ _ (D.strandCopies j) (fun w => congrArg j (D.componentAt_nextVisit w)) v

theorem strandCopies_nextCrossed_symm (v : {v // 0 < D.crossedCopies j v}) :
    D.strandCopies j ((D.nextCrossed j).symm v) = D.strandCopies j v := by
  conv_rhs => rw [← (D.nextCrossed j).apply_symm_apply v]
  rw [strandCopies_nextCrossed]

/-- Travelling along the cable. -/
def cableSuccessor : Equiv.Perm (D.CableVisit j) where
  toFun a :=
    if h : (a.2.2 : ℕ) + 1 < D.crossedCopies j a.1 then ⟨a.1, a.2.1, ⟨a.2.2 + 1, h⟩⟩
    else
      ⟨(D.nextCrossed j ⟨a.1, a.2.2.pos⟩).1,
        Fin.cast (D.strandCopies_nextCrossed j _).symm a.2.1,
        ⟨0, (D.nextCrossed j ⟨a.1, a.2.2.pos⟩).2⟩⟩
  invFun a :=
    if (a.2.2 : ℕ) = 0 then
      ⟨((D.nextCrossed j).symm ⟨a.1, a.2.2.pos⟩).1,
        Fin.cast (D.strandCopies_nextCrossed_symm j _).symm a.2.1,
        ⟨D.crossedCopies j ((D.nextCrossed j).symm ⟨a.1, a.2.2.pos⟩).1 - 1,
          Nat.sub_lt ((D.nextCrossed j).symm ⟨a.1, a.2.2.pos⟩).2 one_pos⟩⟩
    else ⟨a.1, a.2.1, ⟨a.2.2 - 1, lt_of_le_of_lt (Nat.sub_le _ _) a.2.2.isLt⟩⟩
  left_inv a := by
    dsimp only
    by_cases h : (a.2.2 : ℕ) + 1 < D.crossedCopies j a.1
    · rw [dif_pos h, if_neg (Nat.succ_ne_zero _)]
      exact D.cableVisit_ext j rfl rfl (by simp)
    · rw [dif_neg h, if_pos rfl]
      refine D.cableVisit_ext j ?_ ?_ ?_
      · simp
      · simp
      · have := a.2.2.isLt
        simp
        omega
  right_inv a := by
    dsimp only
    by_cases h : (a.2.2 : ℕ) = 0
    · rw [if_pos h]
      have hw := ((D.nextCrossed j).symm ⟨a.1, a.2.2.pos⟩).2
      rw [dif_neg (by simp only; omega)]
      refine D.cableVisit_ext j ?_ ?_ ?_
      · simp
      · simp
      · simp [h]
    · rw [if_neg h]
      have := a.2.2.isLt
      rw [dif_pos (by simp only; omega)]
      exact D.cableVisit_ext j rfl rfl (by simp; omega)

/-- The grid of crossings in place of the crossings of the diagram: the lower parallel first. -/
abbrev CableCrossing : Type :=
  Σ c : Fin D.numCrossings, Fin (D.strandCopies j (c, false)) × Fin (D.strandCopies j (c, true))

/-- The order in which a parallel meets the strands that it crosses: upwards or downwards in
their numbering according to the sign of the crossing and the layer. -/
def crossingOrder (c : Fin D.numCrossings) (upper : Bool) {k : ℕ} : Equiv.Perm (Fin k) :=
  if D.isPositive c = upper then Equiv.refl _ else Fin.revPerm

/-- A crossing of the cable with a choice of strand is a visit of the cable. -/
def cableVisitEquiv : D.CableCrossing j × Bool ≃ D.CableVisit j where
  toFun
    | (⟨c, a, b⟩, false) => ⟨(c, false), a, D.crossingOrder c false b⟩
    | (⟨c, a, b⟩, true) => ⟨(c, true), b, D.crossingOrder c true a⟩
  invFun
    | ⟨(c, false), k, p⟩ => (⟨c, k, (D.crossingOrder c false).symm p⟩, false)
    | ⟨(c, true), k, p⟩ => (⟨c, (D.crossingOrder c true).symm p, k⟩, true)
  left_inv := by rintro ⟨⟨c, a, b⟩, _ | _⟩ <;> simp only <;> erw [Equiv.symm_apply_apply]
  right_inv := by rintro ⟨⟨c, _ | _⟩, k, p⟩ <;> simp only <;> erw [Equiv.apply_symm_apply]

/-- A numbering of the crossings of the cable. -/
def cableNumbering : D.CableCrossing j ≃
    Fin (∑ c, D.strandCopies j (c, false) * D.strandCopies j (c, true)) :=
  (Equiv.sigmaCongrRight fun _ => finProdFinEquiv).trans finSigmaFinEquiv

/-- The blackboard cable of a diagram: component `i` becomes `j i` parallels in the plane, all
with its orientation, and each crossing the grid of crossings of the same sign, over where the
original strand was over. A component with no parallel is deleted.

-/
def cable : LinkDiagram :=
  ofSuccessor (fun x => D.isPositive ((D.cableNumbering j).symm x).1)
    (∑ i ∈ Finset.univ.filter (fun i => ∀ v, D.componentAt v = i → D.crossedCopies j v = 0), j i)
    (((D.cableNumbering j).symm.prodCongr (Equiv.refl _)).trans ((D.cableVisitEquiv j).trans
      ((D.cableSuccessor j).trans ((D.cableVisitEquiv j).symm.trans
        ((D.cableNumbering j).prodCongr (Equiv.refl _))))))

end Cable

end LinkDiagram

end Canon
