import Canon.Other.Proofs.Knot.Tangle.Diagram
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Tactic.FinCases

/-!
# Rational tangles

Codes of four-ended tangle diagrams are summed side by side, turned and closed up. The rational
tangle of a continued fraction is built from bands of crossings by these operations. The four
ends are numbered anticlockwise from the bottom left: `0` SW, `1` SE, `2` NE, `3` NW.
-/

namespace Canon.UnorientedVirtualTangleDiagram

variable {b b' : ℕ}

/-- The slots and ends of a tangle diagram with two more ends, seen among those of the larger
one. -/
def keepEnds (n : ℕ) : (Fin n × Fin 4) ⊕ Fin b → (Fin n × Fin 4) ⊕ Fin (b + 2)
  | .inl a => .inl a
  | .inr i => .inr (Fin.castAdd 2 i)

/-- Forgets the last two ends, with a default for them. -/
def dropEnds {n : ℕ} (dflt : (Fin n × Fin 4) ⊕ Fin b) :
    (Fin n × Fin 4) ⊕ Fin (b + 2) → (Fin n × Fin 4) ⊕ Fin b
  | .inl a => .inl a
  | .inr i => if h : (i : ℕ) < b then .inr ⟨i, h⟩ else dflt

lemma dropEnds_keepEnds {n : ℕ} (d x : (Fin n × Fin 4) ⊕ Fin b) :
    dropEnds d (keepEnds n x) = x := by
  cases x <;> simp [keepEnds, dropEnds]

lemma keepEnds_dropEnds {n : ℕ} (d : (Fin n × Fin 4) ⊕ Fin b)
    {z : (Fin n × Fin 4) ⊕ Fin (b + 2)} (h : z ≠ .inr ⟨b, by omega⟩)
    (h' : z ≠ .inr ⟨b + 1, by omega⟩) : keepEnds n (dropEnds d z) = z := by
  cases z with
  | inl a => rfl
  | inr i =>
    have hi : (i : ℕ) < b := by
      by_contra hb
      rcases (show (i : ℕ) = b ∨ (i : ℕ) = b + 1 by omega) with e | e
      · exact h (congrArg Sum.inr (Fin.ext e))
      · exact h' (congrArg Sum.inr (Fin.ext e))
    simp [dropEnds, keepEnds, hi]

lemma keepEnds_ne {n : ℕ} (x : (Fin n × Fin 4) ⊕ Fin b) (k : Fin (b + 2)) (hk : b ≤ (k : ℕ)) :
    keepEnds n x ≠ .inr k := by
  cases x with
  | inl a => simp [keepEnds]
  | inr i =>
    intro h
    simp only [keepEnds, Sum.inr.injEq] at h
    have := congrArg Fin.val h
    simp at this
    omega

section Glue

variable (D : UnorientedVirtualTangleDiagram (b + 2))

/-- Where an edge leads when it may run on through the join of the last two ends. -/
def throughJoin (x : (Fin D.numCrossings × Fin 4) ⊕ Fin b) :
    (Fin D.numCrossings × Fin 4) ⊕ Fin (b + 2) :=
  let y := D.edge (keepEnds D.numCrossings x)
  if y = .inr ⟨b, by omega⟩ then D.edge (.inr ⟨b + 1, by omega⟩)
  else if y = .inr ⟨b + 1, by omega⟩ then D.edge (.inr ⟨b, by omega⟩)
  else y

lemma throughJoin_spec (x : (Fin D.numCrossings × Fin 4) ⊕ Fin b) :
    keepEnds D.numCrossings (dropEnds x (D.throughJoin x)) = D.throughJoin x ∧
      D.throughJoin x ≠ keepEnds D.numCrossings x := by
  have hp := keepEnds_ne x (⟨b, by omega⟩ : Fin (b + 2)) le_rfl
  have hq := keepEnds_ne x (⟨b + 1, by omega⟩ : Fin (b + 2)) (by simp)
  unfold throughJoin
  simp only
  set k := keepEnds D.numCrossings x with hk
  set p : (Fin D.numCrossings × Fin 4) ⊕ Fin (b + 2) := .inr ⟨b, by omega⟩ with hp'
  set q : (Fin D.numCrossings × Fin 4) ⊕ Fin (b + 2) := .inr ⟨b + 1, by omega⟩ with hq'
  have hpq : p ≠ q := by simp [hp', hq', Fin.ext_iff]
  have hinj : ∀ u v, D.edge u = D.edge v → u = v := fun u v h => D.edge.injective h
  have key : ∀ z, z ≠ p → z ≠ q → z ≠ k →
      keepEnds D.numCrossings (dropEnds x z) = z ∧ z ≠ k :=
    fun z h h' h'' => ⟨keepEnds_dropEnds x h h', h''⟩
  by_cases h1 : D.edge k = p
  · rw [if_pos h1]
    have e : D.edge p = k := by rw [← h1, D.edge_edge]
    refine key _ (fun h => hq ?_) (D.edge_ne q) (fun h => hpq (hinj _ _ (e.trans h.symm)))
    rw [← e, ← h, D.edge_edge]
  · rw [if_neg h1]
    by_cases h2 : D.edge k = q
    · rw [if_pos h2]
      have e : D.edge q = k := by rw [← h2, D.edge_edge]
      refine key _ (D.edge_ne p) (fun h => hp ?_) (fun h => hpq (hinj _ _ (h.trans e.symm)))
      rw [← e, ← h, D.edge_edge]
    · rw [if_neg h2]
      exact key _ h1 h2 (D.edge_ne k)

lemma throughJoin_throughJoin (x : (Fin D.numCrossings × Fin 4) ⊕ Fin b) :
    D.throughJoin (dropEnds x (D.throughJoin x)) = keepEnds D.numCrossings x := by
  have h := (D.throughJoin_spec x).1
  generalize hy : dropEnds x (D.throughJoin x) = y at h
  have hp := keepEnds_ne x (⟨b, by omega⟩ : Fin (b + 2)) le_rfl
  have hq := keepEnds_ne x (⟨b + 1, by omega⟩ : Fin (b + 2)) (by simp)
  unfold throughJoin at h ⊢
  simp only at h ⊢
  rw [h]
  set k := keepEnds D.numCrossings x
  set p : (Fin D.numCrossings × Fin 4) ⊕ Fin (b + 2) := .inr ⟨b, by omega⟩ with hp'
  set q : (Fin D.numCrossings × Fin 4) ⊕ Fin (b + 2) := .inr ⟨b + 1, by omega⟩ with hq'
  have hpq : p ≠ q := by simp [hp', hq', Fin.ext_iff]
  by_cases h1 : D.edge k = p
  · have e : D.edge p = k := by rw [← h1, D.edge_edge]
    simp [h1, D.edge_edge, e, hpq.symm]
  · by_cases h2 : D.edge k = q
    · have e : D.edge q = k := by rw [← h2, D.edge_edge]
      simp [h2, D.edge_edge, e, hpq, hpq.symm]
    · simp [h1, h2, D.edge_edge, hp, hq]

/-- Joins the last two ends by an arc outside the disc; if they were already the ends of one
arc, that arc becomes a free circle. -/
def joinLastEnds : UnorientedVirtualTangleDiagram b where
  numCrossings := D.numCrossings
  numFreeCircles := D.numFreeCircles +
    if D.edge (.inr ⟨b, by omega⟩) = .inr ⟨b + 1, by omega⟩ then 1 else 0
  edge := Function.Involutive.toPerm (fun x => dropEnds x (D.throughJoin x)) fun x => by
    show dropEnds _ (D.throughJoin (dropEnds x (D.throughJoin x))) = x
    rw [throughJoin_throughJoin, dropEnds_keepEnds]
  edge_edge x := by
    show dropEnds _ (D.throughJoin (dropEnds x (D.throughJoin x))) = x
    rw [throughJoin_throughJoin, dropEnds_keepEnds]
  edge_ne x h := (D.throughJoin_spec x).2 <| by
    rw [← (D.throughJoin_spec x).1]
    exact congrArg (keepEnds D.numCrossings) h

end Glue

/-- Renumbers the ends. -/
def renumberEnds (D : UnorientedVirtualTangleDiagram b) (e : Fin b ≃ Fin b') :
    UnorientedVirtualTangleDiagram b' where
  numCrossings := D.numCrossings
  numFreeCircles := D.numFreeCircles
  edge := (Equiv.sumCongr (Equiv.refl _) e).permCongr D.edge
  edge_edge x := by simp [Equiv.permCongr_apply, D.edge_edge]
  edge_ne x h := D.edge_ne ((Equiv.sumCongr (Equiv.refl _) e).symm x) <|
    (Equiv.eq_symm_apply _).2 h

/-- The slots and ends of two diagrams, as those of their juxtaposition. -/
def juxtaposeEquiv (n m b b' : ℕ) :
    ((Fin n × Fin 4) ⊕ Fin b) ⊕ ((Fin m × Fin 4) ⊕ Fin b') ≃
      (Fin (n + m) × Fin 4) ⊕ Fin (b + b') :=
  (Equiv.sumSumSumComm _ _ _ _).trans <| Equiv.sumCongr
    ((Equiv.sumProdDistrib _ _ _).symm.trans (Equiv.prodCongr finSumFinEquiv (Equiv.refl _)))
    finSumFinEquiv

/-- Two tangle diagrams drawn apart, the ends of the first numbered first. -/
def juxtapose (D : UnorientedVirtualTangleDiagram b) (E : UnorientedVirtualTangleDiagram b') :
    UnorientedVirtualTangleDiagram (b + b') where
  numCrossings := D.numCrossings + E.numCrossings
  numFreeCircles := D.numFreeCircles + E.numFreeCircles
  edge := (juxtaposeEquiv _ _ b b').permCongr (Equiv.sumCongr D.edge E.edge)
  edge_edge x := by
    obtain ⟨y, rfl⟩ := (juxtaposeEquiv _ _ b b').surjective x
    cases y <;> simp [Equiv.permCongr_apply, D.edge_edge, E.edge_edge]
  edge_ne x := by
    obtain ⟨y, rfl⟩ := (juxtaposeEquiv _ _ b b').surjective x
    cases y <;> simp [Equiv.permCongr_apply, D.edge_ne, E.edge_ne]

/-- The positions in the list `SW T, SE S, NE S, NW T, SE T, SW S, NE T, NW S` of the ends of two
tangles `T` and `S`. -/
def sumOrder : Fin (4 + 4) ≃ Fin (2 + 2 + 2 + 2) where
  toFun := ![0, 4, 6, 3, 5, 1, 2, 7]
  invFun := ![0, 5, 6, 3, 1, 4, 2, 7]
  left_inv := by decide
  right_inv := by decide

/-- The sum of two four-ended tangles: the second is put on the right of the first and the
neighbouring ends are joined.

-/
def sum (T S : UnorientedVirtualTangleDiagram 4) : UnorientedVirtualTangleDiagram 4 :=
  ((T.juxtapose S).renumberEnds sumOrder).joinLastEnds.joinLastEnds

/-- Turns a four-ended tangle anticlockwise by a right angle. -/
def quarterTurn (T : UnorientedVirtualTangleDiagram 4) : UnorientedVirtualTangleDiagram 4 :=
  T.renumberEnds (Equiv.addRight 1)

/-- Turns a four-ended tangle clockwise by a right angle. -/
def quarterTurnBack (T : UnorientedVirtualTangleDiagram 4) : UnorientedVirtualTangleDiagram 4 :=
  T.renumberEnds (Equiv.addRight (-1))

/-- The tangle of two horizontal arcs.

-/
def zeroTangle : UnorientedVirtualTangleDiagram 4 where
  numCrossings := 0
  numFreeCircles := 0
  edge :=
    { toFun := Sum.map id ![1, 0, 3, 2]
      invFun := Sum.map id ![1, 0, 3, 2]
      left_inv := by
        rintro (⟨c, -⟩ | i)
        · exact c.elim0
        · fin_cases i <;> rfl
      right_inv := by
        rintro (⟨c, -⟩ | i)
        · exact c.elim0
        · fin_cases i <;> rfl }
  edge_edge := by
    rintro (⟨c, -⟩ | i)
    · exact c.elim0
    · fin_cases i <;> rfl
  edge_ne := by
    rintro (⟨c, -⟩ | i)
    · exact c.elim0
    · fin_cases i <;> simp

/-- The tangle of two vertical arcs.

-/
def inftyTangle : UnorientedVirtualTangleDiagram 4 := zeroTangle.quarterTurn

/-- The tangle of one crossing whose upper strand rises from left to right when `positive` holds
and falls otherwise.

-/
def singleCrossing (positive : Bool) : UnorientedVirtualTangleDiagram 4 where
  numCrossings := 1
  numFreeCircles := 0
  edge :=
    { toFun := Sum.elim (fun x => .inr (x.2 + if positive then 1 else 0))
        fun i => .inl (0, i - if positive then 1 else 0)
      invFun := Sum.elim (fun x => .inr (x.2 + if positive then 1 else 0))
        fun i => .inl (0, i - if positive then 1 else 0)
      left_inv := by revert positive; unfold Function.LeftInverse; decide
      right_inv := by revert positive; unfold Function.RightInverse Function.LeftInverse; decide }
  edge_edge := by revert positive; decide
  edge_ne := by rintro (x | i) <;> simp

/-- A horizontal band of `|a|` crossings, all of the sign of `a`.

-/
def integerTangle (a : ℤ) : UnorientedVirtualTangleDiagram 4 :=
  (fun T => T.sum (singleCrossing (decide (0 < a))))^[a.natAbs] zeroTangle

/-- Auxiliary recursion for rational tangles: `horizontal` says whether the band of the first
entry is horizontal. The band of a vertical entry is put on top. -/
def rationalTangleAux : Bool → List ℤ → UnorientedVirtualTangleDiagram 4
  | horizontal, [] => if horizontal then inftyTangle else zeroTangle
  | true, a :: l => (rationalTangleAux false l).sum (integerTangle a)
  | false, a :: l => ((rationalTangleAux true l).quarterTurnBack.sum (integerTangle (-a))).quarterTurn

/-- The rational tangle of a continued fraction `[aₙ, …, a₁]`: horizontal and vertical bands of
crossings in turn, the last one made being the horizontal band of `aₙ`.

-/
def rationalTangle (l : List ℤ) : UnorientedVirtualTangleDiagram 4 := rationalTangleAux true l

/-- The denominator closure: NW is joined to SW and NE to SE.

-/
def denominatorClosure (T : UnorientedVirtualTangleDiagram 4) : UnorientedDiagram :=
  ((T.renumberEnds
    { toFun := ![0, 2, 3, 1]
      invFun := ![0, 3, 1, 2]
      left_inv := by decide
      right_inv := by decide }).joinLastEnds (b := 2)).joinLastEnds.toUnorientedDiagram

/-- The numerator closure: NW is joined to NE and SW to SE.

-/
def numeratorClosure (T : UnorientedVirtualTangleDiagram 4) : UnorientedDiagram :=
  (T.joinLastEnds (b := 2)).joinLastEnds.toUnorientedDiagram

end Canon.UnorientedVirtualTangleDiagram
