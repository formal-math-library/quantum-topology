import Canon.Other.Proofs.Lemmas.Knot.Tangle.Picture

/-!
# Pictures of crossings and sums

Four paths from a transversal crossing are a picture of the tangle of one crossing, two points are
one of the tangle of two arcs, and pictures of two tangles that meet in two ends of each are one
of their sum when the sum has no free circle.

## Main results

* `Canon.UnorientedVirtualTangleDiagram.Picture.ofCrossing`
* `Canon.UnorientedVirtualTangleDiagram.Picture.ofPoints`
* `Canon.UnorientedVirtualTangleDiagram.Picture.exists_sum`
* `Canon.UnorientedVirtualTangleDiagram.Picture.exists_extendFinset`
-/

noncomputable section

open Set Sum

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

namespace UnorientedVirtualTangleDiagram

lemma numFreeCircles_le_joinLastEnds {b : ℕ} (D : UnorientedVirtualTangleDiagram (b + 2)) :
    D.numFreeCircles ≤ D.joinLastEnds.numFreeCircles :=
  Nat.le_add_right _ _

lemma edge_ne_of_numFreeCircles_joinLastEnds {b : ℕ} (D : UnorientedVirtualTangleDiagram (b + 2))
    (h : D.joinLastEnds.numFreeCircles = 0) :
    D.edge (.inr ⟨b, by omega⟩) ≠ .inr ⟨b + 1, by omega⟩ := fun e => by
  simp [joinLastEnds, e] at h

lemma numFreeCircles_add_le_sum (T S : UnorientedVirtualTangleDiagram 4) :
    T.numFreeCircles + S.numFreeCircles ≤ (T.sum S).numFreeCircles :=
  (numFreeCircles_le_joinLastEnds (b := 2 + 2 + 2)
      ((T.juxtapose S).renumberEnds sumOrder)).trans
    (numFreeCircles_le_joinLastEnds (b := 2 + 2) _)

namespace Picture

variable {A A' dbl : Set E}

/-- Four paths from a crossing of two strands are a picture of the tangle of one crossing. -/
def ofCrossing (positive : Bool) (γ : Fin 4 → ℝ → E) (v : Fin 4 → E)
    (h2 : ∀ s, γ (s + 2) 0 = γ s 0) (hsh : (γ 1 0 0, γ 1 0 1) = (γ 0 0 0, γ 0 0 1))
    (hlt : γ 0 0 2 < γ 1 0 2)
    (hv : ∀ s, 0 < Link.planeCross (v s 0, v s 1) (v (s + 1) 0, v (s + 1) 1))
    (hmem : ∀ s, γ s 0 ∈ dbl) (hnot : ∀ s, ∀ t ∈ Ioc (0 : ℝ) 1, γ s t ∉ dbl)
    (hc : ∀ s, ContinuousOn (γ s) (Icc 0 1))
    (hd : ∀ s, HasDerivWithinAt (γ s) (v s) (Ici 0) 0) :
    (singleCrossing positive).Picture (⋃ s, γ s '' Icc 0 1) dbl where
  pos := Sum.elim (fun x => γ x.2 0) fun i => γ (i - if positive then 1 else 0) 1
  vel x := v x.2
  arc := Sum.elim (fun x => γ x.2) fun i t => γ (i - if positive then 1 else 0) (1 - t)
  pos_add_two _ s := h2 s
  shadow_eq _ := hsh
  height_lt _ := hlt
  cross_pos _ := hv
  pos_inj x y _ := Subsingleton.elim (α := Fin 1) x.1 y.1
  pos_mem x := hmem x.2
  end_notMem _ := hnot _ 1 (right_mem_Ioc.2 one_pos)
  arc_edge x t _ := by
    rcases x with ⟨c, s⟩ | i
    · show γ (s + (if positive then 1 else 0) - if positive then 1 else 0) (1 - t) = _
      rw [add_sub_cancel_right]
      rfl
    · show γ (i - if positive then 1 else 0) t = γ _ (1 - (1 - t))
      rw [sub_sub_cancel]
  arc_zero x := by rcases x with x | i <;> simp
  continuousOn_arc x := by
    rcases x with x | i
    exacts [hc _, (hc _).comp (by fun_prop) fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩]
  arc_notMem x t ht := by
    rcases x with x | i
    exacts [hnot _ t ⟨ht.1, ht.2.le⟩, hnot _ _ ⟨by linarith [ht.2], by linarith [ht.1]⟩]
  germ x := ⟨1, one_pos, by rw [one_smul]; exact hd x.2⟩
  cover q := by
    simp only [mem_iUnion, mem_image]
    constructor
    · rintro ⟨s, t, ht, rfl⟩
      exact ⟨.inl ((0 : Fin 1), s), t, ht, rfl⟩
    · rintro ⟨⟨c, s⟩ | i, t, ht, rfl⟩
      exacts [⟨s, t, ht, rfl⟩, ⟨_, 1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩]

/-- Two points are a picture of the tangle of two arcs. -/
def ofPoints (p q : E) (hp : p ∉ dbl) (hq : q ∉ dbl) :
    zeroTangle.Picture {p, q} dbl where
  pos := Sum.elim (fun x => x.1.elim0) ![p, p, q, q]
  vel x := x.1.elim0
  arc := Sum.elim (fun x => x.1.elim0) fun i _ => ![p, p, q, q] i
  pos_add_two c := c.elim0
  shadow_eq c := c.elim0
  height_lt c := c.elim0
  cross_pos c := c.elim0
  pos_inj x := x.1.elim0
  pos_mem x := x.1.elim0
  end_notMem i := by fin_cases i <;> assumption
  arc_edge x t _ := by
    rcases x with ⟨c, -⟩ | i
    · exact c.elim0
    · fin_cases i <;> rfl
  arc_zero x := by
    rcases x with ⟨c, -⟩ | i
    · exact c.elim0
    · rfl
  continuousOn_arc x := by
    rcases x with ⟨c, -⟩ | i
    · exact c.elim0
    · exact continuousOn_const
  arc_notMem x t _ := by
    rcases x with ⟨c, -⟩ | i
    · exact c.elim0
    · fin_cases i <;> assumption
  germ x := x.1.elim0
  cover a := by
    constructor
    · rintro (rfl | rfl)
      exacts [⟨.inr 0, 0, by simp, rfl⟩, ⟨.inr 2, 0, by simp, rfl⟩]
    · rintro ⟨⟨c, -⟩ | i, t, -, rfl⟩
      · exact c.elim0
      · fin_cases i <;> simp

/-- Two pictures that meet in the ends that a sum joins are a picture of the sum, when the sum
has no free circle. -/
theorem exists_sum {T S : UnorientedVirtualTangleDiagram 4} (P : T.Picture A dbl)
    (Q : S.Picture A' dbl) (h : ∀ x y, P.pos (.inl x) ≠ Q.pos (.inl y))
    (h₂ : P.pos (.inr 2) = Q.pos (.inr 3)) (h₁ : P.pos (.inr 1) = Q.pos (.inr 0))
    (hfree : (T.sum S).numFreeCircles = 0) :
    ∃ R : (T.sum S).Picture (A ∪ A') dbl,
      (fun i => R.pos (.inr i)) =
        ![P.pos (.inr 0), Q.pos (.inr 1), Q.pos (.inr 2), P.pos (.inr 3)] := by
  set D := (T.juxtapose S).renumberEnds sumOrder
  set R₀ : D.Picture (A ∪ A') dbl := (P.juxtapose Q h).renumber sumOrder
  have hT : ∀ (i : Fin (2 + 2 + 2 + 2)) (j : Fin 4), sumOrder.symm i = Fin.castAdd 4 j →
      R₀.pos (.inr i) = P.pos (.inr j) := fun i j e => by
    show ((P.juxtapose Q h).renumber sumOrder).pos _ = _
    rw [renumber_pos_inr, e, juxtapose_pos_castAdd]
  have hS : ∀ (i : Fin (2 + 2 + 2 + 2)) (j : Fin 4), sumOrder.symm i = Fin.natAdd 4 j →
      R₀.pos (.inr i) = Q.pos (.inr j) := fun i j e => by
    show ((P.juxtapose Q h).renumber sumOrder).pos _ = _
    rw [renumber_pos_inr, e, juxtapose_pos_natAdd]
  have hf : D.joinLastEnds.joinLastEnds.numFreeCircles = 0 := hfree
  have hf₁ : D.joinLastEnds.numFreeCircles = 0 :=
    Nat.eq_zero_of_le_zero (hf ▸ numFreeCircles_le_joinLastEnds (b := 2 + 2) _)
  have hne₁ := edge_ne_of_numFreeCircles_joinLastEnds D hf₁
  have hne₂ := edge_ne_of_numFreeCircles_joinLastEnds D.joinLastEnds hf
  have e₁ : R₀.pos (.inr ⟨6, by omega⟩) = R₀.pos (.inr ⟨7, by omega⟩) :=
    ((hT _ 2 rfl).trans h₂).trans (hS _ 3 rfl).symm
  have e₂ : R₀.pos (.inr ⟨4, by omega⟩) = R₀.pos (.inr ⟨5, by omega⟩) :=
    ((hT _ 1 rfl).trans h₁).trans (hS _ 0 rfl).symm
  refine ⟨(R₀.joinLast (b := 2 + 2 + 2) e₁ hne₁).joinLast (b := 2 + 2) ?_ hne₂, funext fun i => ?_⟩
  · erw [joinLast_pos_inr, joinLast_pos_inr]
    exact e₂
  · erw [joinLast_pos_inr, joinLast_pos_inr]
    fin_cases i
    exacts [hT _ 0 rfl, hS _ 1 rfl, hS _ 2 rfl, hT _ 3 rfl]

/-- A picture lengthened at several ends, each by a path that passes over no crossing. -/
theorem exists_extendFinset {b : ℕ} {T : UnorientedVirtualTangleDiagram b} (P : T.Picture A dbl)
    (γ : Fin b → ℝ → E) (s : Finset (Fin b)) (h0 : ∀ i ∈ s, γ i 0 = P.pos (.inr i))
    (hc : ∀ i ∈ s, ContinuousOn (γ i) (Icc 0 1))
    (hd : ∀ i ∈ s, ∀ t ∈ Ioc (0 : ℝ) 1, γ i t ∉ dbl) :
    ∃ R : T.Picture (A ∪ ⋃ i ∈ s, γ i '' Icc 0 1) dbl,
      ∀ i, R.pos (.inr i) = if i ∈ s then γ i 1 else P.pos (.inr i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨P.congrSet (by simp), fun i => by simp [congrSet]⟩
  | insert j s hj ih =>
    obtain ⟨R, hR⟩ := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => hc i (Finset.mem_insert_of_mem hi))
      fun i hi => hd i (Finset.mem_insert_of_mem hi)
    have h0j : γ j 0 = R.pos (.inr j) := by rw [hR, if_neg hj, h0 j (Finset.mem_insert_self j s)]
    have hcj := hc j (Finset.mem_insert_self j s)
    have hdj := hd j (Finset.mem_insert_self j s)
    refine ⟨(R.extend j (γ j) h0j hcj hdj).congrSet ?_, fun i => ?_⟩
    · rw [Finset.set_biUnion_insert, union_assoc, union_comm (γ j '' _)]
    · show (R.extend j (γ j) h0j hcj hdj).pos (.inr i) = _
      rw [extend_pos, hR]
      by_cases e : i = j
      · simp [e]
      · simp [e]

end Picture

end UnorientedVirtualTangleDiagram

end Canon

end
