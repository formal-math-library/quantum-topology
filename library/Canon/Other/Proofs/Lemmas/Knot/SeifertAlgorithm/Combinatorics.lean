import Canon.Other.Proofs.Lemmas.Knot.SeifertAlgorithm.SeifertCircles
import Canon.Other.Proofs.Lemmas.LinkHomology.Lee.Degree

/-!
# The combinatorics of Seifert's algorithm

The cycles of the successor along the Seifert circles are the Seifert circles with crossings. In
a connected diagram they are joined by the crossings, and `k` components, `s` Seifert circles
and `n` crossings satisfy `k + s + 2g = n + 2` for some natural number `g`, the genus of the
surface that the algorithm gives. Planarity is not used.

## Main results

* `Canon.LinkDiagram.card_seifertCycle_add_numFreeCircles`
* `Canon.LinkDiagram.eqvGen_seifertNext`
* `Canon.LinkDiagram.exists_two_mul_add_numSeifertCircles`
-/

noncomputable section

open Finset

namespace Canon.LinkDiagram

variable (D : LinkDiagram)

/-- The negative crossings: the state that smooths along the orientation. -/
private abbrev orientedState : Finset (Fin D.numCrossings) :=
  univ.filter fun c => D.isPositive c = false

/-- The strand that leaves after a slot along its Seifert circle. -/
private def strandAfter (x : Fin D.numCrossings × Fin 4) : Fin D.numCrossings × Bool :=
  if D.isOutgoing x then (x.1, decide (x.2 ≠ 2)) else (x.1, decide (x.2 = 0))

private lemma strandAfter_outSlot (c : Fin D.numCrossings) (b : Bool) :
    D.strandAfter (c, D.outSlot c b) = (c, b) := by
  rw [strandAfter, D.isOutgoing_outSlot, if_pos rfl, D.decide_outSlot_ne_two]

private lemma strandAfter_fst (x : Fin D.numCrossings × Fin 4) : (D.strandAfter x).1 = x.1 := by
  unfold strandAfter
  split <;> rfl

private lemma seifertNext_strandAfter {x : Fin D.numCrossings × Fin 4}
    (h : D.isOutgoing x = true) :
    D.seifertNext (D.strandAfter x) = D.strandAfter (D.edge x) := by
  obtain ⟨c, s⟩ := x
  have h' : D.isOutgoing (D.edge (c, s)) = false := by rw [D.isOutgoing_edge, h]; rfl
  simp only [strandAfter, h, h', if_true, Bool.false_eq_true, if_false, seifertNext,
    Equiv.coe_fn_mk, D.outSlot_decide_ne_two h]

private lemma strandAfter_smoothPartner (x : Fin D.numCrossings × Fin 4) :
    D.strandAfter (D.smoothPartner D.orientedState x) = D.strandAfter x := by
  obtain ⟨c, s⟩ := x
  cases hp : D.isPositive c <;> fin_cases s <;>
    simp [strandAfter, isOutgoing, UnorientedDiagram.smoothPartner, hp]

/-- The Seifert circles are the cycles of the successor along them and the free circles. -/
theorem card_seifertCycle_add_numFreeCircles :
    Nat.card D.SeifertCycle + D.numFreeCircles = D.numSeifertCircles := by
  rw [numSeifertCircles, D.stateCircles_eq]
  congr 1
  symm
  refine Nat.card_eq_of_bijective
    (Quotient.map' D.strandAfter ?_) ⟨?_, fun q => ?_⟩
  · intro x y hxy
    induction hxy with
    | rel x y h =>
      rcases h with rfl | rfl
      · cases h : D.isOutgoing x with
        | true => exact ⟨1, by rw [zpow_one, D.seifertNext_strandAfter h]⟩
        | false =>
          have h' : D.isOutgoing (D.edge x) = true := by rw [D.isOutgoing_edge, h]; rfl
          refine Equiv.Perm.SameCycle.symm ⟨1, ?_⟩
          rw [zpow_one, D.seifertNext_strandAfter h', D.edge_edge]
      · exact ⟨0, (D.strandAfter_smoothPartner x).symm⟩
    | refl x => exact Equiv.Perm.SameCycle.refl _ _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · -- a slot is on the circle of the slot by which the strand after it leaves
    set R := D.stateSetoid D.orientedState
    have hout : ∀ x, R x ((D.strandAfter x).1,
        D.outSlot (D.strandAfter x).1 (D.strandAfter x).2) := by
      rintro ⟨c, s⟩
      have hp : R (c, s) (D.smoothPartner D.orientedState (c, s)) := .rel _ _ (Or.inr rfl)
      cases h : D.isPositive c <;> fin_cases s <;>
        simp [strandAfter, isOutgoing, outSlot, UnorientedDiagram.smoothPartner, h] at hp ⊢ <;>
        exact hp
    have hstep : ∀ v, R (v.1, D.outSlot v.1 v.2)
        ((D.seifertNext v).1, D.outSlot (D.seifertNext v).1 (D.seifertNext v).2) := by
      rintro ⟨c, b⟩
      have h := D.seifertNext_strandAfter (D.isOutgoing_outSlot c b)
      rw [D.strandAfter_outSlot] at h
      rw [h]
      exact R.trans' (.rel _ _ (Or.inl rfl)) (hout (D.edge (c, D.outSlot c b)))
    rintro ⟨x⟩ ⟨y⟩ hxy
    obtain ⟨n, hn⟩ := (Quotient.exact' hxy : D.seifertNext.SameCycle _ _).exists_nat_pow_eq
    have hpow : ∀ (n : ℕ) v, R (v.1, D.outSlot v.1 v.2) (((D.seifertNext ^ n) v).1,
        D.outSlot ((D.seifertNext ^ n) v).1 ((D.seifertNext ^ n) v).2) := by
      intro n
      induction n with
      | zero => exact fun v => R.refl' _
      | succ n ih => intro v; rw [pow_succ', Equiv.Perm.mul_apply]; exact R.trans' (ih v) (hstep _)
    refine Quotient.sound' (R.trans' (hout x) (R.trans' ?_ (R.symm' (hout y))))
    exact hn ▸ hpow n _
  · obtain ⟨⟨c, b⟩⟩ := q
    exact ⟨Quotient.mk'' (c, D.outSlot c b), congrArg _ (D.strandAfter_outSlot c b)⟩

private lemma turn_injective : Function.Injective D.turn := fun _ _ h =>
  Prod.ext (Prod.mk.inj h).1 (add_right_cancel (Prod.mk.inj h).2)

private lemma opposite_injective : Function.Injective D.opposite := fun _ _ h =>
  Prod.ext (Prod.mk.inj h).1 (add_right_cancel (Prod.mk.inj h).2)

/-- A connected diagram with a crossing has no free circle and one piece. -/
private lemma card_pieces (hD : D.toUnorientedDiagram.IsConnected) (hn : 0 < D.numCrossings) :
    D.numFreeCircles = 0 ∧ Nat.card (Quotient (generatedSetoid D.edge D.turn)) = 1 := by
  have h := hD
  rw [UnorientedDiagram.IsConnected, UnorientedDiagram.numPieces,
    numClassesUnder_eq_card_quotient D.edge_injective D.turn_injective] at h
  have : Nonempty (Quotient (generatedSetoid D.edge D.turn)) := ⟨⟦(⟨0, hn⟩, 0)⟧⟩
  have hpos := Nat.card_pos (α := Quotient (generatedSetoid D.edge D.turn))
  omega

/-- A connected diagram with a crossing has no free circle. -/
theorem numFreeCircles_eq_zero (hD : D.toUnorientedDiagram.IsConnected)
    (hn : 0 < D.numCrossings) : D.numFreeCircles = 0 :=
  (D.card_pieces hD hn).1

/-- A connected diagram without crossings is one circle. -/
theorem numFreeCircles_eq_one (hD : D.toUnorientedDiagram.IsConnected)
    (hn : D.numCrossings = 0) : D.numFreeCircles = 1 := by
  have : IsEmpty (Fin D.numCrossings × Fin 4) := ⟨fun x => by have := x.1.isLt; omega⟩
  simpa [UnorientedDiagram.IsConnected, UnorientedDiagram.numPieces, numClassesUnder,
    univ_eq_empty] using hD

/-- In a connected diagram the Seifert circles are joined by the crossings. -/
theorem eqvGen_seifertNext (hD : D.toUnorientedDiagram.IsConnected)
    (v w : Fin D.numCrossings × Bool) :
    Relation.EqvGen (fun v w => D.seifertNext v = w ∨ v.1 = w.1) v w := by
  have : Subsingleton (Quotient (generatedSetoid D.edge D.turn)) :=
    (Nat.card_eq_one_iff_unique.1 (D.card_pieces hD v.1.pos).2).1
  have h : generatedSetoid D.edge D.turn (v.1, D.outSlot v.1 v.2) (w.1, D.outSlot w.1 w.2) :=
    Quotient.exact' (Subsingleton.elim _ _)
  suffices key : ∀ x y, generatedSetoid D.edge D.turn x y →
      Relation.EqvGen (fun v w => D.seifertNext v = w ∨ v.1 = w.1) (D.strandAfter x)
        (D.strandAfter y) by
    simpa [D.strandAfter_outSlot] using key _ _ h
  intro x y hxy
  induction hxy with
  | rel x y h =>
    rcases h with rfl | rfl
    · cases h : D.isOutgoing x with
      | true => exact .rel _ _ (Or.inl (D.seifertNext_strandAfter h))
      | false =>
        have h' : D.isOutgoing (D.edge x) = true := by rw [D.isOutgoing_edge, h]; rfl
        refine .symm _ _ (.rel _ _ (Or.inl ?_))
        rw [D.seifertNext_strandAfter h', D.edge_edge]
    · refine .rel _ _ (Or.inr ?_)
      simp [D.strandAfter_fst, UnorientedDiagram.turn]
  | refl x => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- A diagram with one component is connected. -/
theorem isConnected_of_isKnotDiagram (hK : D.IsKnotDiagram) :
    D.toUnorientedDiagram.IsConnected := by
  rw [UnorientedDiagram.IsKnotDiagram, UnorientedDiagram.numComponents,
    numClassesUnder_eq_card_quotient D.edge_injective D.opposite_injective] at hK
  rw [UnorientedDiagram.IsConnected, UnorientedDiagram.numPieces,
    numClassesUnder_eq_card_quotient D.edge_injective D.turn_injective]
  have hle : generatedSetoid D.edge D.opposite ≤ generatedSetoid D.edge D.turn := by
    refine Setoid.eqvGen_le ?_
    rintro x _ (rfl | rfl)
    · exact .rel _ _ (Or.inl rfl)
    · refine .trans _ (D.turn x) _ (.rel _ _ (Or.inr rfl)) (.rel _ _ (Or.inr ?_))
      simp [UnorientedDiagram.turn, UnorientedDiagram.opposite, add_assoc]
  have h₁ := Setoid.card_quotient_le_of_le_o hle
  rcases isEmpty_or_nonempty (Fin D.numCrossings × Fin 4) with he | ⟨⟨x⟩⟩
  · have h₂ : Nat.card (Quotient (generatedSetoid D.edge D.turn)) = 0 := Nat.card_of_isEmpty
    have h₃ : Nat.card (Quotient (generatedSetoid D.edge D.opposite)) = 0 := Nat.card_of_isEmpty
    omega
  · have : Nonempty (Quotient (generatedSetoid D.edge D.turn)) := ⟨⟦x⟧⟩
    have := Nat.card_pos (α := Quotient (generatedSetoid D.edge D.turn))
    omega

/-- The pieces that are left when the crossings in `U` are kept and the others are smoothed along
the orientation. -/
private def keptStep (U : Finset (Fin D.numCrossings)) (x : Fin D.numCrossings × Fin 4) :
    Fin D.numCrossings × Fin 4 :=
  if x.1 ∈ U then D.turn x else D.smoothPartner D.orientedState x

/-- Replacing smoothings along the orientation by crossings, one at a time, bounds the number of
curves by the number of crossings replaced and twice the pieces that are left. -/
private lemma card_quotient_partlyOrientedPartner_le (U : Finset (Fin D.numCrossings)) :
    Nat.card (Quotient (generatedSetoid D.edge (D.partlyOrientedPartner Uᶜ))) +
        Nat.card (Quotient (generatedSetoid D.edge (D.partlyOrientedPartner univ))) ≤
      U.card + 2 * Nat.card (Quotient (generatedSetoid D.edge (D.keptStep U))) := by
  induction U using Finset.induction_on with
  | empty =>
    have h : D.keptStep ∅ = D.partlyOrientedPartner univ := funext fun x => by
      simp [keptStep, partlyOrientedPartner]
    rw [compl_empty, h, card_empty]
    omega
  | @insert c U hcU ih =>
    set J := generatedSetoid D.edge (D.keptStep U)
    set J' := generatedSetoid D.edge (D.keptStep (insert c U))
    set q : Fin D.numCrossings × Fin 4 := (c, if D.isPositive c then 1 else 3)
    -- the kept pieces contain the curves
    have hle : generatedSetoid D.edge (D.partlyOrientedPartner Uᶜ) ≤ J := by
      refine Setoid.eqvGen_le ?_
      rintro x _ (rfl | rfl)
      · exact .rel _ _ (Or.inl rfl)
      · by_cases hx : x.1 ∈ U
        · refine .trans _ (D.keptStep U x) _ (.rel _ _ (Or.inr rfl)) (.rel _ _ (Or.inr ?_))
          simp [keptStep, partlyOrientedPartner, hx, UnorientedDiagram.turn,
            UnorientedDiagram.opposite, add_assoc]
        · exact .rel _ _ (Or.inr (by simp [keptStep, partlyOrientedPartner, hx]))
    -- one more kept crossing joins the pieces at its two arcs
    have hle' : J' ≤ J ⊔ Relation.EqvGen.setoid fun x y => x = (c, 2) ∧ y = q := by
      set R := J ⊔ Relation.EqvGen.setoid fun x y => x = (c, 2) ∧ y = q
      have hJ : J ≤ R := le_sup_left
      have hpair : R (c, 2) q := (le_sup_right : _ ≤ R) (.rel _ _ ⟨rfl, rfl⟩)
      have hp : ∀ s, R (c, s) (D.smoothPartner D.orientedState (c, s)) := fun s =>
        hJ (.rel _ _ (Or.inr (by simp [keptStep, hcU])))
      have all : ∀ s, R (c, 2) (c, s) := by
        intro s
        have h2 := hp 2
        have h0 := hp 0
        cases hpos : D.isPositive c <;>
          simp [q, UnorientedDiagram.smoothPartner, hpos] at h0 h2 hpair <;> fin_cases s
        exacts [R.trans' hpair (R.symm' h0), h2, R.refl' _, hpair,
          R.trans' hpair (R.symm' h0), hpair, R.refl' _, h2]
      refine Setoid.eqvGen_le ?_
      rintro ⟨d, s⟩ _ (rfl | rfl)
      · exact hJ (.rel _ _ (Or.inl rfl))
      · by_cases hd : d = c
        · subst hd
          simp only [keptStep, mem_insert_self, if_true]
          exact R.trans' (R.symm' (all s)) (all _)
        · refine hJ (.rel _ _ (Or.inr ?_))
          simp [keptStep, hd]
    have hJJ' : Nat.card (Quotient J) ≤ Nat.card (Quotient J') + 1 :=
      Setoid.card_quotient_le_add_one (c, 2) q hle'
    rw [card_insert_of_notMem hcU]
    have key := LinkHomology.isMerge_or_isMerge_of_alternating D.isOutgoing D.edge_edge
      (D.partlyOrientedPartner_involutive (insert c U)ᶜ) D.edge_outgoing
      (D.isOutgoing_partlyOrientedPartner _) (D.partlyOrientedPartner_involutive Uᶜ)
      (D.isOutgoing_partlyOrientedPartner _) (p := (c, 2)) (q := q) rfl
      (by cases hp : D.isPositive c <;> simp [q, isOutgoing, hp])
      (by cases hp : D.isPositive c <;> simp [q, hp])
      (by cases hp : D.isPositive c <;> simp [q, partlyOrientedPartner, hcU,
        UnorientedDiagram.smoothPartner, UnorientedDiagram.opposite, hp])
      (by cases hp : D.isPositive c <;> simp [q, partlyOrientedPartner, hcU,
        UnorientedDiagram.smoothPartner, UnorientedDiagram.opposite, hp])
      (by
        rintro ⟨d, s⟩ h0 h1 h2 h3
        have hd : d ≠ c := by
          rintro rfl
          cases hp : D.isPositive d <;> fin_cases s <;>
            simp [q, partlyOrientedPartner, UnorientedDiagram.opposite, hp] at h0 h1 h2 h3
        simp [partlyOrientedPartner, hd])
    by_cases hrel : J (c, 2) q
    · have hJle : Nat.card (Quotient J) ≤ Nat.card (Quotient J') := by
        refine Setoid.card_quotient_le_of_le_o (hle'.trans (sup_le le_rfl (Setoid.eqvGen_le ?_)))
        rintro _ _ ⟨rfl, rfl⟩
        exact hrel
      obtain ⟨-, h⟩ | ⟨-, h⟩ := key <;> have := h.card_quotient <;> omega
    · obtain ⟨-, h⟩ | ⟨-, h⟩ := key
      · exact absurd (hle (h.eq_joinPair ▸ LinkHomology.joinPair_rel _ _ _)) hrel
      · have := h.card_quotient
        omega

/-- In a connected diagram the numbers `k` of components, `s` of Seifert circles and `n` of
crossings satisfy `k + s + 2g = n + 2` for a natural number `g`. -/
theorem exists_two_mul_add_numSeifertCircles (hD : D.toUnorientedDiagram.IsConnected) :
    ∃ g, 2 * g + D.numComponents + D.numSeifertCircles = D.numCrossings + 2 := by
  suffices hle : D.numComponents + D.numSeifertCircles ≤ D.numCrossings + 2 by
    refine ⟨(D.numCrossings + 2 - D.numComponents - D.numSeifertCircles) / 2, ?_⟩
    have := D.even_numSeifertCircles_add
    rw [Nat.even_iff] at this
    omega
  rcases Nat.eq_zero_or_pos D.numCrossings with hn | hn
  · have hf := D.numFreeCircles_eq_one hD hn
    have : IsEmpty (Fin D.numCrossings × Fin 4) := ⟨fun x => by have := x.1.isLt; omega⟩
    simp [UnorientedDiagram.numComponents, numSeifertCircles, UnorientedDiagram.stateCircles,
      numClassesUnder, univ_eq_empty, hf]
  · obtain ⟨hf, hone⟩ := D.card_pieces hD hn
    have h := D.card_quotient_partlyOrientedPartner_le univ
    have h₁ : D.partlyOrientedPartner univ = D.smoothPartner D.orientedState :=
      funext fun _ => if_pos (mem_univ _)
    have h₂ : D.partlyOrientedPartner ∅ = D.opposite := funext fun _ => if_neg (notMem_empty _)
    have h₃ : D.keptStep univ = D.turn := funext fun _ => if_pos (mem_univ _)
    rw [compl_univ, h₁, h₂, h₃, hone, card_univ, Fintype.card_fin] at h
    rw [numSeifertCircles, D.stateCircles_eq, UnorientedDiagram.numComponents,
      numClassesUnder_eq_card_quotient D.edge_injective D.opposite_injective, hf]
    omega

end Canon.LinkDiagram
