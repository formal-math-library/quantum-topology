import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.RenumberedDrawing
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Sweep.SecondMove
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Sweep.SwitchedRelabel

/-!
# Switched second moves

Switching a set of crossings that contains the two new ones of a second move turns the bigon into
one with the other side below, so the switched move has the two new crossings in the other order:
its target is the switched diagram with these two renumbered, and the two moves are twins.

## Main definitions

* `LinkHomology.Twin.relabelled`: a twin followed by a relabelling;
* `LinkHomology.Twin.exchanged`: a diagram switched, with two crossings exchanged in the order;
* `LinkHomology.ReidemeisterTwoData.switched`: the switched move.

## Main results

* `LinkDiagram.isErasure_switchSet`;
* `LinkHomology.ReidemeisterTwoData.isTwoStep_switched`.
-/

noncomputable section

namespace Canon

open Finset

namespace LinkDiagram

variable {E : LinkDiagram} {U : Finset (Fin E.numCrossings)}

/-- The edges of the switched diagram, slot by slot after turning. -/
theorem edge_switchSet (x : Fin E.numCrossings × Fin 4) :
    (E.switchSet U).edge ((E.rotateSlots (E.switchTurn U)).symm x) =
      (E.rotateSlots (E.switchTurn U)).symm (E.edge x) :=
  congrArg (fun y => (E.rotateSlots (E.switchTurn U)).symm (E.edge y))
    ((E.rotateSlots (E.switchTurn U)).apply_symm_apply x)

/-- Erasing crossings commutes with switching. -/
theorem isErasure_switchSet {D : LinkDiagram} {S : Finset (Fin E.numCrossings)}
    {e : Fin D.numCrossings → Fin E.numCrossings} (h : E.IsErasure S D.toUnorientedDiagram e)
    {T : Finset (Fin D.numCrossings)} (hT : ∀ c, e c ∈ U ↔ c ∈ T)
    (hsign : ∀ c, D.isPositive c = E.isPositive (e c)) :
    (E.switchSet U).IsErasure S (D.switchSet T).toUnorientedDiagram e := by
  have hturn : ∀ c, E.switchTurn U (e c) = D.switchTurn T c := fun c => by
    simp only [switchTurn, hT, ← hsign]
  have hrot : ∀ x : Fin D.numCrossings × Fin 4,
      (E.rotateSlots (E.switchTurn U)).symm (Prod.map e id x) =
        Prod.map e id ((D.rotateSlots (D.switchTurn T)).symm x) := fun x =>
    Prod.ext rfl (congrArg (x.2 - ·) (hturn x.1))
  refine ⟨h.1, h.2.1, fun (x : Fin D.numCrossings × Fin 4) => ?_, ?_⟩
  · obtain ⟨y, rfl⟩ := (D.rotateSlots (D.switchTurn T)).symm.surjective x
    have hpass : ∀ z, (E.rotateSlots (E.switchTurn U)).symm (E.passThrough S z) =
        (E.switchSet U).passThrough S ((E.rotateSlots (E.switchTurn U)).symm z) := by
      rintro ⟨c, u⟩
      show (E.rotateSlots (E.switchTurn U)).symm (if c ∈ S then (c, u + 2) else (c, u)) =
        if c ∈ S then (c, u - E.switchTurn U c + 2) else (c, u - E.switchTurn U c)
      by_cases hc : c ∈ S
      · rw [if_pos hc, if_pos hc]
        exact Prod.ext rfl ((by decide : ∀ u k : Fin 4, u + 2 - k = u - k + 2) u _)
      · rw [if_neg hc, if_neg hc]
        rfl
    have heq := closureUnder_map (E.rotateSlots (E.switchTurn U)).symm (f := E.edge)
      (f' := (E.switchSet U).edge) (g := E.passThrough S)
      (g' := (E.switchSet U).passThrough S) (fun z => (edge_switchSet z).symm) hpass
      (Prod.map e id y)
    have hmem := (Finset.ext_iff.1 heq _).1
      (Finset.mem_image_of_mem (E.rotateSlots (E.switchTurn U)).symm (h.2.2.1 y))
    rw [hrot, hrot] at hmem
    exact (congrArg (Prod.map e id) (edge_switchSet y)) ▸ hmem
  · exact (UnorientedDiagram.numComponents_rotate _ _).trans
      (h.2.2.2.trans (UnorientedDiagram.numComponents_rotate _ _).symm)

end LinkDiagram

namespace LinkHomology

/-- A twin followed by a relabelling. -/
def Twin.relabelled {D E E' : LinkDiagram} (τ : Twin D E) (R : E.Relabelling E') : Twin D E' where
  crossing := τ.crossing.trans R.crossing
  arc := τ.arc
  odd := τ.odd
  point := τ.point.trans R.slotMatch.point
  isPositive_crossing c := (R.isPositive_eq _).trans (τ.isPositive_crossing c)
  markedCircle_point B p q := by
    have h : (symmDiff B τ.arc).map (τ.crossing.trans R.crossing).toEmbedding =
        R.slotMatch.stateEquiv ((symmDiff B τ.arc).map τ.crossing.toEmbedding) := by
      simp [SlotMatch.stateEquiv, LinkDiagram.Relabelling.slotMatch, Finset.map_map]
    rw [h]
    exact (R.slotMatch.circleOf_point_iff _ _ _).trans (τ.markedCircle_point B p q)

/-- The diagram with a set of crossings switched and two crossings exchanged in the order, as a
twin. -/
def Twin.exchanged (D : LinkDiagram) (T : Finset (Fin D.numCrossings))
    (odd : Fin D.numCrossings → Bool) (a b : Fin D.numCrossings) :
    Twin D ((D.switchSet T).renumber (m := D.numCrossings) (Equiv.swap a b)) :=
  (Twin.switchSet D T odd).relabelled
    ((D.switchSet T).renumberRelabelling (m := D.numCrossings) (Equiv.swap a b))

namespace ReidemeisterTwoData

variable {D E : LinkDiagram} (M : ReidemeisterTwoData D E) (T : Finset (Fin D.numCrossings))

/-- The crossings switched in the target: those switched before and the two new ones. -/
def switchedArc : Finset (Fin E.numCrossings) :=
  insert M.crossingA (insert M.crossingB (T.image M.old))

/-- The exchange of the two new crossings. -/
def newSwap : Fin E.numCrossings ≃ Fin E.numCrossings :=
  Equiv.swap M.crossingA M.crossingB

/-- The target of the switched move. -/
abbrev switchedTarget : LinkDiagram :=
  (E.switchSet (M.switchedArc T)).renumber M.newSwap

/-- The slot of the target of the switched move at the place of a slot of the target. -/
def switchedSlot : Fin E.numCrossings × Fin 4 ≃ Fin E.numCrossings × Fin 4 :=
  (E.rotateSlots (E.switchTurn (M.switchedArc T))).symm.trans
    (M.newSwap.prodCongr (Equiv.refl _))

/-- The point of the target of the switched move at the place of a point of the target. -/
def switchedPoint :
    MarkedPoint E.toUnorientedDiagram ≃ MarkedPoint (M.switchedTarget T).toUnorientedDiagram :=
  (M.switchedSlot T).sumCongr (Equiv.refl _)

variable {T}

theorem old_mem_switchedArc (c : Fin D.numCrossings) : M.old c ∈ M.switchedArc T ↔ c ∈ T := by
  simp [switchedArc, M.old_ne_crossingA, M.old_ne_crossingB, M.old_injective.eq_iff]

theorem newSwap_old (c : Fin D.numCrossings) : M.newSwap (M.old c) = M.old c :=
  Equiv.swap_apply_of_ne_of_ne (M.old_ne_crossingA c) (M.old_ne_crossingB c)

/-- At an old crossing the slots turn as in the switched source. -/
theorem switchedSlot_old (x : Fin D.numCrossings × Fin 4) :
    M.switchedSlot T (Prod.map M.old id x) =
      Prod.map M.old id ((D.rotateSlots (D.switchTurn T)).symm x) := by
  refine Prod.ext (M.newSwap_old x.1) (congrArg (x.2 - ·) ?_)
  show (if M.old x.1 ∈ M.switchedArc T then (if E.isPositive (M.old x.1) then 3 else 1) else 0 :
    Fin 4) = if x.1 ∈ T then (if D.isPositive x.1 then 3 else 1) else 0
  rw [show D.isPositive x.1 = E.isPositive (M.old x.1) from M.isPositive_eq x.1]
  by_cases hx : x.1 ∈ T
  · rw [if_pos hx, if_pos ((M.old_mem_switchedArc x.1).2 hx)]
  · rw [if_neg hx, if_neg (mt (M.old_mem_switchedArc x.1).1 hx)]

theorem switchedSlot_crossingA (v : Fin 4) : M.switchedSlot T (M.crossingA, v) =
    (M.crossingB, v - E.switchTurn (M.switchedArc T) M.crossingA) :=
  Prod.ext (Equiv.swap_apply_left _ _) rfl

theorem switchedSlot_crossingB (v : Fin 4) : M.switchedSlot T (M.crossingB, v) =
    (M.crossingA, v - E.switchTurn (M.switchedArc T) M.crossingB) :=
  Prod.ext (Equiv.swap_apply_right _ _) rfl

theorem edge_switchedSlot (x : Fin E.numCrossings × Fin 4) :
    (M.switchedTarget T).edge (M.switchedSlot T x) = M.switchedSlot T (E.edge x) :=
  (LinkDiagram.renumber_edge (D := E.switchSet (M.switchedArc T)) M.newSwap
    ((E.rotateSlots (E.switchTurn (M.switchedArc T))).symm x)).trans
    (congrArg (Prod.map M.newSwap id) (LinkDiagram.edge_switchSet x))

/-- The two turns at the new crossings are odd. -/
theorem switchTurn_new {x : Fin E.numCrossings} (hx : x = M.crossingA ∨ x = M.crossingB) :
    (E.switchTurn (M.switchedArc T) x : ℕ) % 2 = 1 := by
  have : x ∈ M.switchedArc T := by rcases hx with rfl | rfl <;> simp [switchedArc]
  simp only [LinkDiagram.switchTurn, this, if_true]
  cases E.isPositive x <;> decide

/-- The bigon of the switched move. -/
theorem isBigon_switched :
    (M.switchedTarget T).IsBigon M.crossingA M.crossingB
        (M.t - E.switchTurn (M.switchedArc T) M.crossingB + 1)
        (M.s - E.switchTurn (M.switchedArc T) M.crossingA + 3) ∧
      ((M.t - E.switchTurn (M.switchedArc T) M.crossingB + 1 : Fin 4) : ℕ) % 2 = 0 := by
  have hs := M.s_even
  have ht : (M.t : ℕ) % 2 = 0 := M.t_even
  have hka := M.switchTurn_new (T := T) (Or.inl rfl)
  have hkb := M.switchTurn_new (T := T) (Or.inr rfl)
  obtain ⟨-, h₁, h₂, -⟩ := M.isBigon
  have e₁ := M.edge_switchedSlot (T := T) (M.crossingA, M.s)
  have e₂ := M.edge_switchedSlot (T := T) (M.crossingA, M.s + 3)
  rw [show E.edge (M.crossingA, M.s) = (M.crossingB, M.t) from h₁, M.switchedSlot_crossingA,
    M.switchedSlot_crossingB] at e₁
  rw [show E.edge (M.crossingA, M.s + 3) = (M.crossingB, M.t + 1) from h₂,
    M.switchedSlot_crossingA, M.switchedSlot_crossingB] at e₂
  have key : ∀ s t ka kb : Fin 4, (s : ℕ) % 2 = 0 → (t : ℕ) % 2 = 0 → (ka : ℕ) % 2 = 1 →
      (kb : ℕ) % 2 = 1 → t - kb + 1 + 3 = t - kb ∧ s - ka + 3 + 1 = s - ka ∧
        t + 1 - kb = t - kb + 1 ∧ s + 3 - ka = s - ka + 3 ∧
        ((t - kb + 1 : Fin 4) : ℕ) % 2 = ((s - ka + 3 : Fin 4) : ℕ) % 2 ∧
        ((t - kb + 1 : Fin 4) : ℕ) % 2 = 0 := by decide
  obtain ⟨k₁, k₂, k₃, k₄, hpar, heven⟩ := key M.s M.t _ _ hs ht hka hkb
  rw [k₃, k₄] at e₂
  refine ⟨⟨M.crossingA_ne_crossingB, ?_, ?_, hpar⟩, heven⟩
  · exact (congrArg (M.switchedTarget T).edge e₂.symm).trans ((M.switchedTarget T).edge_edge _)
  · rw [k₁, k₂]
    exact (congrArg (M.switchedTarget T).edge e₁.symm).trans ((M.switchedTarget T).edge_edge _)

/-- Erasing the new crossings of the switched move gives the switched source. -/
theorem isErasure_switched :
    (M.switchedTarget T).IsErasure {M.crossingA, M.crossingB}
      (D.switchSet T).toUnorientedDiagram M.old := by
  have h := LinkDiagram.isErasure_renumber (D := E.switchSet (M.switchedArc T)) M.newSwap
    (LinkDiagram.isErasure_switchSet M.isErasure (U := M.switchedArc T)
      M.old_mem_switchedArc M.isPositive_eq)
  have hset : ({M.crossingA, M.crossingB} : Finset (Fin E.numCrossings)).map
      M.newSwap.toEmbedding = {M.crossingA, M.crossingB} := by
    simp [newSwap, Finset.pair_comm]
  have hold : M.newSwap ∘ M.old = M.old := funext M.newSwap_old
  exact hold ▸ hset ▸ h

/-- The points of the exchanged twin of the target are the switched points. -/
theorem point_exchanged_eq (odd : Fin E.numCrossings → Bool)
    (p : MarkedPoint E.toUnorientedDiagram) :
    (Twin.exchanged E (M.switchedArc T) odd M.crossingA M.crossingB).point p =
      M.switchedPoint T p :=
  (congrFun (slotMatch_point
    (LinkDiagram.renumberRelabelling (E.switchSet (M.switchedArc T)) M.newSwap)) _).trans
    (by rcases p with x | i <;> rfl)

/-- A free circle of the source becomes the same circle in the twin target. -/
theorem markedCircle_switchedPoint_iff (B : Finset (Fin D.numCrossings))
    (p q : MarkedPoint E.toUnorientedDiagram) {S : Finset (Fin E.numCrossings)}
    (hS : S = insert M.crossingB ((symmDiff B T).image M.old)) :
    markedCircle (M.switchedPoint T p) S = markedCircle (M.switchedPoint T q) S ↔
      markedCircle p (M.liftState B) = markedCircle q (M.liftState B) := by
  subst hS
  have hstate : ((symmDiff (M.liftState B) (M.switchedArc T)).map
      ((Equiv.refl _).trans M.newSwap).toEmbedding : Finset (Fin E.numCrossings)) =
      insert M.crossingB ((symmDiff B T).image M.old) := by
    ext x
    rcases (by
      by_cases hA : x = M.crossingA
      · exact Or.inl hA
      by_cases hB : x = M.crossingB
      · exact Or.inr (Or.inl hB)
      obtain ⟨c, hc⟩ := (M.isErasure.2.1 x).2 (by simp [crossingA, crossingB] at hA hB ⊢; tauto)
      exact Or.inr (Or.inr ⟨c, hc⟩) : x = M.crossingA ∨ x = M.crossingB ∨ ∃ c, M.old c = x)
      with rfl | rfl | ⟨c, rfl⟩ <;>
      simp [Finset.mem_map_equiv, newSwap, Finset.mem_symmDiff, switchedArc, liftState,
        M.crossingA_ne_crossingB, M.crossingA_ne_crossingB.symm, M.old_ne_crossingA,
        M.old_ne_crossingB,
        M.old_injective.eq_iff, Equiv.swap_apply_of_ne_of_ne]
  refine Iff.trans ?_
    ((Twin.exchanged E (M.switchedArc T) (fun _ => false) M.crossingA
      M.crossingB).markedCircle_point (M.liftState B) p q)
  rw [M.point_exchanged_eq, M.point_exchanged_eq]
  exact Iff.of_eq (congrArg (fun S : Finset (Fin E.numCrossings) =>
    markedCircle (M.switchedPoint T p) S = markedCircle (M.switchedPoint T q) S) hstate.symm)

/-- **The switched second move.** -/
def switched : ReidemeisterTwoData (D.switchSet T) (M.switchedTarget T) where
  numCrossings_eq := M.numCrossings_eq
  s := M.t - E.switchTurn (M.switchedArc T) M.crossingB + 1
  t := M.s - E.switchTurn (M.switchedArc T) M.crossingA + 3
  s_even := M.isBigon_switched.2
  isBigon := M.isBigon_switched.1
  isErasure := M.isErasure_switched
  isPositive_eq (c : Fin D.numCrossings) := by
    show (if c ∈ T then !D.isPositive c else D.isPositive c) =
      if M.newSwap.symm (M.old c) ∈ M.switchedArc T then !E.isPositive (M.newSwap.symm (M.old c))
      else E.isPositive (M.newSwap.symm (M.old c))
    have hsym : M.newSwap.symm (M.old c) = M.old c :=
      M.newSwap.symm_apply_eq.2 (M.newSwap_old c).symm
    rw [hsym, M.isPositive_eq c]
    simp only [M.old_mem_switchedArc]
    rfl
  freeCircle := fun k => M.switchedPoint T (M.freeCircle k)
  freeCircle_injective := by
    intro k l h
    have := (M.markedCircle_switchedPoint_iff T (M.freeCircle k) (M.freeCircle l)
      (S := {M.crossingB}) (by simp)).1 h
    exact Sum.inr.inj ((markedCircle_inr_eq_iff T).1
      ((M.circlesAgree_identify T (.inr k) (.inr l)).1 this)).symm
  freeCircle_range := by
    intro C
    obtain ⟨q', rfl⟩ := markedCircle_surjective _ C
    obtain ⟨q, rfl⟩ := (M.switchedPoint T).surjective q'
    obtain ⟨p, hp⟩ := M.exists_identify q
    have key : ∀ r, markedCircle (M.switchedPoint T r)
          ({M.crossingB} : Finset (Fin E.numCrossings)) =
        markedCircle (M.switchedPoint T q) ({M.crossingB} : Finset (Fin E.numCrossings)) ↔
        markedCircle r (M.liftState T) = markedCircle (M.identify p) (M.liftState T) := fun r => by
      rw [← hp _ (M.crossingA_not_mem_liftState T) (M.crossingB_mem_liftState T)]
      exact M.markedCircle_switchedPoint_iff T r q (by simp)
    constructor
    · rintro ⟨k, hk⟩ c u h
      have h₁ := (key _).1 hk
      rw [show markedCircle (M.freeCircle k) (M.liftState T) =
        markedCircle (M.identify (.inr k)) (M.liftState T) from rfl,
        M.circlesAgree_identify T (.inr k) p] at h₁
      obtain rfl := (markedCircle_inr_eq_iff T).1 h₁
      obtain ⟨x, hx⟩ := (D.rotateSlots (D.switchTurn T)).symm.surjective (c, u)
      have h₂ := (key (.inl (Prod.map M.old id x))).1 ((congrArg (fun y =>
        markedCircle (Sum.inl y : MarkedPoint (M.switchedTarget T).toUnorientedDiagram) _)
        ((M.switchedSlot_old x).trans (congrArg (Prod.map M.old id) hx))).trans h)
      exact markedCircle_inr_ne_inl _ _ _ ((M.circlesAgree_identify T (.inl x) (.inr k)).1 h₂).symm
    · intro h
      rcases p with x | k
      · refine absurd ?_ (h ((D.rotateSlots (D.switchTurn T)).symm x).1
          ((D.rotateSlots (D.switchTurn T)).symm x).2)
        exact (congrArg (fun y =>
          markedCircle (Sum.inl y : MarkedPoint (M.switchedTarget T).toUnorientedDiagram) _)
          (M.switchedSlot_old x).symm).trans ((key _).2 rfl)
      · exact ⟨k, (key _).2 rfl⟩

/-- **A second move and the switched one are twins.** -/
theorem isTwoStep_switched (odd : Fin D.numCrossings → Bool) (odd' : Fin E.numCrossings → Bool)
    (hodd : ∀ c ∈ T, odd' (M.old c) = odd c) (hne : odd' M.crossingA ≠ odd' M.crossingB) :
    Twin.IsTwoStep (Twin.switchSet D T odd)
      (Twin.exchanged E (M.switchedArc T) odd' M.crossingA M.crossingB) M M.switched where
  crossing_old := M.newSwap_old
  crossing_crossingA := Equiv.swap_apply_left _ _
  crossing_crossingB := Equiv.swap_apply_right _ _
  arc_eq := rfl
  odd_old := hodd
  odd_ne := hne
  identify B p := by
    refine congrArg (fun q => markedCircle q _) ?_
    rw [M.point_exchanged_eq]
    rcases p with x | k
    · exact congrArg Sum.inl (M.switchedSlot_old x)
    · rfl
  inner := by
    rw [M.point_exchanged_eq]
    refine ⟨_, rfl, ?_⟩
    refine Or.inr (Or.inr (Or.inr ((M.switchedSlot_crossingA M.s).trans ?_)))
    exact Prod.ext rfl ((by decide : ∀ u : Fin 4, u = u + 3 + 1) _)

end ReidemeisterTwoData

end LinkHomology

end Canon

end
