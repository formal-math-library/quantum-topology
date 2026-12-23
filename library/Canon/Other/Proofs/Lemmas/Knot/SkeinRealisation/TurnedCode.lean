import Canon.Other.Proofs.Knot.Diagram.Smoothing
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Visits
import Canon.Other.Proofs.Lemmas.Knot.SkeinRealisation.TurnedComponent
import Canon.Other.Proofs.Lemmas.Knot.StateCircles
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.ArcFunction
import Mathlib.Data.Set.Card

/-!
# The code of a turned component

Let a component pass a crossing twice. In the smoothing against the orientation the visits from
the upper to the lower branch are met in their order and the others backwards. A code that follows
this order, with the signs changed where one branch is run backwards, is that smoothing.
-/

noncomputable section

open Set Function

namespace Canon

/-- Distances forwards between two points of one turn. -/
lemma circleGap_eq_ite_of_mem_Ioc {a b : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1) (hb : b ∈ Ioc (0 : ℝ) 1) :
    circleGap a b = if a < b then b - a else b - a + 1 := by
  obtain ⟨ha₀, ha₁⟩ := ha
  obtain ⟨hb₀, hb₁⟩ := hb
  split_ifs with h
  · exact circleGap_eq (by linarith) (by linarith) ⟨0, by simp⟩
  · exact circleGap_eq (by linarith) (by linarith) ⟨1, by push_cast; ring⟩

namespace LinkDiagram

variable {D E : LinkDiagram} {ι : Type*} {v : Fin D.numCrossings × Bool → ι × ℝ}
  {c : Fin D.numCrossings}

/-- A visit and the visit that its outgoing edge leads to. -/
lemma FollowsOrder.spec_of_edge (hv : D.FollowsOrder v) {x y : Fin D.numCrossings × Bool}
    (h : D.edge (x.1, D.outSlot x.1 x.2) = (y.1, D.inSlot y.1 y.2)) :
    (v y).1 = (v x).1 ∧
      ∀ z, (v z).1 = (v x).1 → circleGap (v x).2 (v y).2 ≤ circleGap (v x).2 (v z).2 := by
  obtain ⟨y', hy', hc, hmin⟩ := hv.2 x
  obtain rfl := inSlot_injective (h.symm.trans hy')
  exact ⟨hc, hmin⟩

/-- The distance forwards from the upper branch of a crossing to a visit. -/
def visitOffset (v : Fin D.numCrossings × Bool → ι × ℝ) (c : Fin D.numCrossings)
    (x : Fin D.numCrossings × Bool) : ℝ :=
  circleGap (v (c, true)).2 (v x).2

open Classical in
/-- The position of a visit on a component turned at `c`. -/
def turnVisit (v : Fin D.numCrossings × Bool → ι × ℝ) (c : Fin D.numCrossings)
    (x : Fin D.numCrossings × Bool) : ι × ℝ :=
  if (v x).1 = (v (c, true)).1 then
    ((v x).1, turnTime (visitOffset v c (c, false)) (visitOffset v c x))
  else v x

open Classical in
/-- Whether a visit is run backwards once the component is turned at `c`. -/
def turnBack (v : Fin D.numCrossings × Bool → ι × ℝ) (c : Fin D.numCrossings)
    (x : Fin D.numCrossings × Bool) : Bool :=
  decide ((v x).1 = (v (c, true)).1 ∧ visitOffset v c (c, false) ≤ visitOffset v c x)

/-- Turning keeps the component of each visit. -/
lemma turnVisit_fst (x : Fin D.numCrossings × Bool) : (turnVisit v c x).1 = (v x).1 := by
  unfold turnVisit
  split_ifs <;> rfl

/-- Seen from the upper branch of `c`, an edge leads to the next larger offset, and from that
branch itself to the least one. -/
lemma FollowsOrder.le_visitOffset (hv : D.FollowsOrder v) {x y : Fin D.numCrossings × Bool}
    (h : D.edge (x.1, D.outSlot x.1 x.2) = (y.1, D.inSlot y.1 y.2))
    (hx : (v x).1 = (v (c, true)).1) :
    (visitOffset v c x < 1 → visitOffset v c x < visitOffset v c y) ∧
      ∀ z, (v z).1 = (v (c, true)).1 →
        visitOffset v c x < visitOffset v c z ∨ visitOffset v c x = 1 →
          visitOffset v c y ≤ visitOffset v c z := by
  obtain ⟨hc, hmin⟩ := hv.spec_of_edge h
  set a := visitOffset v c with hadef
  have ha : ∀ w, a w ∈ Ioc (0 : ℝ) 1 := fun w => ⟨circleGap_pos _ _, circleGap_le_one _ _⟩
  have hgap : ∀ w, circleGap (v x).2 (v w).2 = if a x < a w then a w - a x else a w - a x + 1 := by
    intro w
    rw [← circleGap_eq_ite_of_mem_Ioc (ha x) (ha w)]
    obtain ⟨k, hk⟩ := exists_add_circleGap (v (c, true)).2 (v x).2
    obtain ⟨l, hl⟩ := exists_add_circleGap (v (c, true)).2 (v w).2
    obtain ⟨m, hm⟩ := exists_add_circleGap (a x) (a w)
    exact circleGap_eq (circleGap_pos _ _) (circleGap_le_one _ _)
      ⟨m + l - k, by simp only [a, visitOffset] at hm ⊢; push_cast; linarith⟩
  refine ⟨fun h₁ => ?_, fun z hz h₁ => ?_⟩
  · have := hmin (c, true) hx.symm
    rw [hgap, hgap, show a (c, true) = 1 from circleGap_self _, if_pos h₁] at this
    by_contra h'
    rw [if_neg h'] at this
    linarith [(ha y).1]
  · have := hmin z (hz.trans hx.symm)
    rw [hgap, hgap] at this
    have h₂ := ha y
    have h₃ := ha z
    have h₄ := ha x
    simp only [mem_Ioc] at h₂ h₃ h₄
    rcases h₁ with h₁ | h₁ <;> split_ifs at this <;> linarith

/-- The smoothing against the orientation joins the two incoming slots and the two outgoing. -/
lemma arcPartner_inSlot (c : Fin D.numCrossings) (b : Bool) :
    D.arcPartner (D.isPositive c) (c, D.inSlot c b) = (c, D.inSlot c (!b)) := by
  unfold inSlot
  cases b <;> cases D.isPositive c <;>
    simp [UnorientedDiagram.arcPartner, UnorientedDiagram.smoothPartner]

/-- The smoothing against the orientation joins the two outgoing slots. -/
lemma arcPartner_outSlot (c : Fin D.numCrossings) (b : Bool) :
    D.arcPartner (D.isPositive c) (c, D.outSlot c b) = (c, D.outSlot c (!b)) := by
  unfold outSlot
  cases b <;> cases D.isPositive c <;>
    simp [UnorientedDiagram.arcPartner, UnorientedDiagram.smoothPartner]

/-- The loops of the smoothing against the orientation: there is one when the two branches follow
each other both ways, and none otherwise. -/
lemma loopsAt_isPositive (c : Fin D.numCrossings) :
    ((∀ b, D.edge (c, D.outSlot c b) = (c, D.inSlot c (!b))) →
      D.loopsAt c (D.isPositive c) = 1) ∧
    ((∃ b, D.edge (c, D.outSlot c b) ≠ (c, D.inSlot c (!b))) →
      (∀ b, D.edge (c, D.outSlot c b) ≠ (c, D.inSlot c b)) →
      D.loopsAt c (D.isPositive c) = 0) := by
  classical
  set g := D.arcPartner (D.isPositive c)
  have hg : Injective g := Involutive.injective (D.arcPartner_arcPartner _)
  have hiff : ∀ {x y}, y ∈ closureUnder D.edge g x ↔ generatedSetoid D.edge g x y :=
    mem_closureUnder_iff D.edge.injective hg
  constructor
  · intro h
    have hat : ∀ y : Fin D.numCrossings × Fin 4, y.1 = c → (D.edge y).1 = c := by
      rintro ⟨d, s⟩ (rfl : d = c)
      obtain ⟨b, e⟩ | ⟨b, e⟩ := D.exists_slot_eq (d, s) <;> rw [e]
      · rw [h]
      · rw [show D.inSlot d b = D.inSlot d (!(!b)) by simp, ← h, D.edge_edge]
    have hclosed : ∀ x y, generatedSetoid D.edge g x y → (x.1 = c ↔ y.1 = c) := by
      intro x y hxy
      induction hxy with
      | rel x y hxy =>
        rcases hxy with rfl | rfl
        · exact ⟨hat x, fun hy => D.edge_edge x ▸ hat _ hy⟩
        · exact Iff.rfl
      | refl x => exact Iff.rfl
      | symm x y _ ih => exact ih.symm
      | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    have hout : ∀ b b', generatedSetoid D.edge g (c, D.outSlot c b) (c, D.outSlot c b') := by
      intro b b'
      rcases eq_or_ne b b' with rfl | hb
      · exact .refl _
      · exact .rel _ _ (Or.inr (by rw [show b' = !b by cases b <;> cases b' <;> simp_all]
                                   exact arcPartner_outSlot c b))
    have hall : ∀ x : Fin D.numCrossings × Fin 4, x.1 = c →
        generatedSetoid D.edge g (c, D.outSlot c true) x := by
      rintro ⟨d, s⟩ (rfl : d = c)
      obtain ⟨b, e⟩ | ⟨b, e⟩ := D.exists_slot_eq (d, s) <;> rw [e]
      · exact hout true b
      · refine .trans _ _ _ (hout true (!b)) (.rel _ _ (Or.inl ?_))
        rw [h, Bool.not_not]
    refine Finset.card_eq_one.2 ⟨closureUnder D.edge g (c, D.outSlot c true), ?_⟩
    ext S
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨x, rfl⟩, hS⟩
      have hx : x.1 = c := hS x (hiff.2 (.refl _))
      ext y
      rw [hiff, hiff]
      exact ⟨fun e => .trans _ _ _ (hall x hx) e, fun e => .trans _ _ _ (.symm _ _ (hall x hx)) e⟩
    · rintro rfl
      exact ⟨⟨_, rfl⟩, fun y hy => (hclosed _ _ (hiff.1 hy)).1 rfl⟩
  · rintro ⟨b, hb⟩ hself
    refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 ?_)
    intro S hS hall
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hS
    have hin : ∀ y, generatedSetoid D.edge g x y → y.1 = c := fun y hy => hall y (hiff.2 hy)
    have hx := hin x (.refl _)
    -- both edges at the slots of one kind stay at the crossing
    have hout : ∀ b', (D.edge (c, D.outSlot c b')).1 = c →
        D.edge (c, D.outSlot c b') = (c, D.inSlot c (!b')) := by
      intro b' hb'
      have ho := D.isOutgoing_edge (c, D.outSlot c b')
      obtain ⟨o, e⟩ | ⟨o, e⟩ := D.exists_slot_eq (D.edge (c, D.outSlot c b'))
      · rw [e, hb'] at ho
        revert ho
        unfold isOutgoing outSlot
        cases o <;> cases b' <;> cases D.isPositive c <;> simp
      · rw [hb'] at e
        rcases eq_or_ne o b' with rfl | hne
        · exact absurd e (hself o)
        · rw [e, show o = !b' by cases o <;> cases b' <;> simp_all]
    obtain ⟨d, s⟩ := x
    obtain rfl : d = c := hx
    obtain ⟨o, e⟩ | ⟨o, e⟩ := D.exists_slot_eq (d, s) <;> rw [e] at hin
    · refine hb (hout b (hin _ ?_))
      rcases eq_or_ne o b with rfl | hne
      · exact .rel _ _ (Or.inl rfl)
      · refine .trans _ _ _ (.rel _ _ (Or.inr rfl)) (.rel _ _ (Or.inl ?_))
        show D.edge (D.arcPartner (D.isPositive d) (d, D.outSlot d o)) = _
        rw [arcPartner_outSlot, show b = !o by cases o <;> cases b <;> simp_all]
    · -- the edges into the two incoming slots come from the crossing
      have key : ∀ o', (D.edge (d, D.inSlot d o')).1 = d →
          D.edge (d, D.outSlot d (!o')) = (d, D.inSlot d o') := by
        intro o' ho'
        have ho := D.isOutgoing_edge (d, D.inSlot d o')
        obtain ⟨u, e⟩ | ⟨u, e⟩ := D.exists_slot_eq (D.edge (d, D.inSlot d o'))
        · rw [ho'] at e
          have e' := congrArg D.edge e
          rw [D.edge_edge] at e'
          rcases eq_or_ne u o' with rfl | hne
          · exact absurd e'.symm (hself u)
          · rw [show (!o') = u by cases u <;> cases o' <;> simp_all, ← e']
        · rw [e, ho'] at ho
          revert ho
          unfold isOutgoing inSlot
          cases u <;> cases o' <;> cases D.isPositive d <;> simp
      have := key (!b) (hin _ ?_)
      · rw [Bool.not_not] at this
        exact hb this
      · rcases eq_or_ne o (!b) with rfl | hne
        · exact .rel _ _ (Or.inl rfl)
        · refine .trans _ _ _ (.rel _ _ (Or.inr rfl)) (.rel _ _ (Or.inl ?_))
          show D.edge (D.arcPartner (D.isPositive d) (d, D.inSlot d o)) = _
          rw [arcPartner_inSlot, show (!b) = !o by cases o <;> cases b <;> simp_all]

/-- `E` follows the visits of `D` other than those at `c` in the order that they have once their
component is turned at `c`, with the signs changed where one branch is run backwards. -/
structure IsTurnedCode (D E : LinkDiagram) (v : Fin D.numCrossings × Bool → ι × ℝ)
    (c : Fin D.numCrossings) (e : {d // d ≠ c} ≃ Fin E.numCrossings) : Prop where
  follows : D.FollowsOrder v
  sameComponent : (v (c, false)).1 = (v (c, true)).1
  turned : E.FollowsOrder fun z => turnVisit v c ((e.symm z.1).1, z.2)
  sign : ∀ d, E.isPositive (e d) =
    (D.isPositive d.1 ^^ (turnBack v c (d.1, true) ^^ turnBack v c (d.1, false)))

namespace IsTurnedCode

variable {e : {d // d ≠ c} ≃ Fin E.numCrossings} (h : IsTurnedCode D E v c e)

/-- The slot of `E` that corresponds to a slot away from `c`. -/
def slot (v : Fin D.numCrossings × Bool → ι × ℝ) (e : {d // d ≠ c} ≃ Fin E.numCrossings)
    (x : {x : Fin D.numCrossings × Fin 4 // x.1 ≠ c}) : Fin E.numCrossings × Fin 4 :=
  (e ⟨x.1.1, x.2⟩, x.1.2 + if turnBack v c (x.1.1, false) then 2 else 0)

/-- Slots that edges and arcs at `c` join, and that share an edge in `E`. -/
def Joined (v : Fin D.numCrossings × Bool → ι × ℝ) (e : {d // d ≠ c} ≃ Fin E.numCrossings)
    (X Y : Fin D.numCrossings × Fin 4) : Prop :=
  ∀ (hX : X.1 ≠ c) (hY : Y.1 ≠ c), D.bypass c (D.isPositive c) X = Y ∧
    E.edge (slot v e ⟨X, hX⟩) = slot v e ⟨Y, hY⟩

/-- Being joined is symmetric. -/
lemma Joined.symm {X Y : Fin D.numCrossings × Fin 4} (hX : X.1 ≠ c) (hj : Joined v e X Y) :
    Joined v e Y X := fun hY _ => by
  obtain ⟨h₁, h₂⟩ := hj hX hY
  exact ⟨by rw [← h₁, (UnorientedDiagram.bypass_spec c _ hX).2.1],
    by rw [← h₂, E.edge_edge]⟩

/-- Offsets lie in one turn. -/
lemma offset_mem (x : Fin D.numCrossings × Bool) : visitOffset v c x ∈ Ioc (0 : ℝ) 1 :=
  ⟨circleGap_pos _ _, circleGap_le_one _ _⟩

/-- The upper branch of the crossing has offset one. -/
lemma offset_true : visitOffset v c (c, true) = 1 := circleGap_self _

include h

/-- Both branches of the crossing lie on the turned component. -/
lemma component_eq (b : Bool) : (v (c, b)).1 = (v (c, true)).1 := by
  cases b
  exacts [h.sameComponent, rfl]

/-- On the turned component different visits have different offsets. -/
lemma offset_injective {x y : Fin D.numCrossings × Bool} (hx : (v x).1 = (v (c, true)).1)
    (hy : (v y).1 = (v (c, true)).1) (he : visitOffset v c x = visitOffset v c y) : x = y :=
  h.follows.1 x y (hx.trans hy.symm) (exists_eq_add_of_circleGap_eq he)

/-- The lower branch of the crossing comes before the end of the turn. -/
lemma offset_false_lt : visitOffset v c (c, false) < 1 :=
  (offset_mem _).2.lt_of_ne fun e => by
    simpa using h.offset_injective (h.component_eq _) rfl (e.trans offset_true.symm)

/-- A visit away from the crossing has an offset other than those of its two branches. -/
lemma offset_ne {x : Fin D.numCrossings × Bool} (hx : (v x).1 = (v (c, true)).1) (hc : x.1 ≠ c) :
    visitOffset v c x < 1 ∧ visitOffset v c x ≠ visitOffset v c (c, false) :=
  ⟨(offset_mem x).2.lt_of_ne fun e =>
      hc (congrArg Prod.fst (h.offset_injective hx rfl (e.trans offset_true.symm))),
    fun e => hc (congrArg Prod.fst (h.offset_injective hx (h.component_eq _) e))⟩

/-- The time of a visit on the turned component lies in one turn. -/
lemma turnTime_mem {x : Fin D.numCrossings × Bool} (hx : (v x).1 = (v (c, true)).1)
    (hc : x.1 ≠ c) :
    turnTime (visitOffset v c (c, false)) (visitOffset v c x) ∈ Ioc (0 : ℝ) 1 := by
  obtain ⟨h₁, h₂⟩ := h.offset_ne hx hc
  obtain ⟨h₃, h₄⟩ := offset_mem (v := v) (c := c) x
  have h₅ := (offset_mem (v := v) (c := c) (c, false)).1
  have h₆ := h.offset_false_lt
  unfold turnTime
  split_ifs with h₇
  · exact ⟨h₃, h₄⟩
  · exact ⟨by linarith, by linarith⟩

/-- An outgoing slot becomes an incoming one exactly when its visit is run backwards. -/
lemma slot_out (d : {d // d ≠ c}) (b : Bool) :
    slot v e ⟨(d.1, D.outSlot d.1 b), d.2⟩ =
      (e d, if turnBack v c (d.1, b) then E.inSlot (e d) b else E.outSlot (e d) b) := by
  simp only [slot, outSlot, inSlot, h.sign]
  cases b <;> cases D.isPositive d.1 <;> cases turnBack v c (d.1, true) <;>
    cases turnBack v c (d.1, false) <;> rfl

/-- An incoming slot becomes an outgoing one exactly when its visit is run backwards. -/
lemma slot_in (d : {d // d ≠ c}) (b : Bool) :
    slot v e ⟨(d.1, D.inSlot d.1 b), d.2⟩ =
      (e d, if turnBack v c (d.1, b) then E.outSlot (e d) b else E.inSlot (e d) b) := by
  simp only [slot, outSlot, inSlot, h.sign]
  cases b <;> cases D.isPositive d.1 <;> cases turnBack v c (d.1, true) <;>
    cases turnBack v c (d.1, false) <;> rfl

/-- On the turned component the visits from the lower branch on are run backwards. -/
lemma turnBack_eq {x : Fin D.numCrossings × Bool} (hx : (v x).1 = (v (c, true)).1) :
    turnBack v c x = decide (visitOffset v c (c, false) ≤ visitOffset v c x) := by
  simp [turnBack, hx]

/-- The edge from a visit of the turned component to the nearest one. -/
lemma edge_eq (d d' : {d // d ≠ c}) (b b' : Bool) (hd : (v (d.1, b)).1 = (v (c, true)).1)
    (hd' : (v (d'.1, b')).1 = (v (c, true)).1)
    (hz : ∀ z : Fin D.numCrossings × Bool, z.1 ≠ c → (v z).1 = (v (c, true)).1 →
      z ≠ (d'.1, b') →
      circleGap (turnTime (visitOffset v c (c, false)) (visitOffset v c (d.1, b)))
          (turnTime (visitOffset v c (c, false)) (visitOffset v c (d'.1, b'))) <
        circleGap (turnTime (visitOffset v c (c, false)) (visitOffset v c (d.1, b)))
          (turnTime (visitOffset v c (c, false)) (visitOffset v c z))) :
    E.edge (e d, E.outSlot (e d) b) = (e d', E.inSlot (e d') b') := by
  refine h.turned.edge_eq (x := (e d, b)) (y := (e d', b')) ?_ fun z hz' hne => ?_
  · simp only [Equiv.symm_apply_apply, turnVisit_fst, hd, hd']
  · obtain ⟨z, o⟩ := z
    obtain ⟨w, rfl⟩ := e.surjective z
    simp only [Equiv.symm_apply_apply, turnVisit_fst, hd] at hz'
    simp only [Equiv.symm_apply_apply]
    rw [turnVisit, turnVisit, turnVisit, if_pos hd, if_pos hd', if_pos hz']
    exact hz (w.1, o) w.2 hz' fun e' => hne (by
      rw [Prod.mk.injEq] at e'
      exact Prod.ext (congrArg e (Subtype.ext e'.1)) e'.2)

omit h in
/-- An edge joins visits of one component. -/
lemma component_of_edge (hv : D.FollowsOrder v) {x y : Fin D.numCrossings × Bool}
    (hxy : D.edge (x.1, D.outSlot x.1 x.2) = (y.1, D.inSlot y.1 y.2)) : (v y).1 = (v x).1 :=
  (hv.spec_of_edge hxy).1

/-- An edge that avoids the crossing. -/
lemma joined_edge {x y : Fin D.numCrossings × Bool}
    (hxy : D.edge (x.1, D.outSlot x.1 x.2) = (y.1, D.inSlot y.1 y.2)) :
    Joined v e (x.1, D.outSlot x.1 x.2) (y.1, D.inSlot y.1 y.2) := by
  intro hxc hyc
  refine ⟨by simp [UnorientedDiagram.bypass, hxy, show y.1 ≠ c from hyc], ?_⟩
  rw [h.slot_out ⟨x.1, hxc⟩, h.slot_in ⟨y.1, hyc⟩]
  by_cases hxk : (v x).1 = (v (c, true)).1
  · have hyk := (component_of_edge h.follows hxy).trans hxk
    obtain ⟨hlt, hmin⟩ := h.follows.le_visitOffset hxy hxk
    obtain ⟨hx₁, hxl'⟩ := h.offset_ne hxk hxc
    obtain ⟨hy₁, hyl'⟩ := h.offset_ne hyk hyc
    have hxy' := hlt hx₁
    have hℓ₀ := (offset_mem (v := v) (c := c) (c, false)).1
    have hℓ₁ := h.offset_false_lt
    rw [h.turnBack_eq hxk, h.turnBack_eq hyk]
    rcases lt_or_gt_of_ne hxl' with hxl | hxl
    · have hyl := (hmin (c, false) (h.component_eq _) (Or.inl hxl)).lt_of_ne hyl'
      rw [decide_eq_false hxl.not_ge, decide_eq_false hyl.not_ge]
      simp only [Bool.false_eq_true, if_false]
      refine h.edge_eq ⟨x.1, hxc⟩ ⟨y.1, hyc⟩ x.2 y.2 hxk hyk fun z hzc hzk hzne => ?_
      have hzy : visitOffset v c z ≠ visitOffset v c y := fun e' =>
        hzne (h.offset_injective hzk hyk e')
      obtain ⟨hz₁, hzℓ⟩ := h.offset_ne hzk hzc
      have hz₀ := (offset_mem (v := v) (c := c) z).1
      rw [circleGap_eq_ite_of_mem_Ioc (h.turnTime_mem hxk hxc) (h.turnTime_mem hyk hyc),
        circleGap_eq_ite_of_mem_Ioc (h.turnTime_mem hxk hxc) (h.turnTime_mem hzk hzc)]
      simp only [turnTime, if_pos hxl, if_pos hyl]
      rcases lt_or_gt_of_ne hzℓ with hzl | hzl
      · rw [if_pos hzl, if_pos hxy']
        split_ifs with e'
        · linarith [(hmin z hzk (Or.inl e')).lt_of_ne hzy.symm]
        · linarith
      · rw [if_neg hzl.not_gt, if_pos hxy', if_pos (by linarith)]
        linarith
    · have hyl := hxl.trans hxy'
      rw [decide_eq_true hxl.le, decide_eq_true hyl.le]
      simp only [if_true]
      have := h.edge_eq ⟨y.1, hyc⟩ ⟨x.1, hxc⟩ y.2 x.2 hyk hxk fun z hzc hzk hzne => ?_
      · rw [← this, E.edge_edge]
      have hzx : visitOffset v c z ≠ visitOffset v c x := fun e' =>
        hzne (h.offset_injective hzk hxk e')
      obtain ⟨hz₁, hzℓ⟩ := h.offset_ne hzk hzc
      have hz₀ := (offset_mem (v := v) (c := c) z).1
      rw [circleGap_eq_ite_of_mem_Ioc (h.turnTime_mem hyk hyc) (h.turnTime_mem hxk hxc),
        circleGap_eq_ite_of_mem_Ioc (h.turnTime_mem hyk hyc) (h.turnTime_mem hzk hzc)]
      simp only [turnTime, if_neg hxl.not_gt, if_neg hyl.not_gt]
      rcases lt_or_gt_of_ne hzℓ with hzl | hzl
      · rw [if_pos hzl, if_pos (by linarith), if_neg (by linarith)]
        linarith
      · rw [if_neg hzl.not_gt, if_pos (by linarith)]
        split_ifs with e'
        · rcases lt_or_gt_of_ne hzx with e'' | e''
          · linarith
          · linarith [hmin z hzk (Or.inl e'')]
        · linarith
  · have hyk : ¬ (v y).1 = (v (c, true)).1 := fun e' =>
      hxk ((component_of_edge h.follows hxy).symm.trans e')
    rw [show turnBack v c (x.1, x.2) = false by simp [turnBack, hxk],
      show turnBack v c (y.1, y.2) = false by simp [turnBack, hyk]]
    simp only [Bool.false_eq_true, if_false]
    obtain ⟨hyx, hmin⟩ := h.follows.spec_of_edge hxy
    refine h.turned.edge_eq (x := (e ⟨x.1, hxc⟩, x.2)) (y := (e ⟨y.1, hyc⟩, y.2)) ?_
      fun z hz hne => ?_
    · simp only [Equiv.symm_apply_apply, turnVisit_fst, hyx]
    · obtain ⟨z, o⟩ := z
      obtain ⟨w, rfl⟩ := e.surjective z
      simp only [Equiv.symm_apply_apply, turnVisit_fst] at hz
      simp only [Equiv.symm_apply_apply]
      rw [turnVisit, turnVisit, turnVisit, if_neg hxk, if_neg hyk,
        if_neg (hz ▸ hxk : ¬ (v (w.1, o)).1 = (v (c, true)).1)]
      refine (hmin _ hz).lt_of_ne fun e' => hne ?_
      obtain rfl : (w.1, o) = y := (h.follows.eq_of_circleGap_eq hyx hz e').symm
      rfl

/-- The last visits of the two stretches. -/
lemma joined_last {x w : Fin D.numCrossings × Bool}
    (hx : D.edge (x.1, D.outSlot x.1 x.2) = (c, D.inSlot c false))
    (hw : D.edge (w.1, D.outSlot w.1 w.2) = (c, D.inSlot c true)) :
    Joined v e (x.1, D.outSlot x.1 x.2) (w.1, D.outSlot w.1 w.2) := by
  intro hxc hwc
  have hxk : (v x).1 = (v (c, true)).1 :=
    (component_of_edge (y := (c, false)) h.follows hx).symm.trans (h.component_eq _)
  have hwk : (v w).1 = (v (c, true)).1 :=
    (component_of_edge (y := (c, true)) h.follows hw).symm
  have hw' := congrArg D.edge hw
  rw [D.edge_edge] at hw'
  refine ⟨by simp [UnorientedDiagram.bypass, hx, arcPartner_inSlot, ← hw',
    show w.1 ≠ c from hwc], ?_⟩
  obtain ⟨hxlt, hxmin⟩ := h.follows.le_visitOffset (c := c) (y := (c, false)) hx hxk
  obtain ⟨hwlt, hwmin⟩ := h.follows.le_visitOffset (c := c) (y := (c, true)) hw hwk
  obtain ⟨hx₁, -⟩ := h.offset_ne hxk hxc
  obtain ⟨hw₁, hwℓ⟩ := h.offset_ne hwk hwc
  rw [offset_true] at hwmin
  have hxl := hxlt hx₁
  have hℓ := h.offset_false_lt
  have hwl : visitOffset v c (c, false) < visitOffset v c w := by
    rcases lt_or_gt_of_ne hwℓ with e' | e'
    · linarith [hwmin (c, false) (h.component_eq _) (Or.inl e')]
    · exact e'
  rw [h.slot_out ⟨x.1, hxc⟩, h.slot_out ⟨w.1, hwc⟩, h.turnBack_eq hxk, h.turnBack_eq hwk,
    decide_eq_false hxl.not_ge, decide_eq_true hwl.le]
  simp only [Bool.false_eq_true, if_false, if_true]
  refine h.edge_eq ⟨x.1, hxc⟩ ⟨w.1, hwc⟩ x.2 w.2 hxk hwk fun z hzc hzk hzne => ?_
  have hzw : visitOffset v c z ≠ visitOffset v c w := fun e' =>
    hzne (h.offset_injective hzk hwk e')
  obtain ⟨hz₁, hzℓ⟩ := h.offset_ne hzk hzc
  have hz₀ := (offset_mem (v := v) (c := c) z).1
  rw [circleGap_eq_ite_of_mem_Ioc (h.turnTime_mem hxk hxc) (h.turnTime_mem hwk hwc),
    circleGap_eq_ite_of_mem_Ioc (h.turnTime_mem hxk hxc) (h.turnTime_mem hzk hzc)]
  simp only [turnTime, if_pos hxl, if_neg hwl.not_gt]
  rcases lt_or_gt_of_ne hzℓ with hzl | hzl
  · have : ¬ visitOffset v c x < visitOffset v c z := fun e' => by
      linarith [hxmin z hzk (Or.inl e')]
    rw [if_pos hzl, if_neg this, if_pos (by linarith)]
    linarith
  · have : ¬ visitOffset v c w < visitOffset v c z := fun e' => by
      linarith [hwmin z hzk (Or.inl e')]
    rw [if_neg hzl.not_gt, if_pos (by linarith), if_pos (by linarith)]
    linarith [(not_lt.1 this).lt_of_ne hzw]

/-- The first visits of the two stretches. -/
lemma joined_first {u u' : Fin D.numCrossings × Bool}
    (hu' : D.edge (c, D.outSlot c false) = (u'.1, D.inSlot u'.1 u'.2))
    (hu : D.edge (c, D.outSlot c true) = (u.1, D.inSlot u.1 u.2)) :
    Joined v e (u'.1, D.inSlot u'.1 u'.2) (u.1, D.inSlot u.1 u.2) := by
  intro hu'c huc
  have huk : (v u).1 = (v (c, true)).1 := component_of_edge (x := (c, true)) h.follows hu
  have hu'k : (v u').1 = (v (c, true)).1 :=
    (component_of_edge (x := (c, false)) h.follows hu').trans (h.component_eq _)
  have hu'' := congrArg D.edge hu'
  rw [D.edge_edge] at hu''
  refine ⟨by simp [UnorientedDiagram.bypass, ← hu'', arcPartner_outSlot, hu,
    show u.1 ≠ c from huc], ?_⟩
  obtain ⟨-, humin⟩ := h.follows.le_visitOffset (c := c) (x := (c, true)) hu rfl
  obtain ⟨hu'lt, hu'min⟩ :=
    h.follows.le_visitOffset (c := c) (x := (c, false)) hu' (h.component_eq _)
  obtain ⟨-, huℓ⟩ := h.offset_ne huk huc
  obtain ⟨hu'₁, -⟩ := h.offset_ne hu'k hu'c
  have hul := (humin (c, false) (h.component_eq _) (Or.inr offset_true)).lt_of_ne huℓ
  have hu'l := hu'lt h.offset_false_lt
  rw [h.slot_in ⟨u'.1, hu'c⟩, h.slot_in ⟨u.1, huc⟩, h.turnBack_eq huk, h.turnBack_eq hu'k,
    decide_eq_false hul.not_ge, decide_eq_true hu'l.le]
  simp only [Bool.false_eq_true, if_false, if_true]
  refine h.edge_eq ⟨u'.1, hu'c⟩ ⟨u.1, huc⟩ u'.2 u.2 hu'k huk fun z hzc hzk hzne => ?_
  have hzu : visitOffset v c z ≠ visitOffset v c u := fun e' =>
    hzne (h.offset_injective hzk huk e')
  obtain ⟨hz₁, hzℓ⟩ := h.offset_ne hzk hzc
  have := (humin z hzk (Or.inr offset_true)).lt_of_ne hzu.symm
  have hu₀ := (offset_mem (v := v) (c := c) u).1
  rw [circleGap_eq_ite_of_mem_Ioc (h.turnTime_mem hu'k hu'c) (h.turnTime_mem huk huc),
    circleGap_eq_ite_of_mem_Ioc (h.turnTime_mem hu'k hu'c) (h.turnTime_mem hzk hzc)]
  simp only [turnTime, if_pos hul, if_neg hu'l.not_gt]
  rcases lt_or_gt_of_ne hzℓ with hzl | hzl
  · rw [if_pos hzl, if_neg (by linarith), if_neg (by linarith)]
    linarith
  · have := hu'min z hzk (Or.inl hzl)
    rw [if_neg hzl.not_gt, if_neg (by linarith), if_neg (by linarith)]
    linarith

/-- The two ends of the first stretch, when the second is empty. -/
lemma joined_of_loop_false {x u : Fin D.numCrossings × Bool}
    (hx : D.edge (x.1, D.outSlot x.1 x.2) = (c, D.inSlot c false))
    (hloop : D.edge (c, D.outSlot c false) = (c, D.inSlot c true))
    (hu : D.edge (c, D.outSlot c true) = (u.1, D.inSlot u.1 u.2)) :
    Joined v e (x.1, D.outSlot x.1 x.2) (u.1, D.inSlot u.1 u.2) := by
  intro hxc huc
  have hxk : (v x).1 = (v (c, true)).1 :=
    (component_of_edge (y := (c, false)) h.follows hx).symm.trans (h.component_eq _)
  have huk : (v u).1 = (v (c, true)).1 := component_of_edge (x := (c, true)) h.follows hu
  have hloop' := congrArg D.edge hloop
  rw [D.edge_edge] at hloop'
  refine ⟨by simp [UnorientedDiagram.bypass, hx, arcPartner_inSlot, ← hloop',
    arcPartner_outSlot, hu], ?_⟩
  obtain ⟨hxlt, hxmin⟩ := h.follows.le_visitOffset (c := c) (y := (c, false)) hx hxk
  obtain ⟨-, humin⟩ := h.follows.le_visitOffset (c := c) (x := (c, true)) hu rfl
  obtain ⟨-, hβ⟩ := h.follows.le_visitOffset (c := c) (x := (c, false)) (y := (c, true)) hloop
    (h.component_eq _)
  obtain ⟨hx₁, -⟩ := h.offset_ne hxk hxc
  obtain ⟨hu₁, huℓ⟩ := h.offset_ne huk huc
  rw [offset_true] at hβ
  have hxl := hxlt hx₁
  have hul : visitOffset v c u < visitOffset v c (c, false) := by
    rcases lt_or_gt_of_ne huℓ with e' | e'
    · exact e'
    · linarith [hβ u huk (Or.inl e')]
  rw [h.slot_out ⟨x.1, hxc⟩, h.slot_in ⟨u.1, huc⟩, h.turnBack_eq hxk, h.turnBack_eq huk,
    decide_eq_false hxl.not_ge, decide_eq_false hul.not_ge]
  simp only [Bool.false_eq_true, if_false]
  refine h.edge_eq ⟨x.1, hxc⟩ ⟨u.1, huc⟩ x.2 u.2 hxk huk fun z hzc hzk hzne => ?_
  obtain ⟨hz₁, hzℓ⟩ := h.offset_ne hzk hzc
  have hzl : visitOffset v c z < visitOffset v c (c, false) := by
    rcases lt_or_gt_of_ne hzℓ with e' | e'
    · exact e'
    · linarith [hβ z hzk (Or.inl e')]
  have hzu : visitOffset v c z ≠ visitOffset v c u := fun e' =>
    hzne (h.offset_injective hzk huk e')
  have h₁ := (humin z hzk (Or.inr offset_true)).lt_of_ne hzu.symm
  have h₂ := humin x hxk (Or.inr offset_true)
  have h₃ : ¬ visitOffset v c x < visitOffset v c z := fun e' => by
    linarith [hxmin z hzk (Or.inl e')]
  rw [circleGap_eq_ite_of_mem_Ioc (h.turnTime_mem hxk hxc) (h.turnTime_mem huk huc),
    circleGap_eq_ite_of_mem_Ioc (h.turnTime_mem hxk hxc) (h.turnTime_mem hzk hzc)]
  simp only [turnTime, if_pos hxl, if_pos hul, if_pos hzl, if_neg h₃, if_neg (not_lt.2 h₂)]
  linarith

/-- The two ends of the second stretch, when the first is empty. -/
lemma joined_of_loop_true {u' w : Fin D.numCrossings × Bool}
    (hloop : D.edge (c, D.outSlot c true) = (c, D.inSlot c false))
    (hu' : D.edge (c, D.outSlot c false) = (u'.1, D.inSlot u'.1 u'.2))
    (hw : D.edge (w.1, D.outSlot w.1 w.2) = (c, D.inSlot c true)) :
    Joined v e (u'.1, D.inSlot u'.1 u'.2) (w.1, D.outSlot w.1 w.2) := by
  intro hu'c hwc
  have hu'k : (v u').1 = (v (c, true)).1 :=
    (component_of_edge (x := (c, false)) h.follows hu').trans (h.component_eq _)
  have hwk : (v w).1 = (v (c, true)).1 :=
    (component_of_edge (y := (c, true)) h.follows hw).symm
  have hu'' := congrArg D.edge hu'
  rw [D.edge_edge] at hu''
  have hw' := congrArg D.edge hw
  rw [D.edge_edge] at hw'
  refine ⟨by simp [UnorientedDiagram.bypass, ← hu'', arcPartner_outSlot, hloop,
    arcPartner_inSlot, ← hw'], ?_⟩
  obtain ⟨-, hα⟩ := h.follows.le_visitOffset (c := c) (x := (c, true)) (y := (c, false)) hloop rfl
  obtain ⟨hu'lt, hu'min⟩ :=
    h.follows.le_visitOffset (c := c) (x := (c, false)) hu' (h.component_eq _)
  obtain ⟨-, hwmin⟩ := h.follows.le_visitOffset (c := c) (y := (c, true)) hw hwk
  rw [offset_true] at hwmin
  have hu'l := hu'lt h.offset_false_lt
  have hbig : ∀ z : Fin D.numCrossings × Bool, z.1 ≠ c → (v z).1 = (v (c, true)).1 →
      visitOffset v c (c, false) < visitOffset v c z ∧
        visitOffset v c u' ≤ visitOffset v c z ∧
        visitOffset v c z ≤ visitOffset v c w := fun z hzc hzk => by
    have hzl := (hα z hzk (Or.inr offset_true)).lt_of_ne (h.offset_ne hzk hzc).2.symm
    refine ⟨hzl, hu'min z hzk (Or.inl hzl), ?_⟩
    by_contra e'
    linarith [hwmin z hzk (Or.inl (not_le.1 e')), (h.offset_ne hzk hzc).1]
  obtain ⟨hwl, hu'w, -⟩ := hbig w hwc hwk
  rw [h.slot_in ⟨u'.1, hu'c⟩, h.slot_out ⟨w.1, hwc⟩, h.turnBack_eq hu'k, h.turnBack_eq hwk,
    decide_eq_true hu'l.le, decide_eq_true hwl.le]
  simp only [if_true]
  refine h.edge_eq ⟨u'.1, hu'c⟩ ⟨w.1, hwc⟩ u'.2 w.2 hu'k hwk fun z hzc hzk hzne => ?_
  obtain ⟨hzl, hzu, hzw⟩ := hbig z hzc hzk
  have := hzw.lt_of_ne fun e' => hzne (h.offset_injective hzk hwk e')
  rw [circleGap_eq_ite_of_mem_Ioc (h.turnTime_mem hu'k hu'c) (h.turnTime_mem hwk hwc),
    circleGap_eq_ite_of_mem_Ioc (h.turnTime_mem hu'k hu'c) (h.turnTime_mem hzk hzc)]
  simp only [turnTime, if_neg hu'l.not_gt, if_neg hzl.not_gt, if_neg hwl.not_gt]
  rw [if_neg (by linarith), if_neg (by linarith)]
  linarith

/-- No branch follows itself. -/
lemma edge_ne_self (b : Bool) : D.edge (c, D.outSlot c b) ≠ (c, D.inSlot c b) := by
  intro he
  obtain ⟨h₁, h₂⟩ := h.follows.le_visitOffset (c := c) (x := (c, b)) (y := (c, b)) he
    (h.component_eq b)
  cases b
  · exact lt_irrefl _ (h₁ h.offset_false_lt)
  · have := h₂ (c, false) (h.component_eq _) (Or.inr offset_true)
    rw [offset_true] at this
    linarith [h.offset_false_lt]

omit h in
/-- Every visit is entered by the edge that leaves some visit. -/
lemma exists_edge_to (y : Fin D.numCrossings × Bool) : ∃ x : Fin D.numCrossings × Bool,
    D.edge (x.1, D.outSlot x.1 x.2) = (y.1, D.inSlot y.1 y.2) := by
  obtain ⟨z, hz | hz⟩ := exists_outgoing (D := D) (y.1, D.inSlot y.1 y.2)
  · have h₁ := congrArg D.isOutgoing hz
    obtain ⟨hy, -⟩ := Prod.ext_iff.1 hz
    rw [show z.1 = y.1 from hy.symm] at h₁
    revert h₁
    unfold isOutgoing outSlot inSlot
    cases y.2 <;> cases z.2 <;> cases D.isPositive y.1 <;> simp
  · exact ⟨z, hz.symm⟩

/-- Every slot away from `c` is joined with one. -/
lemma exists_joined (X : Fin D.numCrossings × Fin 4) (hX : X.1 ≠ c) :
    ∃ Y, Y.1 ≠ c ∧ Joined v e X Y := by
  have hnext : ∀ x : Fin D.numCrossings × Bool, ∃ y : Fin D.numCrossings × Bool,
      D.edge (x.1, D.outSlot x.1 x.2) = (y.1, D.inSlot y.1 y.2) := fun x =>
    (h.follows.2 x).imp fun y hy => hy.1
  obtain ⟨o, eX⟩ | ⟨o, eX⟩ := D.exists_slot_eq X <;> rw [eX]
  · obtain ⟨⟨d, b⟩, hy⟩ := hnext (X.1, o)
    by_cases hd : d = c
    swap
    · exact ⟨(d, D.inSlot d b), hd, h.joined_edge (x := (X.1, o)) (y := (d, b)) hy⟩
    rw [hd] at hy
    have hok : (v (X.1, o)).1 = (v (c, true)).1 :=
      (component_of_edge (x := (X.1, o)) (y := (c, b)) h.follows hy).symm.trans (h.component_eq b)
    cases b
    · obtain ⟨⟨w, o'⟩, hw⟩ := exists_edge_to (D := D) (c, true)
      by_cases hwc : w = c
      · subst hwc
        cases o'
        swap
        · exact absurd hw (h.edge_ne_self true)
        obtain ⟨⟨u, ou⟩, hu⟩ := hnext (w, true)
        refine ⟨(u, D.inSlot u ou), ?_,
          h.joined_of_loop_false (x := (X.1, o)) (u := (u, ou)) hy hw hu⟩
        intro huc
        rw [show u = w from huc] at hu
        cases ou
        · obtain ⟨-, h₂⟩ :=
            h.follows.le_visitOffset (c := w) (x := (w, true)) (y := (w, false)) hu rfl
          obtain ⟨h₁, -⟩ :=
            h.follows.le_visitOffset (c := w) (x := (X.1, o)) (y := (w, false)) hy hok
          linarith [h₁ (h.offset_ne hok hX).1, h₂ (X.1, o) hok (Or.inr offset_true)]
        · exact h.edge_ne_self true hu
      · exact ⟨(w, D.outSlot w o'), hwc, h.joined_last (x := (X.1, o)) (w := (w, o')) hy hw⟩
    · obtain ⟨⟨w, o'⟩, hw⟩ := exists_edge_to (D := D) (c, false)
      by_cases hwc : w = c
      · subst hwc
        cases o'
        · exact absurd hw (h.edge_ne_self false)
        obtain ⟨⟨u, ou⟩, hu⟩ := hnext (w, false)
        have huc : u ≠ w := fun huc => by
          rw [huc] at hu
          cases ou
          · exact h.edge_ne_self false hu
          · obtain ⟨-, h₂⟩ := h.follows.le_visitOffset (c := w) (x := (w, false)) (y := (w, true))
              hu (h.component_eq _)
            obtain ⟨-, h₃⟩ :=
              h.follows.le_visitOffset (c := w) (x := (w, true)) (y := (w, false)) hw rfl
            obtain ⟨hX₁, hXℓ⟩ := h.offset_ne hok hX
            have := h₂ (X.1, o) hok (Or.inl
              ((h₃ (X.1, o) hok (Or.inr offset_true)).lt_of_ne hXℓ.symm))
            rw [offset_true] at this
            linarith
        exact ⟨(u, D.inSlot u ou), huc,
          (h.joined_of_loop_true (u' := (u, ou)) (w := (X.1, o)) hw hu hy).symm huc⟩
      · exact ⟨(w, D.outSlot w o'), hwc,
          (h.joined_last (x := (w, o')) (w := (X.1, o)) hw hy).symm hwc⟩
  · obtain ⟨⟨d, b⟩, hz⟩ := exists_edge_to (D := D) (X.1, o)
    by_cases hd : d = c
    swap
    · exact ⟨(d, D.outSlot d b), hd, (h.joined_edge (x := (d, b)) (y := (X.1, o)) hz).symm hd⟩
    rw [hd] at hz
    cases b
    · obtain ⟨⟨u, ou⟩, hu⟩ := hnext (c, true)
      by_cases huc : u = c
      · subst huc
        cases ou
        swap
        · exact absurd hu (h.edge_ne_self true)
        obtain ⟨⟨w, o'⟩, hw⟩ := exists_edge_to (D := D) (u, true)
        refine ⟨(w, D.outSlot w o'), ?_,
          h.joined_of_loop_true (u' := (X.1, o)) (w := (w, o')) hu hz hw⟩
        intro hwc
        rw [show w = u from hwc] at hw
        cases o'
        · exact hX (congrArg Prod.fst (hz.symm.trans hw))
        · exact h.edge_ne_self true hw
      · exact ⟨(u, D.inSlot u ou), huc, h.joined_first (u' := (X.1, o)) (u := (u, ou)) hz hu⟩
    · obtain ⟨⟨u, ou⟩, hu⟩ := hnext (c, false)
      by_cases huc : u = c
      · subst huc
        cases ou
        · exact absurd hu (h.edge_ne_self false)
        obtain ⟨⟨w, o'⟩, hw⟩ := exists_edge_to (D := D) (u, false)
        have hwc : w ≠ u := fun hwc => by
          rw [hwc] at hw
          cases o'
          · exact h.edge_ne_self false hw
          · exact hX (congrArg Prod.fst (hz.symm.trans hw))
        exact ⟨(w, D.outSlot w o'), hwc,
          (h.joined_of_loop_false (x := (w, o')) (u := (X.1, o)) hw hu hz).symm hwc⟩
      · exact ⟨(u, D.inSlot u ou), huc,
          (h.joined_first (u' := (u, ou)) (u := (X.1, o)) hu hz).symm huc⟩

/-- The components that meet no other crossing than `c` are the free circles and, when both
stretches are empty, the component of `c`. -/
lemma ncard_eq [Finite ι] :
    {i | ∀ x : Fin D.numCrossings × Bool, x.1 ≠ c → (v x).1 ≠ i}.ncard =
      {i | ∀ x : Fin D.numCrossings × Bool, (v x).1 ≠ i}.ncard +
        D.loopsAt c (D.isPositive c) := by
  set k := (v (c, true)).1 with hk
  set S := {i | ∀ x : Fin D.numCrossings × Bool, (v x).1 ≠ i} with hS
  have hmem : ∀ i, (∀ x : Fin D.numCrossings × Bool, x.1 ≠ c → (v x).1 ≠ i) → i ≠ k → i ∈ S := by
    rintro i hi hik ⟨d, b⟩
    rcases eq_or_ne d c with rfl | hd
    · exact (h.component_eq b).trans_ne hik.symm
    · exact hi (d, b) hd
  by_cases hboth : ∀ b, D.edge (c, D.outSlot c b) = (c, D.inSlot c (!b))
  · have hkempty : ∀ x : Fin D.numCrossings × Bool, x.1 ≠ c → (v x).1 ≠ k := fun x hx hxk => by
      obtain ⟨hx₁, hxℓ⟩ := h.offset_ne hxk hx
      have h₁ := (h.follows.le_visitOffset (c := c) (x := (c, true)) (y := (c, false))
        (hboth true) rfl).2 x hxk (Or.inr offset_true)
      have h₂ := (h.follows.le_visitOffset (c := c) (x := (c, false)) (y := (c, true))
        (hboth false) (h.component_eq _)).2 x hxk (Or.inl (h₁.lt_of_ne hxℓ.symm))
      rw [offset_true] at h₂
      linarith
    rw [(loopsAt_isPositive c).1 hboth,
      ← Set.ncard_insert_of_notMem (a := k) (fun hk' : k ∈ S => (show ∀ x, (v x).1 ≠ k from hk') (c, true) rfl) S.toFinite]
    congr 1
    ext i
    refine ⟨fun hi => (eq_or_ne i k).imp id (hmem i hi), ?_⟩
    rintro (rfl | hi)
    exacts [hkempty, fun x _ => hi x]
  · obtain ⟨b, hb⟩ := not_forall.1 hboth
    rw [(loopsAt_isPositive c).2 ⟨b, hb⟩ h.edge_ne_self, add_zero]
    congr 1
    ext i
    refine ⟨fun hi => hmem i hi fun hik => ?_, fun hi x _ => hi x⟩
    obtain ⟨⟨u, o⟩, hu⟩ := (h.follows.2 (c, b)).imp fun y hy => hy.1
    refine hi (u, o) (fun huc => ?_)
      ((component_of_edge (x := (c, b)) h.follows hu).trans
        ((h.component_eq b).trans hik.symm))
    rw [show u = c from huc] at hu
    rcases eq_or_ne o b with rfl | hob
    · exact h.edge_ne_self o hu
    · exact hb (by rw [hu, show o = !b by cases o <;> cases b <;> simp_all])

/-- A turned code is the smoothing against the orientation. -/
theorem isIso_smooth
    (hfree : E.numFreeCircles = D.numFreeCircles + D.loopsAt c (D.isPositive c)) :
    (D.toUnorientedDiagram.smooth c (D.isPositive c)).IsIso E.toUnorientedDiagram := by
  refine UnorientedDiagram.isIso_iff.2 ⟨hfree.symm, (skipEquiv c).symm.trans e,
    fun i => turnBack v c (((skipEquiv c).symm i : Fin D.numCrossings), false), fun y => ?_⟩
  obtain ⟨z, rfl⟩ := (D.slotsAway c).surjective y
  have hφ : ∀ w : {x : Fin D.numCrossings × Fin 4 // x.1 ≠ c},
      UnorientedDiagram.slotEquiv (D := D.toUnorientedDiagram.smooth c (D.isPositive c))
          (D' := E.toUnorientedDiagram) ((skipEquiv c).symm.trans e)
          (fun i => turnBack v c (((skipEquiv c).symm i : Fin D.numCrossings), false))
          (D.slotsAway c w) = slot v e w := by
    rintro ⟨⟨d, s⟩, hd⟩
    have hu := (skipEquiv c).symm_apply_apply ⟨d, hd⟩
    exact Prod.ext (congrArg e hu)
      (congrArg (fun u : {i : Fin D.numCrossings // i ≠ c} =>
        s + if turnBack v c (u.1, false) then 2 else 0) hu)
  obtain ⟨Y, hY, hj⟩ := h.exists_joined z.1 z.2
  obtain ⟨h₁, h₂⟩ := hj z.2 hY
  have hsm : (D.toUnorientedDiagram.smooth c (D.isPositive c)).edge (D.slotsAway c z) =
      D.slotsAway c (D.bypassPerm c (D.isPositive c) z) :=
    congrArg (fun w => D.slotsAway c (D.bypassPerm c (D.isPositive c) w))
      ((D.slotsAway c).symm_apply_apply z)
  rw [hsm, hφ, hφ, show D.bypassPerm c (D.isPositive c) z = ⟨Y, hY⟩ from Subtype.ext h₁, ← h₂]

end IsTurnedCode

end LinkDiagram

end Canon
