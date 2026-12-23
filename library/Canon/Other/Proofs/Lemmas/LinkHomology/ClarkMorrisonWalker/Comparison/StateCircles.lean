import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.TangleBracket
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.StrandPoints

/-!
# The circles of a state through the cells of its disoriented smoothing

Each circle without marks and each side of a mark lies on one circle of the state, and two of
them lie on one circle exactly if intervals and marks lead from one to the other.

## Main definitions

* `ClarkMorrisonWalker.stateCircle`: the circle of the state through a cell.

## Main results

* `ClarkMorrisonWalker.stateCircle_eq`;
* `ClarkMorrisonWalker.rel_of_stateCircle_eq`.
-/

noncomputable section

namespace Canon.ClarkMorrisonWalker

open Function Relation Sum LinkHomology UnorientedVirtualTangleDiagram
open VirtualTangleDiagram (ofLinkDiagram)

variable {D : LinkDiagram} {hD : (ofLinkDiagram D).IsPlanar} {B : Finset (Fin D.numCrossings)}

variable (hD) in
/-- The circle of the state through a circle or a side of a mark of its disoriented smoothing. -/
def stateCircle (a : (disorientedSmoothing D B).Circle ⊕ StateMark D B × Bool) :
    (stateSmoothing hD B).Circle :=
  closedCircleOf hD B (exists_point a).choose

/-- Off disoriented crossings and across marks alike the smoothing joins slots of one circle. -/
theorem smoothPartner_markSlot (m : StateMark D B) (b : Bool) :
    D.smoothPartner B (markSlot D B m b) = markSlot D B m (!b) := by
  obtain ⟨⟨c, hc⟩, t⟩ := m
  simp only [IsDisorientedAt] at hc
  cases hp : D.isPositive c <;> simp [hp] at hc <;> cases t <;> cases b <;>
    simp [markSlot, UnorientedDiagram.smoothPartner, hp, hc]

/-- Slots joined by edges and arcs of the state lie on one circle. -/
theorem closedCircleOf_eq_of_cutSetoid {p q : MarkedPoint D.toUnorientedDiagram}
    (h : cutSetoid D (IsDisorientedAt D B) p q) :
    closedCircleOf hD B p = closedCircleOf hD B q := by
  refine Setoid.ker_def.1 ((cutSetoid_le_iff (s := Setoid.ker (closedCircleOf hD B))).2
    ⟨fun x => ?_, fun x hx => ?_⟩ h)
  · exact (closedCircleOf_eq_iff hD _ _).2
      (D.toUnorientedDiagram.circleThrough_edge B x).symm
  · refine (closedCircleOf_eq_iff hD _ _).2 ?_
    rw [← markStop_eq_orientedPartner hx, markStop, if_neg hx]
    exact (D.toUnorientedDiagram.circleThrough_smoothPartner B x).symm

/-- A cell lies on the circle of each of its points. -/
theorem stateCircle_eq {p : MarkedPoint D.toUnorientedDiagram}
    {a : (disorientedSmoothing D B).Circle ⊕ StateMark D B × Bool} (h : LiesOn D B p a) :
    stateCircle hD a = closedCircleOf hD B p := by
  have h' := (exists_point a).choose_spec
  unfold stateCircle
  generalize (exists_point a).choose = p' at h'
  rcases a with (⟨S, hS⟩ | i) | y
  · obtain ⟨x, hx, rfl⟩ := h
    obtain ⟨x', hx', rfl⟩ := h'
    exact closedCircleOf_eq_of_cutSetoid (cutSetoid_of_strandStep (strandStep_of_mem_closure
      ((Finset.ext_iff.1 (eq_closure_of_mem_unmarkedCircle hS hx').1 x).1 hx)))
  · exact congrArg (closedCircleOf hD B) (h'.trans h.symm)
  · exact closedCircleOf_eq_of_cutSetoid
      (Setoid.trans' _ (Setoid.symm' _ (cutSetoid_markSlot_of_liesOn h'))
        (cutSetoid_markSlot_of_liesOn h))

/-- The two sides of a mark lie on one circle. -/
theorem stateCircle_mark_not (m : StateMark D B) (b : Bool) :
    stateCircle hD (inr (m, !b)) = stateCircle hD (inr (m, b)) := by
  rw [stateCircle_eq (liesOn_markSlot _), stateCircle_eq (liesOn_markSlot _)]
  refine (closedCircleOf_eq_iff hD _ _).2 ?_
  rw [← smoothPartner_markSlot]
  exact D.toUnorientedDiagram.circleThrough_smoothPartner B _

/-- Cells on one circle are joined by intervals and marks. -/
theorem rel_of_stateCircle_eq
    (r : Setoid ((disorientedSmoothing D B).Circle ⊕ StateMark D B × Bool))
    (hint : ∀ y, r (inr y) (inr (stateInterval y)))
    (hmark : ∀ m, r (inr (m, true)) (inr (m, false)))
    {a b : (disorientedSmoothing D B).Circle ⊕ StateMark D B × Bool}
    (h : stateCircle hD a = stateCircle hD b) : r a b := by
  let G : MarkedPoint D.toUnorientedDiagram → Quotient r := fun p =>
    Quotient.mk r (exists_liesOn B p).choose
  have hcell : ∀ {p p' c c'}, cutSetoid D (IsDisorientedAt D B) p p' → LiesOn D B p c →
      LiesOn D B p' c' → r c c' := fun hp hc hc' => by
    rcases eq_or_interval_of_cutSetoid hp hc hc' with rfl | ⟨y, rfl, rfl⟩
    exacts [r.refl _, hint y]
  have hG : ∀ {p c}, LiesOn D B p c → G p = Quotient.mk r c := fun {p c} hc =>
    Quotient.sound (hcell (Setoid.refl' _ p) (exists_liesOn B p).choose_spec hc)
  have hstep : ∀ {p p'}, cutSetoid D (IsDisorientedAt D B) p p' → G p = G p' := fun {p p'} hp =>
    Quotient.sound (hcell hp (exists_liesOn B p).choose_spec (exists_liesOn B p').choose_spec)
  have hsmooth : ∀ x, G (inl x) = G (inl (D.smoothPartner B x)) := fun x => by
    by_cases hx : IsDisorientedAt D B x.1
    · obtain ⟨⟨m, b⟩, rfl⟩ := exists_markSlot hx
      rw [smoothPartner_markSlot, hG (liesOn_markSlot (m, b)), hG (liesOn_markSlot (m, !b))]
      refine Quotient.sound ?_
      cases b
      exacts [r.symm (hmark m), hmark m]
    · refine hstep ?_
      rw [show D.smoothPartner B x = orientedPartner D x by
        rw [← markStop_eq_orientedPartner hx, markStop, if_neg hx]]
      exact cutSetoid_orientedPartner hx
  have hpath : ∀ x y, D.toUnorientedDiagram.stateSetoid B x y → G (inl x) = G (inl y) := by
    intro x y hxy
    induction hxy with
    | rel x y hxy =>
      rcases hxy with rfl | rfl
      exacts [hstep (cutSetoid_edge x), hsmooth x]
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  refine Quotient.exact ((hG (exists_point a).choose_spec).symm.trans (Eq.trans ?_
    (hG (exists_point b).choose_spec)))
  unfold stateCircle at h
  generalize (exists_point a).choose = p at h ⊢
  generalize (exists_point b).choose = q at h ⊢
  have e := (closedCircleOf_eq_iff hD p q).1 h
  rcases p with x | i <;> rcases q with y | j
  · exact hpath _ _ ((D.toUnorientedDiagram.circleThrough_eq_iff B).1 e)
  · exact (nomatch e)
  · exact (nomatch e)
  · exact congrArg (G ∘ inr) (inr_injective e)

end Canon.ClarkMorrisonWalker

end
