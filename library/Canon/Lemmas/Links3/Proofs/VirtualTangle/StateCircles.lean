import Canon.Lemmas.Links3.Proofs.VirtualTangle.Diagram
import Canon.Lemmas.Links3.VirtualTangle.State
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.ClassesSum
import Canon.Other.Proofs.Lemmas.Knot.Tangle.CloseUp
import Canon.Published3.VirtualTangle.Wire

/-!
# The circles of a tangle diagram and of its states

For a code `D` and a pairing `h` of the slots at the crossings, `D.numClosed h` is the number of the
circles through crossings that meet no end.  The proofs use it for the pairing of a state and for
the pairing of opposite slots.  In the first case these are the closed curves of the resolution of
the same state, and in the second case those of the skeleton of the diagram, always without the ones
that the diagram has apart from its crossings.

## Main results

* `Published3.Links.VirtualTangleCode.loops_resolution_ofCode`: the closed curves of a state.
* `Published3.Links.VirtualTangleCode.loops_skeleton_ofCode`: the closed curves of the skeleton.
-/

namespace Published3.Links.VirtualTangleCode

open BarNatan BarNatan.ArcDiagram

variable {b : ℕ} (D : Canon.UnorientedVirtualTangleDiagram b) (B : Finset (Fin D.numCrossings))

/-- The smoothings of a state are the same in a code and in its record. -/
theorem slotEquiv_smoothPartner (x : (Fin D.numCrossings × Fin 4) ⊕ Fin b) :
    slotEquiv D.numCrossings b (D.smoothPartner B x) =
      (ofCode D).stateSmooth (fun c : Fin D.numCrossings => decide (c ∈ B))
        (slotEquiv D.numCrossings b x) := by
  rcases x with ⟨c, p⟩ | i
  · have hs : ∀ (a : Bool) (p : Fin 4), (if a then ![3, 2, 1, 0] p else ![1, 0, 3, 2] p) =
        (crossingSmoothing true a).pair p := by
      decide
    have h : (if c ∈ B then ![3, 2, 1, 0] p else ![1, 0, 3, 2] p) =
        (crossingSmoothing true (decide (c ∈ B))).pair p :=
      (if_congr (by simp) rfl rfl).trans (hs _ p)
    exact congrArg (fun q => slotEquiv D.numCrossings b (.inl (c, q))) h
  · rfl

/-- The curves of a state are the same in a code and in its record. -/
theorem sameComponent_slotEquiv_iff (x y : (Fin D.numCrossings × Fin 4) ⊕ Fin b) :
    (ofCode D).sameComponent (fun c : Fin D.numCrossings => decide (c ∈ B))
        (slotEquiv D.numCrossings b x) (slotEquiv D.numCrossings b y) ↔
      Canon.generatedSetoid D.edge (D.smoothPartner B) x y := by
  refine Iff.trans ?_ (Canon.generatedSetoid_map_iff (slotEquiv D.numCrossings b)
    (fun x => (pair_slotEquiv D x).symm) (slotEquiv_smoothPartner D B))
  exact iff_of_eq (congrArg (fun r => (Relation.EqvGen.setoid r) (slotEquiv D.numCrossings b x)
    (slotEquiv D.numCrossings b y)) (funext₂ fun _ _ => propext (or_congr eq_comm eq_comm)))

/-- **The circles of a state**: the closed curves of its resolution are those that the diagram has
apart from its crossings and the circles that meet no end. -/
theorem loops_resolution_ofCode :
    ((ofCode D).resolution fun c : Fin D.numCrossings => decide (c ∈ B)).loops =
      D.numFreeCircles + D.numClosed (D.smoothPartner B) := by
  let e := Quotient.congr (slotEquiv D.numCrossings b) fun x y =>
    (sameComponent_slotEquiv_iff D B x y).symm
  exact ((ofCode D).loops_resolution_eq _).trans (congrArg (D.numFreeCircles + ·)
    (Nat.card_congr (Equiv.subtypeEquiv e fun c => forall_congr' fun i =>
      not_congr ⟨fun h => (congrArg e h).symm, fun h => e.injective h.symm⟩)).symm)

/-- The marked points of the arcs of a code and of the strands through its crossings. -/
abbrev StrandPoint : Type :=
  SubstEnd (Fin (ofCode D).numCrossings) (fun _ => 4) b (fun _ => Fin 0) fun _ _ => 0

/-- The slot or the end of a code at a marked point of an arc or of a strand through a crossing. -/
def slotAt : StrandPoint D → (Fin D.numCrossings × Fin 4) ⊕ Fin b
  | Sum.inl x => (slotEquiv _ b).symm x
  | Sum.inr ⟨c, Sum.inl p⟩ => Sum.inl (c, p)
  | Sum.inr ⟨_, Sum.inr y⟩ => y.1.elim0

theorem slotAt_substSeam (z : StrandPoint D) : slotAt D (substSeam z) = slotAt D z := by
  rcases z with (q | ⟨c, p⟩) | ⟨c, (p | y)⟩
  · rfl
  · rfl
  · rfl
  · exact y.1.elim0

/-- The curves through the arcs and the crossings of a diagram, as those of its code. -/
theorem generated_slotAt_iff (z z' : StrandPoint D) :
    (curveSetoid (substArc_involutive (ofCode D).arcs fun _ =>
        VirtualTangleDiagram.crossingSkeleton) substSeam_involutive).r z z' ↔
      Canon.generatedSetoid D.edge D.opposite (slotAt D z) (slotAt D z') := by
  rw [curveSetoid_iff_eqvGen]
  constructor
  · intro h
    induction h with
    | refl => exact Setoid.refl' _ _
    | symm _ _ _ ih => exact Setoid.symm' _ ih
    | trans _ _ _ _ _ ih ih' => exact Setoid.trans' _ ih ih'
    | rel x y h =>
      rcases h with rfl | rfl
      · rcases x with x | ⟨c, (p | y)⟩
        · exact Relation.EqvGen.rel _ _ (Or.inl ((slotEquiv _ b).symm_apply_apply _).symm)
        · exact Relation.EqvGen.rel _ _ (Or.inr rfl)
        · exact y.1.elim0
      · rw [slotAt_substSeam]
  · have key : ∀ x y, Canon.generatedSetoid D.edge D.opposite x y → Relation.EqvGen (fun u v =>
        v = substArc (ofCode D).arcs (fun _ => VirtualTangleDiagram.crossingSkeleton) u ∨
          v = substSeam u) (Sum.inl (slotEquiv _ b x) : StrandPoint D)
            (Sum.inl (slotEquiv _ b y)) := by
      intro x y h
      induction h with
      | refl => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans _ _ _ ih'
      | rel x y h =>
        rcases h with rfl | rfl
        · exact Relation.EqvGen.rel _ _ (Or.inl (congrArg Sum.inl (pair_slotEquiv D x).symm))
        · rcases x with ⟨c, p⟩ | q
          · refine Relation.EqvGen.trans _ (Sum.inr ⟨c, Sum.inl p⟩) _
              (Relation.EqvGen.rel _ _ (Or.inr rfl)) ?_
            refine Relation.EqvGen.trans _ (Sum.inr ⟨c, Sum.inl (p + 2)⟩) _
              (Relation.EqvGen.rel _ _ (Or.inl rfl)) ?_
            exact Relation.EqvGen.rel _ _ (Or.inr rfl)
          · exact Relation.EqvGen.refl _
    have hseam : ∀ z : StrandPoint D, Relation.EqvGen (fun u v =>
        v = substArc (ofCode D).arcs (fun _ => VirtualTangleDiagram.crossingSkeleton) u ∨
          v = substSeam u) z (Sum.inl (slotEquiv _ b (slotAt D z))) := by
      rintro (x | ⟨c, (p | y)⟩)
      · exact (congrArg Sum.inl ((slotEquiv _ b).apply_symm_apply x)).symm ▸
          Relation.EqvGen.refl _
      · exact Relation.EqvGen.rel _ _ (Or.inr rfl)
      · exact y.1.elim0
    intro h
    exact (hseam z).trans _ _ _ ((key _ _ h).trans _ _ _ (hseam z').symm)

/-- **The closed curves of the skeleton** of a diagram are those that the diagram has apart from its
crossings and the circles under the pairing of opposite slots that meet no end. -/
theorem loops_skeleton_ofCode :
    (ofCode D).skeleton.loops = D.numFreeCircles + D.numClosed D.opposite := by
  let e : Quotient (curveSetoid (substArc_involutive (ofCode D).arcs fun _ =>
        VirtualTangleDiagram.crossingSkeleton) substSeam_involutive) ≃
      Quotient (Canon.generatedSetoid D.edge D.opposite) :=
    Equiv.ofBijective (Quotient.map' (slotAt D) fun _ _ h => (generated_slotAt_iff D _ _).1 h) <| by
      constructor
      · rintro ⟨z⟩ ⟨z'⟩ h
        exact Quotient.sound ((generated_slotAt_iff D z z').2 (Quotient.exact h))
      · rintro ⟨x⟩
        exact ⟨Quotient.mk _ (Sum.inl (slotEquiv _ b x)),
          congrArg (Quotient.mk _) ((slotEquiv _ b).symm_apply_apply x)⟩
  have h : ∑ _c : Fin (ofCode D).numCrossings, VirtualTangleDiagram.crossingSkeleton.loops = 0 :=
    Finset.sum_const_zero
  change D.numFreeCircles + ∑ _c : Fin (ofCode D).numCrossings,
      VirtualTangleDiagram.crossingSkeleton.loops +
    Fintype.card (SubstLoop (ofCode D).arcs fun _ => VirtualTangleDiagram.crossingSkeleton) = _
  rw [h, add_zero, ← Nat.card_eq_fintype_card]
  refine congrArg _ (Nat.card_congr (Equiv.subtypeEquiv e fun c => ?_))
  constructor
  · intro h q hq
    exact h (Sum.inl (Sum.inl q)) (e.injective hq.symm) rfl
  · intro h z hz hfix
    rcases z with (q | ⟨c, p⟩) | ⟨c, (p | y)⟩
    · exact h q (congrArg e hz).symm
    · exact Sum.inr_ne_inl hfix
    · exact Sum.inl_ne_inr hfix
    · exact y.1.elim0

end Published3.Links.VirtualTangleCode
