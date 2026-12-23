import Canon.Other.Proofs.Knot.Tangle.ArcDiagramAction
import Canon.Other.Proofs.Lemmas.Knot.Tangle.GluedClasses
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.NestedCircles
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StateSweep

/-!
# States of a filled arc diagram

A state of an arc diagram filled with tangle diagrams is a state of each of them. Its circles and
arcs are the classes of the places of the diagrams and the marked points, and so are the circles
and arcs of the arc diagram filled with the smoothings at the states.
-/

namespace Canon.UnorientedVirtualTangleDiagram

variable {b : ℕ} (C : UnorientedVirtualTangleDiagram b)

/-- The smoothing partner of a slot of a crossing. -/
def slotPartner (B : Finset (Fin C.numCrossings)) (x : Fin C.numCrossings × Fin 4) :
    Fin C.numCrossings × Fin 4 :=
  (x.1, if x.1 ∈ B then ![3, 2, 1, 0] x.2 else ![1, 0, 3, 2] x.2)

end Canon.UnorientedVirtualTangleDiagram

namespace Canon.ArcCode

open BarNatan UnorientedVirtualTangleDiagram Sum Relation

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ} (D : ArcCode k l)
  (C : ∀ i, UnorientedVirtualTangleDiagram (k i))

/-- The crossings of a filled diagram are those of the pieces. -/
abbrev fillCrossing : (Σ i, Fin (C i).numCrossings) ≃ Fin (D.fill C).numCrossings :=
  finSigmaFinEquiv

/-- The state of a filled diagram that is given by states of the pieces. -/
def joinedState (B : ∀ i, Finset (Fin (C i).numCrossings)) :
    Finset (Fin (D.fill C).numCrossings) :=
  (Finset.univ.sigma B).map (D.fillCrossing C).toEmbedding

theorem mem_joinedState {B : ∀ i, Finset (Fin (C i).numCrossings)} {i : Fin d}
    {c : Fin (C i).numCrossings} :
    D.fillCrossing C ⟨i, c⟩ ∈ D.joinedState C B ↔ c ∈ B i := by
  unfold joinedState
  rw [Finset.mem_map_equiv, Equiv.symm_apply_apply, Finset.mem_sigma]
  exact and_iff_right (Finset.mem_univ i)

/-- The places of the pieces and the marked points of the diagram. -/
abbrev FillPoint : Type :=
  GluePlace k l fun i => Fin (C i).numCrossings × Fin 4

/-- The remaining points are the places of the filled diagram. -/
abbrev fillPlace : Remaining l (fun i => Fin (C i).numCrossings × Fin 4) ≃ (D.fill C).Place :=
  fillPlaceEquiv _ l

/-- The steps of states of the pieces. -/
abbrev stateSteps (Bs : List (∀ i, Finset (Fin (C i).numCrossings))) :
    List (∀ i, Fin (C i).numCrossings × Fin 4 → Fin (C i).numCrossings × Fin 4) :=
  Bs.map fun B i => (C i).slotPartner (B i)

/-- The classes of places and marked points at some states. -/
abbrev fillClasses (Bs : List (∀ i, Finset (Fin (C i).numCrossings))) :
    Setoid (FillPoint (l := l) C) :=
  D.gluedClasses (fun i => (C i).edge) (stateSteps C Bs)

variable {B B' : ∀ i, Finset (Fin (C i).numCrossings)}
  {Bs : List (∀ i, Finset (Fin (C i).numCrossings))}

theorem fill_smoothPartner (B : ∀ i, Finset (Fin (C i).numCrossings))
    (a : Remaining l fun i => Fin (C i).numCrossings × Fin 4) :
    (D.fill C).smoothPartner (D.joinedState C B) (D.fillPlace C a) =
      D.fillPlace C (innerStep (fun i => (C i).slotPartner (B i)) a) := by
  rcases a with ⟨i, c, s⟩ | o
  · show inl (D.fillCrossing C ⟨i, c⟩,
        if D.fillCrossing C ⟨i, c⟩ ∈ D.joinedState C B then
          ![3, 2, 1, 0] s else ![1, 0, 3, 2] s) =
      inl (D.fillCrossing C ⟨i, c⟩,
        if c ∈ B i then ![3, 2, 1, 0] s else ![1, 0, 3, 2] s)
    simp only [D.mem_joinedState C]
  · rfl

theorem fill_edge_fillPlace (a : Remaining l fun i => Fin (C i).numCrossings × Fin 4) :
    (D.fill C).edge (D.fillPlace C a) = D.fillPlace C
      (D.pathPartner (e := fun i => (C i).edge) (fun i => (C i).edge_edge)
        (fun i => (C i).edge_ne) a) :=
  D.fillEdge_apply C a

theorem fillClasses_of_step {x : (D.fill C).Place} (hB : B ∈ Bs) :
    D.fillClasses C Bs (remainingIncl k ((D.fillPlace C).symm x))
        (remainingIncl k ((D.fillPlace C).symm ((D.fill C).edge x))) ∧
      D.fillClasses C Bs (remainingIncl k ((D.fillPlace C).symm x))
        (remainingIncl k
          ((D.fillPlace C).symm ((D.fill C).smoothPartner (D.joinedState C B) x))) := by
  obtain ⟨a, rfl⟩ := (D.fillPlace C).surjective x
  rw [fill_edge_fillPlace, fill_smoothPartner, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply]
  exact ⟨D.gluedClasses_of_glueSetoid (D.glueSetoid_pathPartner _ _ a),
    .rel _ _ (.inr ⟨_, List.mem_map_of_mem hB, a, rfl, rfl⟩)⟩

theorem stateSetoid_le_fillClasses (hB : B ∈ Bs) :
    (D.fill C).stateSetoid (D.joinedState C B) ≤ Setoid.comap
      (fun x => remainingIncl k ((D.fillPlace C).symm x)) (D.fillClasses C Bs) :=
  Setoid.eqvGen_le fun x y h => by
    rcases h with rfl | rfl
    exacts [(D.fillClasses_of_step C hB).1, (D.fillClasses_of_step C hB).2]

theorem le_sweepSetoid_of_pathClasses {r : Setoid (D.fill C).Place}
    (hedge : ∀ x, r x ((D.fill C).edge x))
    (hstep : ∀ B ∈ Bs, ∀ x, r x ((D.fill C).smoothPartner (D.joinedState C B) x))
    {a b : Remaining l fun i => Fin (C i).numCrossings × Fin 4}
    (h : D.fillClasses C Bs (remainingIncl k a) (remainingIncl k b)) :
    r (D.fillPlace C a) (D.fillPlace C b) := by
  have h' := (D.gluedClasses_remainingIncl_iff (fun i => (C i).edge_edge)
    (fun i => (C i).edge_ne)).1 h
  clear h
  induction h' with
  | rel a b h =>
    rcases h with rfl | ⟨σ, hσ, rfl⟩
    · rw [← fill_edge_fillPlace]
      exact hedge _
    · obtain ⟨B, hB, rfl⟩ := List.mem_map.1 hσ
      rw [← fill_smoothPartner]
      exact hstep B hB _
  | refl a => exact r.refl' _
  | symm _ _ _ ih => exact r.symm' ih
  | trans _ _ _ _ _ ih ih' => exact r.trans' ih ih'

/-- Places share a class of a state of the filled diagram when they do among all points. -/
theorem stateSetoid_fill_iff {x y : (D.fill C).Place} :
    (D.fill C).stateSetoid (D.joinedState C B) x y ↔
      D.fillClasses C [B] (remainingIncl k ((D.fillPlace C).symm x))
        (remainingIncl k ((D.fillPlace C).symm y)) := by
  refine ⟨fun h => D.stateSetoid_le_fillClasses C (List.mem_singleton_self _) h, fun h => ?_⟩
  simpa only [Equiv.apply_symm_apply] using D.le_sweepSetoid_of_pathClasses C
    (r := (D.fill C).stateSetoid (D.joinedState C B)) (fun x => .rel _ _ (.inl rfl))
    (fun B' hB' x => by obtain rfl := List.mem_singleton.1 hB'; exact .rel _ _ (.inr rfl)) h

/-- Places share a piece between two states of the filled diagram when they share a class. -/
theorem sweepSetoid_fill_iff {x y : (D.fill C).Place} :
    (D.fill C).sweepSetoid (D.joinedState C B) (D.joinedState C B') x y ↔
      D.fillClasses C [B, B'] (remainingIncl k ((D.fillPlace C).symm x))
        (remainingIncl k ((D.fillPlace C).symm y)) := by
  refine ⟨fun h => (sup_le (D.stateSetoid_le_fillClasses C (Bs := [B, B']) (by simp))
    (D.stateSetoid_le_fillClasses C (Bs := [B, B']) (by simp))) h, fun h => ?_⟩
  simpa only [Equiv.apply_symm_apply] using D.le_sweepSetoid_of_pathClasses C
    (r := (D.fill C).sweepSetoid (D.joinedState C B) (D.joinedState C B'))
    (fun x => (le_sup_left : (D.fill C).stateSetoid _ ≤ _) (.rel _ _ (.inl rfl)))
    (fun B'' hB'' x => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hB''
      rcases hB'' with rfl | rfl
      · exact (le_sup_left : (D.fill C).stateSetoid _ ≤ _) (.rel _ _ (.inr rfl))
      · exact (le_sup_right : (D.fill C).stateSetoid _ ≤ _) (.rel _ _ (.inr rfl))) h

theorem fillClasses_mono {Bs' : List (∀ i, Finset (Fin (C i).numCrossings))} (h : Bs ⊆ Bs')
    {x y : FillPoint (l := l) C} (hxy : D.fillClasses C Bs x y) : D.fillClasses C Bs' x y :=
  D.gluedClasses_mono (List.map_subset _ h) hxy

/-- A class inside a piece is part of a class of the filled diagram. -/
theorem fillClasses_inl (hB : B ∈ Bs) {i : Fin d} {w w' : (C i).Place}
    (h : (C i).stateSetoid (B i) w w') : D.fillClasses C Bs (inl ⟨i, w⟩) (inl ⟨i, w'⟩) := by
  induction h with
  | rel w w' h =>
    rcases h with rfl | rfl
    · exact .rel _ _ (.inl (.inl rfl))
    · rcases w with x | j
      · exact .rel _ _ (.inr ⟨_, List.mem_map_of_mem hB, inl ⟨i, x⟩, rfl, rfl⟩)
      · exact .refl _
  | refl a => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

variable (hC : ∀ i, (C i).IsPlanar) (B : ∀ i, Finset (Fin (C i).numCrossings))

/-- The smoothings of the pieces at their states. -/
abbrev stateFamily (i : Fin d) : Smoothing (k i) :=
  stateSmoothing (hC i) (B i)

theorem stateSetoid_inr_iff {i : Fin d} {o o' : Fin (k i)} :
    (C i).stateSetoid (B i) (inr o) (inr o') ↔ o' = o ∨ o' = (stateFamily C hC B i).arc o := by
  rw [stateFamily, stateSmoothing_arc]
  constructor
  · intro h
    refine (em (o' = o)).imp_right fun hne => ?_
    exact (((C i).stateOtherEnd_eq_iff _).2 (((C i).stateJoins_iff _).2 ⟨Ne.symm hne, h⟩)).symm
  · rintro (rfl | rfl)
    · exact .refl _
    · exact (((C i).stateJoins_iff _).1 ((C i).stateJoins_stateOtherEnd (B i) o)).2

/-- A place lies on a state path to a marked point, or a point is that point. -/
def PointLeads (z : FillPoint (l := l) C) (a : Point k l) : Prop :=
  z = inr a ∨ ∃ i w o, z = inl ⟨i, w⟩ ∧ a = inl ⟨i, o⟩ ∧ (C i).stateSetoid (B i) w (inr o)

theorem fillClasses_of_pointLeads {z : FillPoint (l := l) C} {a : Point k l}
    (h : PointLeads C B z a) : D.fillClasses C [B] z (inr a) := by
  rcases h with rfl | ⟨i, w, o, rfl, rfl, h⟩
  · exact .refl _
  · exact .trans _ _ _ (D.fillClasses_inl C (List.mem_singleton_self _) h)
      (.rel _ _ (.inl (.inr rfl)))

theorem fillClasses_inr {a b : Point k l}
    (h : EqvGen (Step [holePartner (stateFamily C hC B), D.arc]) a b) :
    D.fillClasses C [B] (inr a) (inr b) := by
  induction h with
  | rel a b h =>
    obtain ⟨σ, hσ, rfl⟩ := h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
    rcases hσ with rfl | rfl
    · rcases a with ⟨i, o⟩ | o
      · exact .trans _ (inl ⟨i, inr o⟩) _ (.rel _ _ (.inl (.inr rfl)))
          (.trans _ (inl ⟨i, inr ((stateFamily C hC B i).arc o)⟩) _
            (D.fillClasses_inl C (List.mem_singleton_self _)
              ((stateSetoid_inr_iff C hC B).2 (.inr rfl)))
            (.rel _ _ (.inl (.inr rfl))))
      · exact .refl _
    · exact .rel _ _ (.inl (.inl rfl))
  | refl a => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

theorem pointLeads_unique {z : FillPoint (l := l) C} {a b : Point k l} (ha : PointLeads C B z a)
    (hb : PointLeads C B z b) :
    EqvGen (Step [holePartner (stateFamily C hC B), D.arc]) a b := by
  rcases ha with rfl | ⟨i, w, o, rfl, rfl, ha⟩
  · rcases hb with e | ⟨i, w, o, e, -, -⟩
    · exact inr.inj e ▸ .refl _
    · cases e
  · rcases hb with e | ⟨i', w', o', e, rfl, hb⟩
    · cases e
    cases inl.inj e
    rcases (stateSetoid_inr_iff C hC B).1 (.trans _ _ _ (.symm _ _ ha) hb) with rfl | rfl
    · exact .refl _
    · exact .rel _ _ ⟨holePartner (stateFamily C hC B), List.mem_cons_self, rfl⟩

/-- A class of one state is inside a piece or a class of the diagram with the smoothings. -/
theorem fillClasses_cases {z z' : FillPoint (l := l) C} (h : D.fillClasses C [B] z z') :
    (∃ i w w', z = inl ⟨i, w⟩ ∧ z' = inl ⟨i, w'⟩ ∧ (C i).stateSetoid (B i) w w') ∨
    ∃ a b, PointLeads C B z a ∧ PointLeads C B z' b ∧
      EqvGen (Step [holePartner (stateFamily C hC B), D.arc]) a b := by
  have hrefl : ∀ z : FillPoint (l := l) C,
      (∃ i w w', z = inl ⟨i, w⟩ ∧ z = inl ⟨i, w'⟩ ∧ (C i).stateSetoid (B i) w w') ∨
      ∃ a b, PointLeads C B z a ∧ PointLeads C B z b ∧
        EqvGen (Step [holePartner (stateFamily C hC B), D.arc]) a b := by
    rintro (⟨i, w⟩ | x)
    · exact .inl ⟨i, w, w, rfl, rfl, .refl _⟩
    · exact .inr ⟨x, x, .inl rfl, .inl rfl, .refl _⟩
  induction h with
  | rel z z' h =>
    rcases h with (rfl | rfl) | ⟨σ, hσ, a, rfl, rfl⟩
    · rcases z with ⟨i, w⟩ | x
      · exact .inl ⟨i, w, (C i).edge w, rfl, rfl, .rel _ _ (.inl rfl)⟩
      · exact .inr ⟨x, D.arc x, .inl rfl, .inl rfl, .rel _ _ ⟨_, by simp, rfl⟩⟩
    · rcases z with ⟨i, w | o⟩ | ⟨i, o⟩ | o
      · exact hrefl _
      · exact .inr ⟨_, _, .inr ⟨i, inr o, o, rfl, rfl, .refl _⟩, .inl rfl, .refl _⟩
      · exact .inr ⟨_, _, .inl rfl, .inr ⟨i, inr o, o, rfl, rfl, .refl _⟩, .refl _⟩
      · exact hrefl _
    · obtain rfl := List.mem_singleton.1 hσ
      rcases a with ⟨i, x⟩ | o
      · exact .inl ⟨i, inl x, inl ((C i).slotPartner (B i) x), rfl, rfl, .rel _ _ (.inr rfl)⟩
      · exact hrefl _
  | refl z => exact hrefl z
  | symm z z' _ ih =>
    rcases ih with ⟨i, w, w', rfl, rfl, h⟩ | ⟨a, b, ha, hb, hab⟩
    · exact .inl ⟨i, w', w, rfl, rfl, .symm _ _ h⟩
    · exact .inr ⟨b, a, hb, ha, .symm _ _ hab⟩
  | trans z z' z'' _ _ ih ih' =>
    have hlift : ∀ {i w w' a}, (C i).stateSetoid (B i) w w' →
        PointLeads C B (inl ⟨i, w'⟩ : FillPoint (l := l) C) a → PointLeads C B (inl ⟨i, w⟩) a := by
      rintro i w w' a h (e | ⟨i', w'', o, e, rfl, h'⟩)
      · cases e
      cases inl.inj e
      exact .inr ⟨i, w, o, rfl, rfl, .trans _ _ _ h h'⟩
    rcases ih with ⟨i, w, w', rfl, rfl, h⟩ | ⟨a, b, ha, hb, hab⟩
    · rcases ih' with ⟨i', v, v', e, rfl, h'⟩ | ⟨a', b', ha', hb', hab'⟩
      · cases inl.inj e
        exact .inl ⟨i, w, v', rfl, rfl, .trans _ _ _ h h'⟩
      · exact .inr ⟨a', b', hlift h ha', hb', hab'⟩
    · rcases ih' with ⟨i', v, v', rfl, rfl, h'⟩ | ⟨a', b', ha', hb', hab'⟩
      · exact .inr ⟨a, b, ha, hlift (.symm _ _ h') hb, hab⟩
      · exact .inr ⟨a, b', ha, hb',
          .trans _ _ _ hab (.trans _ _ _ (D.pointLeads_unique C hC B hb ha') hab')⟩

/-- The ends of a state of the filled diagram are those of the filling with the smoothings. -/
theorem stateOtherEnd_fill (o : Fin l) :
    (D.fill C).stateOtherEnd (D.joinedState C B) o = D.rimEnd (stateFamily C hC B) o := by
  refine ((D.fill C).stateOtherEnd_eq_iff _).2 (((D.fill C).stateJoins_iff _).2
    ⟨(D.rimEnd_ne (stateFamily C hC B) o).symm, (D.stateSetoid_fill_iff C).2 ?_⟩)
  exact D.fillClasses_inr C hC B ((D.eqvGen_inr_iff (stateFamily C hC B)).2 (.inr rfl))

end Canon.ArcCode
