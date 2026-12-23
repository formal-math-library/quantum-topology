import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.StateSurface

/-!
# Points on the circles and strands of disoriented smoothings

The oriented resolution at a crossing does not depend on the state. So the strands of a state are
the classes of points joined by edges and by the oriented arcs off a set of crossings, those with
the disoriented resolution, and cutting at fewer crossings joins strands.
-/

namespace Canon.ClarkMorrisonWalker

open Function Relation LinkHomology

variable (D : LinkDiagram)

/-- The slot at the other end of the arc of the oriented resolution. -/
def orientedPartner (x : Fin D.numCrossings × Fin 4) : Fin D.numCrossings × Fin 4 :=
  D.smoothPartner (Finset.univ.filter fun c => D.isPositive c = false) x

/-- One step along an edge, or along an oriented arc at a crossing where `P` fails. -/
def CutStep (P : Fin D.numCrossings → Prop) (a b : MarkedPoint D.toUnorientedDiagram) : Prop :=
  ∃ x, a = .inl x ∧ (b = .inl (D.edge x) ∨ (¬P x.1 ∧ b = .inl (orientedPartner D x)))

/-- The points on one strand or circle when the crossings in `P` are cut. -/
def cutSetoid (P : Fin D.numCrossings → Prop) : Setoid (MarkedPoint D.toUnorientedDiagram) :=
  EqvGen.setoid (CutStep D P)

variable {D} {B B' : Finset (Fin D.numCrossings)} {P Q : Fin D.numCrossings → Prop}

@[simp]
theorem orientedPartner_fst (x : Fin D.numCrossings × Fin 4) : (orientedPartner D x).1 = x.1 :=
  rfl

theorem orientedPartner_involutive : Involutive (orientedPartner D) :=
  D.smoothPartner_involutive _

theorem orientedPartner_ne (x : Fin D.numCrossings × Fin 4) : orientedPartner D x ≠ x :=
  D.smoothPartner_ne _ x

/-- An arc of an oriented resolution has an incoming and an outgoing end. -/
theorem isOutgoing_orientedPartner (x : Fin D.numCrossings × Fin 4) :
    D.isOutgoing (orientedPartner D x) = !D.isOutgoing x := by
  obtain ⟨c, s⟩ := x
  simp only [orientedPartner, UnorientedDiagram.smoothPartner, LinkDiagram.isOutgoing]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  generalize D.isPositive c = p
  revert p s
  decide

/-- Off the disoriented crossings of a state its arcs are those of the oriented resolutions. -/
theorem markStop_eq_orientedPartner {x : Fin D.numCrossings × Fin 4}
    (h : ¬IsDisorientedAt D B x.1) : markStop D B x = orientedPartner D x := by
  rw [markStop, if_neg h]
  refine D.smoothPartner_of_iff ?_
  simp only [IsDisorientedAt] at h
  by_cases hc : x.1 ∈ B <;> cases hp : D.isPositive x.1 <;> simp [hc, hp] at h ⊢

/-- The arc of the oriented resolution at a crossing joins the sides of its two marks that lie
on one side. -/
theorem orientedPartner_markSlot (c : {c // IsDisorientedAt D B c}) (t b : Bool) :
    orientedPartner D (markSlot D B (c, t) b) = markSlot D B (c, !t) b := by
  unfold orientedPartner markSlot UnorientedDiagram.smoothPartner
  cases hp : D.isPositive c.1 <;> cases t <;> cases b <;> simp [hp]

/-- A side of a mark is determined by its slot. -/
theorem markSlot_injective :
    Injective fun y : StateMark D B × Bool => markSlot D B y.1 y.2 := fun y _ h =>
  (existsUnique_markSlot (markStop_markSlot y.1 y.2)).unique rfl h.symm

/-- A side of a mark of each slot of a crossing resolved in the disoriented way. -/
theorem exists_markSlot {x : Fin D.numCrossings × Fin 4} (h : IsDisorientedAt D B x.1) :
    ∃ y : StateMark D B × Bool, markSlot D B y.1 y.2 = x :=
  (existsUnique_markSlot (markStop_eq_self_iff.2 h)).exists

theorem cutSetoid_edge (x : Fin D.numCrossings × Fin 4) :
    cutSetoid D P (.inl x) (.inl (D.edge x)) :=
  .rel _ _ ⟨x, rfl, .inl rfl⟩

theorem cutSetoid_orientedPartner {x : Fin D.numCrossings × Fin 4} (h : ¬P x.1) :
    cutSetoid D P (.inl x) (.inl (orientedPartner D x)) :=
  .rel _ _ ⟨x, rfl, .inr ⟨h, rfl⟩⟩

theorem cutSetoid_le_iff {s : Setoid (MarkedPoint D.toUnorientedDiagram)} :
    cutSetoid D P ≤ s ↔ (∀ x, s (.inl x) (.inl (D.edge x))) ∧
      ∀ x, ¬P x.1 → s (.inl x) (.inl (orientedPartner D x)) := by
  refine ⟨fun h => ⟨fun x => h (cutSetoid_edge x),
    fun x hx => h (cutSetoid_orientedPartner hx)⟩, fun ⟨he, ho⟩ a b hab => ?_⟩
  induction hab with
  | rel a b h =>
    obtain ⟨x, rfl, rfl | ⟨hx, rfl⟩⟩ := h
    exacts [he x, ho x hx]
  | refl a => exact s.refl a
  | symm a b _ ih => exact s.symm ih
  | trans a b c _ _ ih ih' => exact s.trans ih ih'

/-- Cutting at fewer crossings joins strands. -/
theorem cutSetoid_mono (h : ∀ c, Q c → P c) : cutSetoid D P ≤ cutSetoid D Q :=
  cutSetoid_le_iff.2 ⟨cutSetoid_edge, fun _ hx => cutSetoid_orientedPartner (hx ∘ h _)⟩

/-- Slots on one strand of a state are joined when its disoriented crossings are cut. -/
theorem cutSetoid_of_strandStep {x y : Fin D.numCrossings × Fin 4}
    (h : EqvGen (StrandStep D B) x y) :
    cutSetoid D (IsDisorientedAt D B) (.inl x) (.inl y) := by
  induction h with
  | rel x y h =>
    rcases h with rfl | rfl
    · exact cutSetoid_edge x
    · by_cases hx : IsDisorientedAt D B x.1
      · rw [markStop_eq_self_iff.2 hx]
      · rw [markStop_eq_orientedPartner hx]
        exact cutSetoid_orientedPartner hx
  | refl x => exact Setoid.refl' _ _
  | symm x y _ ih => exact Setoid.symm' _ ih
  | trans x y z _ _ ih ih' => exact Setoid.trans' _ ih ih'

/-- Joined points are equal or slots on one strand of the state. -/
theorem strandStep_of_cutSetoid {a b : MarkedPoint D.toUnorientedDiagram}
    (h : cutSetoid D (IsDisorientedAt D B) a b) :
    a = b ∨ ∃ x y, a = .inl x ∧ b = .inl y ∧ EqvGen (StrandStep D B) x y := by
  induction h with
  | rel a b h =>
    obtain ⟨x, rfl, rfl | ⟨hx, rfl⟩⟩ := h
    · exact .inr ⟨_, _, rfl, rfl, .rel _ _ (.inl rfl)⟩
    · exact .inr ⟨_, _, rfl, rfl, .rel _ _ (.inr (markStop_eq_orientedPartner hx))⟩
  | refl a => exact .inl rfl
  | symm a b _ ih =>
    rcases ih with rfl | ⟨x, y, rfl, rfl, hxy⟩
    exacts [.inl rfl, .inr ⟨_, _, rfl, rfl, .symm _ _ hxy⟩]
  | trans a b c _ _ ih ih' =>
    rcases ih with rfl | ⟨x, y, rfl, rfl, hxy⟩
    · exact ih'
    · rcases ih' with rfl | ⟨_, z, hy, rfl, hyz⟩
      · exact .inr ⟨_, _, rfl, rfl, hxy⟩
      · exact .inr ⟨_, _, rfl, rfl, .trans _ _ _ hxy (Sum.inl.inj hy ▸ hyz)⟩

theorem strandStep_of_mem_closure {x y : Fin D.numCrossings × Fin 4}
    (h : y ∈ closureUnder D.edge (markStop D B) x) : EqvGen (StrandStep D B) x y :=
  (mem_closureUnder_iff D.edge.injective markStop_involutive.injective).1 h

theorem mem_closure_of_strandStep {x y : Fin D.numCrossings × Fin 4}
    (h : EqvGen (StrandStep D B) x y) : y ∈ closureUnder D.edge (markStop D B) x :=
  (mem_closureUnder_iff D.edge.injective markStop_involutive.injective).2 h

/-- A point on the side of a mark is on the strand of its slot. -/
theorem cutSetoid_markSlot_of_liesOn {p : MarkedPoint D.toUnorientedDiagram}
    {y : StateMark D B × Bool} (h : LiesOn D B p (.inr y)) :
    cutSetoid D (IsDisorientedAt D B) (.inl (markSlot D B y.1 y.2)) p := by
  obtain ⟨x, hx, rfl⟩ := h
  exact cutSetoid_of_strandStep (strandStep_of_mem_closure hx)

theorem liesOn_markSlot (y : StateMark D B × Bool) :
    LiesOn D B (.inl (markSlot D B y.1 y.2)) (.inr y) :=
  ⟨_, mem_closure_of_strandStep (.refl _), rfl⟩

/-- An unmarked circle is the class of each of its slots and meets no cut crossing. -/
theorem eq_closure_of_mem_unmarkedCircle {S : Finset (Fin D.numCrossings × Fin 4)}
    (hS : S ∈ unmarkedCircles D B) {x : Fin D.numCrossings × Fin 4} (hx : x ∈ S) :
    S = closureUnder D.edge (markStop D B) x ∧ ¬IsDisorientedAt D B x.1 := by
  obtain ⟨hS', hfree⟩ := Finset.mem_filter.1 hS
  obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hS'
  refine ⟨Finset.ext fun y => ?_, hfree x hx⟩
  have hzx := strandStep_of_mem_closure hx
  exact ⟨fun hy => mem_closure_of_strandStep
      (.trans _ _ _ (.symm _ _ hzx) (strandStep_of_mem_closure hy)),
    fun hy => mem_closure_of_strandStep (.trans _ _ _ hzx (strandStep_of_mem_closure hy))⟩

/-- Every point lies on a circle without marks or on a strand from a mark. -/
theorem exists_liesOn (B : Finset (Fin D.numCrossings)) (p : MarkedPoint D.toUnorientedDiagram) :
    ∃ a, LiesOn D B p a := by
  rcases p with x | i
  · by_cases h : ∀ y ∈ closureUnder D.edge (markStop D B) x, ¬IsDisorientedAt D B y.1
    · exact ⟨.inl (.inl ⟨_, Finset.mem_filter.2
        ⟨Finset.mem_image_of_mem _ (Finset.mem_univ x), h⟩⟩),
        x, mem_closure_of_strandStep (.refl x), rfl⟩
    · push Not at h
      obtain ⟨y, hy, hd⟩ := h
      obtain ⟨m, rfl⟩ := exists_markSlot hd
      exact ⟨.inr m, x,
        mem_closure_of_strandStep (.symm _ _ (strandStep_of_mem_closure hy)), rfl⟩
  · exact ⟨.inl (.inr i), rfl⟩

/-- Every circle and every side of a mark carries a point. -/
theorem exists_point (a : (disorientedSmoothing D B).Circle ⊕ StateMark D B × Bool) :
    ∃ p, LiesOn D B p a := by
  rcases a with (⟨S, hS⟩ | i) | y
  · obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hS).1
    exact ⟨.inl z, z, mem_closure_of_strandStep (.refl z), rfl⟩
  · exact ⟨.inr i, rfl⟩
  · exact ⟨_, liesOn_markSlot y⟩

/-- Joined points lie on the same cell, or on the two ends of one strand. -/
theorem eq_or_interval_of_cutSetoid {p p' : MarkedPoint D.toUnorientedDiagram}
    {a a' : (disorientedSmoothing D B).Circle ⊕ StateMark D B × Bool}
    (hp : cutSetoid D (IsDisorientedAt D B) p p') (ha : LiesOn D B p a) (ha' : LiesOn D B p' a') :
    a = a' ∨ ∃ y, a = .inr y ∧ a' = .inr (stateInterval y) := by
  rcases strandStep_of_cutSetoid hp with rfl | ⟨x, x', rfl, rfl, hxx⟩
  · rcases p with x | i
    · exact key ha ha' (.refl x)
    · rcases a with (⟨S, hS⟩ | j) | y <;> simp [LiesOn] at ha
      subst ha
      rcases a' with (⟨S', hS'⟩ | j') | y <;> simp [LiesOn] at ha'
      subst ha'
      exact .inl rfl
  · exact key ha ha' hxx
where
  key {x x' : Fin D.numCrossings × Fin 4}
      {a a' : (disorientedSmoothing D B).Circle ⊕ StateMark D B × Bool}
      (ha : LiesOn D B (.inl x) a) (ha' : LiesOn D B (.inl x') a')
      (hxx : EqvGen (StrandStep D B) x x') :
      a = a' ∨ ∃ y, a = .inr y ∧ a' = .inr (stateInterval y) := by
    have circ : ∀ {S : Finset (Fin D.numCrossings × Fin 4)}, S ∈ unmarkedCircles D B → ∀ {z},
        z ∈ S → ∀ {w}, EqvGen (StrandStep D B) z w → w ∈ S := fun hS z hz w hzw =>
      (eq_closure_of_mem_unmarkedCircle hS hz).1 ▸ mem_closure_of_strandStep hzw
    rcases a with (⟨S, hS⟩ | j) | y
    · obtain ⟨_, hz, e⟩ := ha
      cases e
      have hx' := circ hS hz hxx
      rcases a' with (⟨S', hS'⟩ | j') | y'
      · obtain ⟨_, hz', e⟩ := ha'
        cases e
        exact .inl (congrArg Sum.inl (congrArg Sum.inl (Subtype.ext
          ((eq_closure_of_mem_unmarkedCircle hS hx').1.trans
            (eq_closure_of_mem_unmarkedCircle hS' hz').1.symm))))
      · exact absurd ha' Sum.inl_ne_inr
      · obtain ⟨_, hw, e⟩ := ha'
        cases e
        exact absurd y'.1.1.2 ((eq_closure_of_mem_unmarkedCircle hS
          (circ hS hx' (.symm _ _ (strandStep_of_mem_closure hw)))).2)
    · exact absurd ha Sum.inl_ne_inr
    · obtain ⟨_, hz, e⟩ := ha
      cases e
      have hy := (strandStep_of_mem_closure hz).trans _ _ _ hxx
      rcases a' with (⟨S', hS'⟩ | j') | y'
      · obtain ⟨_, hz', e⟩ := ha'
        cases e
        exact absurd y.1.1.2 ((eq_closure_of_mem_unmarkedCircle hS'
          (circ hS' hz' (.symm _ _ hy))).2)
      · exact absurd ha' Sum.inl_ne_inr
      · obtain ⟨_, hw, e⟩ := ha'
        cases e
        have hyy := EqvGen.trans _ _ _ hy (EqvGen.symm _ _ (strandStep_of_mem_closure hw))
        by_cases hne : markSlot D B y'.1 y'.2 = markSlot D B y.1 y.2
        · exact .inl (congrArg Sum.inr (markSlot_injective hne).symm)
        · exact .inr ⟨y, rfl, congrArg Sum.inr
            ((existsUnique_stateInterval y).unique ⟨hne, hyy⟩ (stateInterval_spec y))⟩

end Canon.ClarkMorrisonWalker
