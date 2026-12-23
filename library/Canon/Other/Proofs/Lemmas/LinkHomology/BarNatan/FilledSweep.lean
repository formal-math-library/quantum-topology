import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.FilledCircles
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.NestedFilling
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.SweepDegree

/-!
# The surfaces between states of a filled arc diagram

The surface between two states of a filled arc diagram is the arc diagram applied to the surfaces
between the states of the pieces, up to naming the circles: both are read on the free circles and
the classes of places and marked points at the two states.
-/

namespace Canon.BarNatan

open ComponentData

/-- Gluing pieces that carry one label each collects them label by label. -/
theorem eq_singleton_of_mem_amalgamate {N : Type} [DecidableEq N] {X : Multiset (ComponentData N)}
    (hX : ∀ p ∈ X, ∃ n, p.boundary = {n}) {Q : ComponentData N} (hQ : Q ∈ amalgamate X) :
    ∃ n, Q.boundary = {n} ∧
      Q.degree = ((X.filter fun p => n ∈ p.boundary).map ComponentData.degree).sum ∧
      Q.dots = ((X.filter fun p => n ∈ p.boundary).map ComponentData.dots).sum := by
  have hne : ∀ p ∈ X, p.boundary.Nonempty := fun p hp => by
    obtain ⟨n, hn⟩ := hX p hp
    exact hn ▸ Finset.singleton_nonempty n
  obtain ⟨n, hn⟩ := nonempty_of_mem_amalgamate hne hQ
  have hb : Q.boundary = {n} := Finset.eq_singleton_iff_unique_mem.2 ⟨hn, fun m hm =>
    label_eq_of_mem_amalgamate (fun x : N => x) (fun p hp a ha a' ha' => by
      obtain ⟨m, hm⟩ := hX p hp
      rw [hm, Finset.mem_singleton] at ha ha'
      rw [ha, ha']) hQ hm hn⟩
  have hsum := eq_sum_filter_meets hne hQ
  have hf : (X.filter fun p => Meets p Q) = X.filter fun p => n ∈ p.boundary :=
    Multiset.filter_congr fun p _ => by simp [meets_iff, hb]
  rw [hf] at hsum
  exact ⟨n, hb, by rw [hsum, Cobordism.degree_sum], by rw [hsum, Cobordism.dots_sum]⟩

end Canon.BarNatan

namespace Canon.ArcCode

open BarNatan UnorientedVirtualTangleDiagram Sum Relation

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ} (D : ArcCode k l)
  (C : ∀ i, UnorientedVirtualTangleDiagram (k i)) (B B' : ∀ i, Finset (Fin (C i).numCrossings))
  (hC : ∀ i, (C i).IsPlanar) (hF : (D.fill C).IsPlanar)

/-- The labels of the surface between two states: the free circles and the classes of points. -/
abbrev SweepLabel : Type :=
  D.FillFree C ⊕ Quotient (D.fillClasses C [B, B'])

noncomputable local instance : DecidableEq (D.SweepLabel C B B') :=
  Classical.decEq _

noncomputable local instance : Fintype (D.SweepLabel C B B') :=
  Fintype.ofFinite _

/-- The label of a point. -/
def sweepLabel (z : FillPoint (l := l) C) : D.SweepLabel C B B' :=
  inr (Quotient.mk _ z)

theorem sweepLabel_eq_iff {z z' : FillPoint (l := l) C} :
    D.sweepLabel C B B' z = D.sweepLabel C B B' z' ↔ D.fillClasses C [B, B'] z z' :=
  ⟨fun h => Quotient.exact (inr_injective h), fun h => congrArg inr (Quotient.sound h)⟩

/-- The label of a place of the filled diagram. -/
def placeLabel (x : (D.fill C).Place) : D.SweepLabel C B B' :=
  D.sweepLabel C B B' (remainingIncl k ((D.fillPlace C).symm x))

theorem placeLabel_eq_iff {x y : (D.fill C).Place} :
    D.placeLabel C B B' x = D.placeLabel C B B' y ↔
      (D.fill C).sweepSetoid (D.joinedState C B) (D.joinedState C B') x y :=
  (D.sweepLabel_eq_iff C B B').trans (D.sweepSetoid_fill_iff C).symm

/-- The label of a circle of the lower state. -/
def lowerLabel : D.FillCircle C B → D.SweepLabel C B B' :=
  Sum.elim inl fun c =>
    inr (Quotient.map' id (fun _ _ h => D.fillClasses_mono C (by simp) h) c.1)

/-- The label of a circle of the upper state. -/
def upperLabel : D.FillCircle C B' → D.SweepLabel C B B' :=
  Sum.elim inl fun c =>
    inr (Quotient.map' id (fun _ _ h => D.fillClasses_mono C (by simp) h) c.1)

/-- The label of a free circle of the filled diagram. -/
noncomputable def freeLabel (j : Fin (D.fill C).numFreeCircles) : D.SweepLabel C B B' :=
  Sum.elim inl (fun S => D.sweepLabel C B B' S.point) (D.fillFreeEquiv C j)

/-- The labels of the surface between two states of the filled diagram. -/
noncomputable def joinedLabel :
    Atom (stateSmoothing hF (D.joinedState C B)) (stateSmoothing hF (D.joinedState C B')) →
      D.SweepLabel C B B' :=
  Sum.elim (fun c => D.lowerLabel C B B' (D.joinedCircleEquiv C B hF c))
    (Sum.elim (fun c => D.upperLabel C B B' (D.joinedCircleEquiv C B' hF c))
      fun o => D.sweepLabel C B B' (inr (inr o)))

/-- The labels of the filling with the surfaces between the states of the pieces. -/
noncomputable def pieceLabel :
    D.FillLabel (stateFamily C hC B) (stateFamily C hC B') → D.SweepLabel C B B' :=
  Sum.elim
    (Sum.elim (fun c => D.lowerLabel C B B' (D.pieceCircleEquiv C B hC c))
      (Sum.elim (fun c => D.upperLabel C B B' (D.pieceCircleEquiv C B' hC c))
        fun o => D.sweepLabel C B B' (inr (inr o))))
    fun x => D.sweepLabel C B B' (inr (inl x))

variable {B B'}

theorem joinedLabel_free_left (j : Fin (D.fill C).numFreeCircles) :
    D.joinedLabel C B B' hF (inl (inr j)) = D.freeLabel C B B' j := by
  show D.lowerLabel C B B' (((Equiv.refl _).sumCongr (D.joinedLoopEquiv C B))
    (Sum.elim inl (inr ∘ inr) (D.fillFreeEquiv C j))) = _
  unfold freeLabel
  rcases D.fillFreeEquiv C j with a | S <;> rfl

theorem joinedLabel_free_right (j : Fin (D.fill C).numFreeCircles) :
    D.joinedLabel C B B' hF (inr (inl (inr j))) = D.freeLabel C B B' j := by
  show D.upperLabel C B B' (((Equiv.refl _).sumCongr (D.joinedLoopEquiv C B'))
    (Sum.elim inl (inr ∘ inr) (D.fillFreeEquiv C j))) = _
  unfold freeLabel
  rcases D.fillFreeEquiv C j with a | S <;> rfl

theorem freeLabel_injective : Function.Injective (D.freeLabel C B B') := by
  intro i j h
  refine (D.fillFreeEquiv C).injective ?_
  unfold freeLabel at h
  generalize D.fillFreeEquiv C i = u, D.fillFreeEquiv C j = v at h ⊢
  rcases u with a | S <;> rcases v with a' | S'
  · exact congrArg inl (inl_injective h)
  · exact absurd h inl_ne_inr
  · exact absurd h inr_ne_inl
  · exact congrArg inr (EdgeLoop.eq_of_fillClasses ((D.sweepLabel_eq_iff C B B').1 h))

theorem placeLabel_ne_freeLabel (x : (D.fill C).Place) (j : Fin (D.fill C).numFreeCircles) :
    D.placeLabel C B B' x ≠ D.freeLabel C B B' j := by
  unfold freeLabel
  rcases D.fillFreeEquiv C j with a | S
  · exact inr_ne_inl
  · exact fun h => S.not_fillClasses _ (.symm _ _ ((D.sweepLabel_eq_iff C B B').1 h))

/-- Each atom carries the piece and the label of a place, or of a free circle. -/
theorem joinedLabel_cases
    (a : Atom (stateSmoothing hF (D.joinedState C B)) (stateSmoothing hF (D.joinedState C B'))) :
    (∃ x, atomPiece hF _ _ a =
        inl ((D.fill C).sweepClass (D.joinedState C B) (D.joinedState C B') {x}) ∧
      D.joinedLabel C B B' hF a = D.placeLabel C B B' x) ∨
    ∃ j, atomPiece hF _ _ a = inr j ∧ D.joinedLabel C B B' hF a = D.freeLabel C B B' j := by
  rcases a with (K | j) | (K | j) | o
  · refine .inl ⟨circlePoint K, ?_, rfl⟩
    rw [atomPiece_source, inl.injEq, sweepClass_eq_singleton_iff (.inl rfl) K.2]
    exact fun y hy => (le_sup_left : (D.fill C).stateSetoid _ ≤ _)
      ((stateSetoid_circlePoint_iff K).2 hy)
  · exact .inr ⟨j, rfl, D.joinedLabel_free_left C hF j⟩
  · refine .inl ⟨circlePoint K, ?_, rfl⟩
    rw [atomPiece_target, inl.injEq, sweepClass_eq_singleton_iff (.inr rfl) K.2]
    exact fun y hy => (le_sup_right : (D.fill C).stateSetoid _ ≤ _)
      ((stateSetoid_circlePoint_iff K).2 hy)
  · exact .inr ⟨j, rfl, D.joinedLabel_free_right C hF j⟩
  · exact .inl ⟨inr o, rfl, rfl⟩

theorem joinedLabel_eq_iff
    (a a' : Atom (stateSmoothing hF (D.joinedState C B)) (stateSmoothing hF (D.joinedState C B'))) :
    D.joinedLabel C B B' hF a = D.joinedLabel C B B' hF a' ↔
      atomPiece hF _ _ a = atomPiece hF _ _ a' := by
  rcases D.joinedLabel_cases C hF a with ⟨x, hp, hl⟩ | ⟨j, hp, hl⟩ <;>
    rcases D.joinedLabel_cases C hF a' with ⟨x', hp', hl'⟩ | ⟨j', hp', hl'⟩ <;>
    rw [hp, hp', hl, hl']
  · rw [placeLabel_eq_iff, inl.injEq, sweepClass_singleton_eq_iff]
  · exact iff_of_false (D.placeLabel_ne_freeLabel C x j') inl_ne_inr
  · exact iff_of_false (D.placeLabel_ne_freeLabel C x' j).symm inr_ne_inl
  · rw [(D.freeLabel_injective C).eq_iff, inr.injEq]

theorem joinedLabel_slotAtom (i : Fin d) (c : Fin (C i).numCrossings) :
    D.joinedLabel C B B' hF (slotAtom hF _ _ (D.fillCrossing C ⟨i, c⟩)) =
      D.sweepLabel C B B' (inl ⟨i, inl (c, 0)⟩) := by
  have h := atomPiece_slotAtom (D := D.fill C) (B := D.joinedState C B)
    (B' := D.joinedState C B') hF
    (D.fillCrossing C ⟨i, c⟩)
  rcases D.joinedLabel_cases C hF (slotAtom hF _ _ (D.fillCrossing C ⟨i, c⟩)) with
    ⟨x, hp, hl⟩ | ⟨j, hp, -⟩
  · rw [h, inl.injEq, sweepClass_singleton_eq_iff, ← placeLabel_eq_iff] at hp
    rw [hl, ← hp]
    show D.sweepLabel C B B' (remainingIncl k
      ((D.fillPlace C).symm (D.fillPlace C (inl ⟨i, c, 0⟩)))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  · exact absurd (h.symm.trans hp) inl_ne_inr

theorem joinedLabel_atomMap
    (a : Atom (D.fillSmoothing (stateFamily C hC B)) (D.fillSmoothing (stateFamily C hC B'))) :
    D.joinedLabel C B B' hF (atomMap (D.stateCircleEquiv C B hC hF)
      (D.stateCircleEquiv C B' hC hF) id a) = D.pieceLabel C B B' hC (inl a) := by
  rcases a with c | c | o
  · exact congrArg (D.lowerLabel C B B') ((D.joinedCircleEquiv C B hF).apply_symm_apply _)
  · exact congrArg (D.upperLabel C B B') ((D.joinedCircleEquiv C B' hF).apply_symm_apply _)
  · rfl

theorem fillClasses_of_sweepSetoid {i : Fin d} {w w' : (C i).Place}
    (h : (C i).sweepSetoid (B i) (B' i) w w') :
    D.fillClasses C [B, B'] (inl ⟨i, w⟩) (inl ⟨i, w'⟩) :=
  (sup_le (fun _ _ h => D.fillClasses_inl C (Bs := [B, B']) (by simp) h)
    fun _ _ h => D.fillClasses_inl C (Bs := [B, B']) (by simp) h :
    (C i).sweepSetoid (B i) (B' i) ≤
      Setoid.comap (fun w => (inl ⟨i, w⟩ : FillPoint (l := l) C)) (D.fillClasses C [B, B'])) h

/-- Each atom in a hole carries the piece and the label of a place, or of a free circle. -/
theorem pieceLabel_cases (i : Fin d)
    (a : Atom (stateFamily C hC B i) (stateFamily C hC B' i)) :
    (∃ w, atomPiece (hC i) _ _ a = inl ((C i).sweepClass (B i) (B' i) {w}) ∧
      D.pieceLabel C B B' hC (D.holeLabel _ _ i a) = D.sweepLabel C B B' (inl ⟨i, w⟩)) ∨
    ∃ j, atomPiece (hC i) _ _ a = inr j ∧
      D.pieceLabel C B B' hC (D.holeLabel _ _ i a) = inl (inr ⟨i, j⟩) := by
  rcases a with (K | j) | (K | j) | o
  · refine .inl ⟨circlePoint K, ?_, rfl⟩
    rw [atomPiece_source, inl.injEq, sweepClass_eq_singleton_iff (.inl rfl) K.2]
    exact fun y hy => (le_sup_left : (C i).stateSetoid _ ≤ _)
      ((stateSetoid_circlePoint_iff K).2 hy)
  · exact .inr ⟨j, rfl, rfl⟩
  · refine .inl ⟨circlePoint K, ?_, rfl⟩
    rw [atomPiece_target, inl.injEq, sweepClass_eq_singleton_iff (.inr rfl) K.2]
    exact fun y hy => (le_sup_right : (C i).stateSetoid _ ≤ _)
      ((stateSetoid_circlePoint_iff K).2 hy)
  · exact .inr ⟨j, rfl, rfl⟩
  · exact .inl ⟨inr o, rfl, (D.sweepLabel_eq_iff C B B').2 (.rel _ _ (.inl (.inr rfl)))⟩

theorem pieceLabel_const {i : Fin d} {a a' : Atom (stateFamily C hC B i) (stateFamily C hC B' i)}
    (h : atomPiece (hC i) _ _ a = atomPiece (hC i) _ _ a') :
    D.pieceLabel C B B' hC (D.holeLabel _ _ i a) =
      D.pieceLabel C B B' hC (D.holeLabel _ _ i a') := by
  rcases D.pieceLabel_cases C hC i a with ⟨w, hp, hl⟩ | ⟨j, hp, hl⟩ <;>
    rcases D.pieceLabel_cases C hC i a' with ⟨w', hp', hl'⟩ | ⟨j', hp', hl'⟩ <;>
    rw [hp, hp'] at h <;> rw [hl, hl']
  · exact (D.sweepLabel_eq_iff C B B').2
      (D.fillClasses_of_sweepSetoid C (sweepClass_singleton_eq_iff.1 (inl_injective h)))
  · exact absurd h inl_ne_inr
  · exact absurd h inr_ne_inl
  · rw [inr_injective h]

theorem pieceLabel_stateAtom {i : Fin d} (w : (C i).Place) :
    D.pieceLabel C B B' hC (D.holeLabel _ _ i (Sum.map id inr (stateAtom (hC i) (B i) w))) =
      D.sweepLabel C B B' (inl ⟨i, w⟩) := by
  have h := atomPiece_stateAtom_source (B := B i) (B' := B' i) (hC i) w
  rcases D.pieceLabel_cases C hC i (Sum.map id inr (stateAtom (hC i) (B i) w)) with
    ⟨w', hp, hl⟩ | ⟨j, hp, -⟩
  · rw [h, inl.injEq, sweepClass_singleton_eq_iff] at hp
    exact hl.trans ((D.sweepLabel_eq_iff C B B').2
      (.symm _ _ (D.fillClasses_of_sweepSetoid C hp)))
  · exact absurd (h.symm.trans hp) inl_ne_inr

variable (B B')

/-- The anchors among the labels of the filling: a label for each point and each free circle. -/
noncomputable def sweepAnchor :
    FillPoint (l := l) C ⊕ D.FillFree C →
      D.FillLabel (stateFamily C hC B) (stateFamily C hC B') :=
  Sum.elim
    (Sum.elim (fun z => D.holeLabel _ _ z.1 (Sum.map id inr (stateAtom (hC z.1) (B z.1) z.2)))
      (D.pointLabel _ _))
    (Sum.elim (fun c => inl (inl (inr (inr c)))) fun c => inl (inl (inl ⟨c.1, inr c.2⟩)))

theorem pieceLabel_anchor (v : FillPoint (l := l) C ⊕ D.FillFree C) :
    D.pieceLabel C B B' hC (D.sweepAnchor C B B' hC v) =
      Sum.elim (D.sweepLabel C B B') inl v := by
  rcases v with (⟨i, w⟩ | (x | o)) | (c | c)
  · exact D.pieceLabel_stateAtom C hC w
  all_goals rfl

theorem pieceLabel_surjective : Function.Surjective (D.pieceLabel C B B' hC) := by
  rintro (c | q)
  · exact ⟨_, D.pieceLabel_anchor C B B' hC (inr c)⟩
  · obtain ⟨z, rfl⟩ := Quotient.exists_rep q
    exact ⟨_, D.pieceLabel_anchor C B B' hC (inl z)⟩

theorem pieceLabel_joiningPieces :
    ∀ z ∈ D.joiningPieces (stateFamily C hC B) (stateFamily C hC B'), ∀ a ∈ z.boundary,
      ∀ b ∈ z.boundary, D.pieceLabel C B B' hC a = D.pieceLabel C B B' hC b := by
  intro z hz
  suffices ∃ n, ∀ a ∈ z.boundary, D.pieceLabel C B B' hC a = n from
    fun a ha b hb => this.elim fun n hn => (hn a ha).trans (hn b hb).symm
  have hpt : ∀ x, D.pieceLabel C B B' hC (D.pointLabel _ _ x) = D.sweepLabel C B B' (inr x) := by
    rintro (x | o) <;> rfl
  rcases D.mem_joiningPieces.1 hz with ⟨x, rfl⟩ | ⟨c, rfl⟩ | ⟨L, rfl⟩ | ⟨L, rfl⟩
  · refine ⟨D.sweepLabel C B B' (inr x), fun a ha => ?_⟩
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 ha
    rw [hpt]
    rcases Finset.mem_insert.1 hy with rfl | hy
    · rfl
    · obtain rfl := Finset.mem_singleton.1 hy
      exact (D.sweepLabel_eq_iff C B B').2 (.symm _ _ (.rel _ _ (.inl (.inl rfl))))
  · refine ⟨inl (inl c), fun a ha => ?_⟩
    rcases Finset.mem_insert.1 ha with rfl | ha
    · rfl
    · obtain rfl := Finset.mem_singleton.1 ha
      rfl
  all_goals
    refine ⟨D.sweepLabel C B B' (inr (loopPoint L)), fun a ha => ?_⟩
    rcases Finset.mem_insert.1 ha with rfl | ha
    · rfl
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 ha
      rw [hpt]
      exact (D.sweepLabel_eq_iff C B B').2 (.symm _ _
        (D.fillClasses_mono C (by simp) (D.fillClasses_inr C hC _ (eqvGen_loopPoint hy))))

variable {B B'} (f : ∀ i, Cobordism (stateFamily C hC B i) (stateFamily C hC B' i))
  (hf : ∀ i, (f i).components = sweepComponents (hC i) (B i) (B' i))

include hf in
/-- Two atoms of one piece in a hole are glued. -/
theorem glued_of_atomPiece_eq {i : Fin d}
    {a a' : Atom (stateFamily C hC B i) (stateFamily C hC B' i)}
    (h : atomPiece (hC i) _ _ a = atomPiece (hC i) _ _ a') :
    ∃ p ∈ D.gluingPieces f,
      D.holeLabel _ _ i a ∈ p.boundary ∧ D.holeLabel _ _ i a' ∈ p.boundary := by
  obtain ⟨q, hq, ha, ha'⟩ := exists_component_of_piece_eq (hC i) h
  refine ⟨_, Multiset.mem_add.2 (.inl (Multiset.mem_bind.2
    ⟨i, Finset.mem_univ i, Multiset.mem_map_of_mem _ ((hf i).symm ▸ hq :)⟩)),
    Finset.mem_image_of_mem _ ha, Finset.mem_image_of_mem _ ha'⟩

include hf in
theorem exists_sweepAnchor (a : D.FillLabel (stateFamily C hC B) (stateFamily C hC B')) :
    ∃ v, ∃ p ∈ D.gluingPieces f, a ∈ p.boundary ∧ D.sweepAnchor C B B' hC v ∈ p.boundary ∧
      D.pieceLabel C B B' hC a = D.pieceLabel C B B' hC (D.sweepAnchor C B B' hC v) := by
  have hole : ∀ i (b : Atom (stateFamily C hC B i) (stateFamily C hC B' i)),
      ∃ v, ∃ p ∈ D.gluingPieces f, D.holeLabel _ _ i b ∈ p.boundary ∧
        D.sweepAnchor C B B' hC v ∈ p.boundary ∧ D.pieceLabel C B B' hC (D.holeLabel _ _ i b) =
          D.pieceLabel C B B' hC (D.sweepAnchor C B B' hC v) := by
    intro i b
    rcases D.pieceLabel_cases C hC i b with ⟨w, hp, -⟩ | ⟨j, hp, -⟩
    · have h := hp.trans (atomPiece_stateAtom_source (B := B i) (B' := B' i) (hC i) w).symm
      obtain ⟨p, hmem, h₁, h₂⟩ := D.glued_of_atomPiece_eq C hC f hf h
      exact ⟨inl (inl ⟨i, w⟩), p, hmem, h₁, h₂, D.pieceLabel_const C hC h⟩
    · have h : atomPiece (hC i) _ _ b = atomPiece (hC i) (B i) (B' i) (inl (inr j)) := hp
      obtain ⟨p, hmem, h₁, h₂⟩ := D.glued_of_atomPiece_eq C hC f hf h
      exact ⟨inr (inr ⟨i, j⟩), p, hmem, h₁, h₂, D.pieceLabel_const C hC h⟩
  rcases a with ((⟨i, c⟩ | L | c) | (⟨i, c⟩ | L | c) | o) | x
  · exact hole i (inl c)
  · exact ⟨inl (inr (loopPoint L)), _, Multiset.mem_add.2 (.inr
      (D.mem_joiningPieces.2 (.inr (.inr (.inl ⟨L, rfl⟩))))), Finset.mem_insert_self _ _,
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (loopPoint_mem L)),
      (D.pieceLabel_anchor C B B' hC (inl (inr (loopPoint L)))).symm⟩
  · exact ⟨inr (inl c), _, Multiset.mem_add.2 (.inr (D.mem_joiningPieces.2 (.inr (.inl ⟨c, rfl⟩)))),
      Finset.mem_insert_self _ _, Finset.mem_insert_self _ _, rfl⟩
  · exact hole i (inr (inl c))
  · exact ⟨inl (inr (loopPoint L)), _, Multiset.mem_add.2 (.inr
      (D.mem_joiningPieces.2 (.inr (.inr (.inr ⟨L, rfl⟩))))), Finset.mem_insert_self _ _,
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (loopPoint_mem L)),
      (D.pieceLabel_anchor C B B' hC (inl (inr (loopPoint L)))).symm⟩
  · exact ⟨inr (inl c), _, Multiset.mem_add.2 (.inr (D.mem_joiningPieces.2 (.inr (.inl ⟨c, rfl⟩)))),
      Finset.mem_insert_of_mem (Finset.mem_singleton_self _), Finset.mem_insert_self _ _, rfl⟩
  · obtain ⟨p, hp, h, -⟩ := D.exists_piece_of_point f (inr o)
    exact ⟨inl (inr (inr o)), p, hp, h, h, rfl⟩
  · obtain ⟨p, hp, h, -⟩ := D.exists_piece_of_point f (inl x)
    exact ⟨inl (inr (inl x)), p, hp, h, h, rfl⟩

include hf in
theorem sweepAnchor_glued {z z' : FillPoint (l := l) C} (h : D.fillClasses C [B, B'] z z') :
    GluedTogether (D.gluingPieces f) (D.sweepAnchor C B B' hC (inl z))
      (D.sweepAnchor C B B' hC (inl z')) := by
  have hin : ∀ {i} {w w' : (C i).Place}, (C i).sweepSetoid (B i) (B' i) w w' →
      GluedTogether (D.gluingPieces f) (D.sweepAnchor C B B' hC (inl (inl ⟨i, w⟩)))
        (D.sweepAnchor C B B' hC (inl (inl ⟨i, w'⟩))) := fun {i w w'} hw => by
    obtain ⟨p, hp, h₁, h₂⟩ := D.glued_of_atomPiece_eq C hC f hf
      (a := Sum.map id inr (stateAtom (hC i) (B i) w))
      (a' := Sum.map id inr (stateAtom (hC i) (B i) w')) (by
        rw [atomPiece_stateAtom_source, atomPiece_stateAtom_source,
          sweepClass_singleton_eq_iff.2 hw])
    exact .of_mem hp h₁ h₂
  induction h with
  | rel z z' h =>
    rcases h with (rfl | rfl) | ⟨σ, hσ, a, rfl, rfl⟩
    · rcases z with ⟨i, w⟩ | x
      · exact hin ((le_sup_left : (C i).stateSetoid _ ≤ _) (.rel _ _ (.inl rfl)))
      · obtain ⟨p, hp, h₁, h₂⟩ := D.exists_piece_of_point f x
        exact .of_mem hp h₁ h₂
    · rcases z with ⟨i, w | j⟩ | ⟨i, j⟩ | o
      · exact fun _ _ => Iff.rfl
      · obtain ⟨p, hp, h₁, h₂⟩ := D.glued_of_atomPiece_eq C hC f hf
          (a := Sum.map id inr (stateAtom (hC i) (B i) (inr j))) (a' := inr (inr j)) (by
            rw [atomPiece_stateAtom_source, atomPiece_end])
        exact .of_mem hp h₁ h₂
      · obtain ⟨p, hp, h₁, h₂⟩ := D.glued_of_atomPiece_eq C hC f hf
          (a := inr (inr j)) (a' := Sum.map id inr (stateAtom (hC i) (B i) (inr j))) (by
            rw [atomPiece_stateAtom_source, atomPiece_end])
        exact .of_mem hp h₁ h₂
      · exact fun _ _ => Iff.rfl
    · obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.1 hσ
      rcases a with ⟨i, x⟩ | o
      · refine hin (i := i) (w := inl x) (w' := inl ((C i).slotPartner (B₀ i) x)) ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hB₀
        rcases hB₀ with rfl | rfl
        · exact (le_sup_left : (C i).stateSetoid _ ≤ _) (.rel _ _ (.inr rfl))
        · exact (le_sup_right : (C i).stateSetoid _ ≤ _) (.rel _ _ (.inr rfl))
      · exact fun _ _ => Iff.rfl
  | refl => exact fun _ _ => Iff.rfl
  | symm _ _ _ ih => exact fun Q hQ => (ih Q hQ).symm
  | trans _ _ _ _ _ ih ih' => exact fun Q hQ => (ih Q hQ).trans (ih' Q hQ)

include hf in
theorem pieceLabel_glued (a b : D.FillLabel (stateFamily C hC B) (stateFamily C hC B'))
    (h : D.pieceLabel C B B' hC a = D.pieceLabel C B B' hC b) :
    GluedTogether (D.gluingPieces f) a b := by
  refine gluedTogether_of_anchor _ _ (D.exists_sweepAnchor C hC f hf) (fun v w h => ?_) a b h
  rw [pieceLabel_anchor, pieceLabel_anchor] at h
  rcases v with z | c <;> rcases w with z' | c'
  · exact D.sweepAnchor_glued C hC f hf ((D.sweepLabel_eq_iff C B B').1 h)
  · exact absurd h inr_ne_inl
  · exact absurd h inl_ne_inr
  · cases inl_injective h
    exact fun _ _ => Iff.rfl

/-- The changed crossings of a filled diagram are those of the pieces. -/
theorem joinedState_sdiff :
    D.joinedState C B' \ D.joinedState C B =
      (Finset.univ.sigma fun i => B' i \ B i).map (D.fillCrossing C).toEmbedding := by
  rw [joinedState, joinedState, ← Finset.map_sdiff]
  congr 1
  ext ⟨i, c⟩
  simp

include hf in
/-- The degree at a label is minus the number of changed crossings with that label. -/
theorem sum_degree_holePieces (n : D.SweepLabel C B B') :
    ((((D.holePieces (stateFamily C hC B) (stateFamily C hC B') fun i => (f i).components).map
        (ComponentData.map (D.pieceLabel C B B' hC))).filter
          fun p => n ∈ p.boundary).map ComponentData.degree).sum =
      -(({c ∈ D.joinedState C B' \ D.joinedState C B |
        D.joinedLabel C B B' hF (slotAtom hF _ _ c) = n}).card : ℤ) := by
  rw [holePieces, Multiset.map_bind, Multiset.filter_bind, Multiset.map_bind, Multiset.sum_bind,
    Finset.sum_map_val, joinedState_sdiff, Finset.card_filter, Finset.sum_map, Finset.sum_sigma,
    Nat.cast_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Multiset.map_map, Multiset.filter_map, Equiv.coe_toEmbedding, joinedLabel_slotAtom]
  rw [hf i, ← Finset.card_filter]
  refine Eq.trans ?_ ((sum_degree_filter_label (hC i)
    (fun a => D.pieceLabel C B B' hC (D.holeLabel _ _ i a)) (fun p hp a ha a' ha' =>
      D.pieceLabel_const C hC ((atomPiece_eq_of_mem (hC i) hp ha').1 ha)) n).trans ?_)
  · refine congrArg Multiset.sum (Multiset.map_congr
      (Multiset.filter_congr fun p _ => ?_) fun p _ => rfl)
    simp [Finset.image_image, Function.comp_def]
  · refine congrArg (fun m : ℕ => -(m : ℤ)) (congrArg Finset.card
      (Finset.filter_congr fun c _ => ?_))
    rw [slotAtom, pieceLabel_stateAtom]

include hf in
/-- The surface between two states of a filled diagram is the diagram applied to the surfaces
between the states of the pieces. -/
theorem sweepComponents_fill :
    sweepComponents hF (D.joinedState C B) (D.joinedState C B') =
      (D.fillCobordism f).components.map (ComponentData.map
        (atomMap (S := stateSmoothing hF (D.joinedState C B))
          (T := stateSmoothing hF (D.joinedState C B'))
          (D.stateCircleEquiv C B hC hF) (D.stateCircleEquiv C B' hC hF) id)) := by
  classical
  set m : Atom (D.fillSmoothing (stateFamily C hC B)) (D.fillSmoothing (stateFamily C hC B')) →
      Atom (stateSmoothing hF (D.joinedState C B)) (stateSmoothing hF (D.joinedState C B')) :=
    atomMap (D.stateCircleEquiv C B hC hF) (D.stateCircleEquiv C B' hC hF) id with hm
  have hmb : Function.Bijective m :=
    ((D.stateCircleEquiv C B hC hF).sumCongr
      ((D.stateCircleEquiv C B' hC hF).sumCongr (Equiv.refl _))).bijective
  rw [fillCobordism_components, D.fillComponents_eq_map_comap f (D.pieceLabel C B B' hC)
    (D.pieceLabel_surjective C B B' hC) (D.pieceLabel_joiningPieces C B B' hC)
    (D.pieceLabel_glued C hC f hf), Multiset.map_map]
  set X := pointPieces (D.SweepLabel C B B') +
    (D.holePieces (stateFamily C hC B) (stateFamily C hC B') fun i => (f i).components).map
      (ComponentData.map (D.pieceLabel C B B' hC)) with hX
  have hsingle : ∀ p ∈ X, ∃ n, p.boundary = {n} := by
    intro p hp
    rcases Multiset.mem_add.1 hp with hp | hp
    · obtain ⟨n, -, rfl⟩ := Multiset.mem_map.1 hp
      exact ⟨n, rfl⟩
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hp
    obtain ⟨i, -, hr⟩ := Multiset.mem_bind.1 hr
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hr
    replace hq : q ∈ sweepComponents (hC i) (B i) (B' i) := hf i ▸ hq
    obtain ⟨a, ha⟩ := nonempty_of_mem_sweepComponents (hC i) hq
    refine ⟨D.pieceLabel C B B' hC (D.holeLabel _ _ i a), ?_⟩
    refine Finset.eq_singleton_iff_unique_mem.2
      ⟨Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ ha), fun n hn => ?_⟩
    obtain ⟨_, hb, rfl⟩ := Finset.mem_image.1 hn
    obtain ⟨b, hbq, rfl⟩ := Finset.mem_image.1 hb
    exact D.pieceLabel_const C hC ((atomPiece_eq_of_mem (hC i) hq ha).1 hbq)
  have hdots : ∀ p ∈ X, p.dots = 0 := by
    intro p hp
    rcases Multiset.mem_add.1 hp with hp | hp
    · obtain ⟨n, -, rfl⟩ := Multiset.mem_map.1 hp
      rfl
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hp
    obtain ⟨i, -, hr⟩ := Multiset.mem_bind.1 hr
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hr
    replace hq : q ∈ sweepComponents (hC i) (B i) (B' i) := hf i ▸ hq
    obtain ⟨a, rfl⟩ := (mem_sweepComponents (hC i)).1 hq
    rfl
  have hsurj : ∀ n, ∃ a, D.joinedLabel C B B' hF a = n := by
    rintro (c | q)
    · refine ⟨inl (inr ((D.fillFreeEquiv C).symm (inl c))), ?_⟩
      rw [joinedLabel_free_left, freeLabel, Equiv.apply_symm_apply]
      rfl
    obtain ⟨z, rfl⟩ := Quotient.exists_rep q
    rcases D.exists_place_or_edgeLoop C [B, B'] z with ⟨x, hx⟩ | ⟨S, hS⟩
    · have h := atomPiece_stateAtom_source (B := D.joinedState C B) (B' := D.joinedState C B') hF x
      rcases D.joinedLabel_cases C hF (Sum.map id inr (stateAtom hF (D.joinedState C B) x)) with
        ⟨x', hp, hl⟩ | ⟨j, hp, -⟩
      · rw [h, inl.injEq, sweepClass_singleton_eq_iff, ← placeLabel_eq_iff] at hp
        exact ⟨_, hl.trans (hp.symm.trans ((D.sweepLabel_eq_iff C B B').2 hx))⟩
      · exact absurd (h.symm.trans hp) inl_ne_inr
    · refine ⟨inl (inr ((D.fillFreeEquiv C).symm (inr S))), ?_⟩
      rw [joinedLabel_free_left, freeLabel, Equiv.apply_symm_apply]
      exact (D.sweepLabel_eq_iff C B B').2 hS
  have hpiece : ∀ Q ∈ amalgamate X,
      ((Q.comap (D.pieceLabel C B B' hC ∘ inl)).map m).boundary.Nonempty ∧
        (Q.comap (D.pieceLabel C B B' hC ∘ inl)).map m ∈
          sweepComponents hF (D.joinedState C B) (D.joinedState C B') := by
    intro Q hQ
    obtain ⟨n, hb, hdeg, hdot⟩ := eq_singleton_of_mem_amalgamate hsingle hQ
    obtain ⟨a₀, ha₀⟩ := hsurj n
    have hmem : ∀ z, z ∈ ((Q.comap (D.pieceLabel C B B' hC ∘ inl)).map m).boundary ↔
        D.joinedLabel C B B' hF z = n := by
      intro z
      obtain ⟨z, rfl⟩ := hmb.2 z
      rw [ComponentData.map_boundary, hmb.1.mem_finset_image, ComponentData.mem_comap_boundary, hb,
        Finset.mem_singleton, hm, joinedLabel_atomMap]
      rfl
    refine ⟨⟨a₀, (hmem a₀).2 ha₀⟩, (mem_sweepComponents hF).2
      ⟨a₀, ComponentData.ext (Finset.ext fun z => ?_) ?_ ?_⟩⟩
    · rw [hmem, ← ha₀, joinedLabel_eq_iff]
      simp
    · rw [ComponentData.map_degree, ComponentData.comap_degree, hdeg, hX, Multiset.filter_add,
        Multiset.map_add, Multiset.sum_add, D.sum_degree_holePieces C hC hF f hf n,
        Multiset.sum_eq_zero (by
          intro x hx
          obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hx
          obtain ⟨n', -, rfl⟩ := Multiset.mem_map.1 (Multiset.mem_of_mem_filter hp)
          rfl), zero_add, card_changed_on_piece hF _ ⟨a₀, rfl⟩, neg_inj, Nat.cast_inj]
      refine congrArg Finset.card (Finset.filter_congr fun c _ => ?_)
      rw [← ha₀, joinedLabel_eq_iff, atomPiece_slotAtom]
    · rw [ComponentData.map_dots, ComponentData.comap_dots, hdot]
      refine Multiset.sum_eq_zero fun x hx => ?_
      obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hx
      exact hdots p (Multiset.mem_of_mem_filter hp)
  refine (eq_of_forall_mem (fun z => ?_) (fun z => countP_sweepComponents hF _ _ z) ?_
    (fun p => nonempty_of_mem_sweepComponents hF) ?_).symm
  · obtain ⟨z, rfl⟩ := hmb.2 z
    rw [← Multiset.map_map, ← D.fillComponents_eq_map_comap f (D.pieceLabel C B B' hC)
      (D.pieceLabel_surjective C B B' hC) (D.pieceLabel_joiningPieces C B B' hC)
      (D.pieceLabel_glued C hC f hf), ← fillCobordism_components]
    exact Cobordism.countP_map_atomMap (Equiv.injective _) (Equiv.injective _)
      Function.injective_id (D.fillCobordism f) z
  · intro p hp
    obtain ⟨Q, hQ, rfl⟩ := Multiset.mem_map.1 hp
    exact (hpiece Q hQ).1
  · intro p hp
    obtain ⟨Q, hQ, rfl⟩ := Multiset.mem_map.1 hp
    exact (hpiece Q hQ).2

end Canon.ArcCode
