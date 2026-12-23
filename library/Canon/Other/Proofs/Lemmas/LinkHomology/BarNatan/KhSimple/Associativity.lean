import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.Strips

/-!
# Attaching strips is associative

Attaching a strip and then another gives, as a composite code, what attaching their stack gives.
-/

namespace Canon.ArcCode

open Sum Relation

variable {m : ℕ}

section General

variable {d l : ℕ} {k : Fin d → ℕ} {d' : Fin d → ℕ} {k' : ∀ i, Fin (d' i) → ℕ}

/-- An arc inside a hole is one step of a path. -/
theorem glueSetoid_inner (D : ArcCode k l) (E : ∀ i, ArcCode (k' i) (k i)) {i : Fin d}
    {x y : (Σ j, Fin (k' i j)) ⊕ Fin (k i)} (h : (E i).arc x = y) :
    D.glueSetoid (fun i => (E i).arc) (inl ⟨i, x⟩) (inl ⟨i, y⟩) :=
  .rel _ _ (.inl (by subst h; rfl))

/-- An arc of the outer diagram is one step of a path. -/
theorem glueSetoid_outer (D : ArcCode k l) (E : ∀ i, ArcCode (k' i) (k i))
    {x y : Point k l} (h : D.arc x = y) :
    D.glueSetoid (fun i => (E i).arc) (inr x) (inr y) :=
  .rel _ _ (.inl (by subst h; rfl))

/-- A composite makes no new closed arcs if no inner diagram joins two points of its rim. -/
theorem loops_eq_empty_of_forall (D : ArcCode k l) (E : ∀ i, ArcCode (k' i) (k i))
    (h : ∀ i j, ∃ a, (E i).arc (inr j) = inl a) : D.loops (fun i => (E i).arc) = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun S hS => ?_
  simp only [loops, Finset.mem_filter, Finset.mem_image] at hS
  obtain ⟨⟨x, -, rfl⟩, hfree⟩ := hS
  have he := fun i => (E i).arc_arc
  suffices ∃ a, D.glueSetoid (fun i => (E i).arc) x (remainingIncl k a) from
    this.elim fun a ha => hfree a ((D.mem_glueClass_iff he).2 ha)
  have hrim : ∀ i j, ∃ a, D.glueSetoid (fun i => (E i).arc) (inl ⟨i, inr j⟩)
      (remainingIncl k a) := fun i j => by
    obtain ⟨a, ha⟩ := h i j
    exact ⟨inl ⟨i, a⟩, glueSetoid_inner D E ha⟩
  rcases x with ⟨i, a | j⟩ | ⟨i, j⟩ | o
  · exact ⟨inl ⟨i, a⟩, .refl _⟩
  · exact hrim i j
  · obtain ⟨a, ha⟩ := hrim i j
    exact ⟨a, .trans _ _ _ (.rel _ _ (.inr rfl)) ha⟩
  · exact ⟨inr o, .refl _⟩

/-- The free circles of such a composite are those of its parts. -/
theorem numFreeCircles_comp (D : ArcCode k l) (E : ∀ i, ArcCode (k' i) (k i))
    (h : ∀ i j, ∃ a, (E i).arc (inr j) = inl a) :
    (D.comp E).numFreeCircles = D.numFreeCircles + ∑ i, (E i).numFreeCircles := by
  show D.numFreeCircles + ∑ i, (E i).numFreeCircles + (D.loops fun i => (E i).arc).card = _
  rw [loops_eq_empty_of_forall D E h, Finset.card_empty, Nat.add_zero]

/-- One step inside an inner diagram gives an arc of the composite. -/
theorem compArc_of_inner (D : ArcCode k l) (E : ∀ i, ArcCode (k' i) (k i)) {i : Fin d}
    {a b : Σ j, Fin (k' i j)} (h : (E i).arc (inl a) = inl b) :
    (D.comp E).arc (compPointEquiv k' l (inl ⟨i, a⟩)) = compPointEquiv k' l (inl ⟨i, b⟩) := by
  refine (D.compArc_apply E _).trans (congrArg _ ((D.pathPartner_eq_iff _ _).2 ⟨?_, ?_⟩))
  · exact fun e => (E i).arc_ne (inl a) (h.trans
      (congrArg inl (eq_of_heq (Sigma.mk.inj (Sum.inl_injective e)).2).symm))
  · exact (D.mem_glueClass_iff fun i => (E i).arc_arc).2 (glueSetoid_inner D E h)

/-- A path through one arc of the outer diagram gives an arc of the composite. -/
theorem compArc_of_outer (D : ArcCode k l) (E : ∀ i, ArcCode (k' i) (k i)) {i i' : Fin d}
    {a : Σ j, Fin (k' i j)} {b : Σ j, Fin (k' i' j)} {j : Fin (k i)} {j' : Fin (k i')}
    (h : (E i).arc (inl a) = inr j) (hD : D.arc (inl ⟨i, j⟩) = inl ⟨i', j'⟩)
    (h' : (E i').arc (inl b) = inr j') :
    (D.comp E).arc (compPointEquiv k' l (inl ⟨i, a⟩)) = compPointEquiv k' l (inl ⟨i', b⟩) := by
  refine (D.compArc_apply E _).trans (congrArg _ ((D.pathPartner_eq_iff _ _).2 ⟨?_, ?_⟩))
  · intro e
    obtain ⟨rfl, hab⟩ := Sigma.mk.inj (Sum.inl_injective e)
    obtain rfl := eq_of_heq hab
    obtain rfl := Sum.inr_injective (h.symm.trans h')
    exact D.arc_ne _ hD
  · exact (D.mem_glueClass_iff fun i => (E i).arc_arc).2
      (.trans _ _ _ (glueSetoid_inner D E h)
        (.trans _ _ _ (.rel _ _ (.inr rfl))
          (.trans _ _ _ (glueSetoid_outer D E hD)
            (.trans _ _ _ (.rel _ _ (.inr rfl))
              (.symm _ _ (glueSetoid_inner D E h'))))))

/-- A path to the rim of the outer diagram gives an arc of the composite. -/
theorem compArc_of_rim (D : ArcCode k l) (E : ∀ i, ArcCode (k' i) (k i)) {i : Fin d}
    {a : Σ j, Fin (k' i j)} {j : Fin (k i)} {o : Fin l}
    (h : (E i).arc (inl a) = inr j) (hD : D.arc (inl ⟨i, j⟩) = inr o) :
    (D.comp E).arc (compPointEquiv k' l (inl ⟨i, a⟩)) = compPointEquiv k' l (inr o) :=
  (D.compArc_apply E _).trans (congrArg _ ((D.pathPartner_eq_iff _ _).2 ⟨inl_ne_inr,
    (D.mem_glueClass_iff fun i => (E i).arc_arc).2
      (.trans _ _ _ (glueSetoid_inner D E h)
        (.trans _ _ _ (.rel _ _ (.inr rfl)) (glueSetoid_outer D E hD)))⟩))

end General

variable (m)

/-- The numbers of holes when a second strip is attached outside the first. -/
abbrev twiceCount : Fin 2 → ℕ := ![2, 1]

/-- The numbers of holes when a stack of two strips is attached. -/
abbrev stackedCount : Fin 2 → ℕ := ![1, 2]

/-- The holes when a second strip is attached outside the first. -/
abbrev twiceHoles : ∀ i, Fin (twiceCount i) → ℕ
  | 0 => attachHoles m
  | 1 => fun _ => m + m

/-- The holes when a stack of two strips is attached. -/
abbrev stackedHoles : ∀ i, Fin (stackedCount i) → ℕ
  | 0 => fun _ => m
  | 1 => stackHoles m

/-- A first strip attached, and a second left as it is. -/
def twiceInner : ∀ i, ArcCode (twiceHoles m i) (attachHoles m i)
  | 0 => attach m
  | 1 => radial (m + m)

/-- The disc left as it is, and two strips stacked. -/
def stackedInner : ∀ i, ArcCode (stackedHoles m i) (attachHoles m i)
  | 0 => radial m
  | 1 => stack m

/-- Both ways the holes are the disc and the two strips. -/
theorem compHoles_stacked : ∀ p, compHoles (twiceHoles m) p = compHoles (stackedHoles m) p := by
  intro p
  fin_cases p <;> rfl

/-- A point of the first code as a point of the second. -/
def stackedCast : Point (compHoles (twiceHoles m)) m → Point (compHoles (stackedHoles m)) m :=
  Sum.map (fun y => ⟨y.1, Fin.cast (compHoles_stacked m y.1) y.2⟩) id

/-- The places of the disc, the two strips and the rim, in either numbering. -/
theorem stackedCast_place :
    (∀ t, stackedCast m (compPointEquiv (twiceHoles m) m (inl ⟨(0 : Fin 2), (0 : Fin 2), t⟩)) =
        compPointEquiv (stackedHoles m) m (inl ⟨(0 : Fin 2), (0 : Fin 1), t⟩)) ∧
      (∀ x, stackedCast m (compPointEquiv (twiceHoles m) m (inl ⟨(0 : Fin 2), (1 : Fin 2), x⟩)) =
        compPointEquiv (stackedHoles m) m (inl ⟨(1 : Fin 2), (0 : Fin 2), x⟩)) ∧
      (∀ x, stackedCast m (compPointEquiv (twiceHoles m) m (inl ⟨(1 : Fin 2), (0 : Fin 1), x⟩)) =
        compPointEquiv (stackedHoles m) m (inl ⟨(1 : Fin 2), (1 : Fin 2), x⟩)) ∧
      ∀ o, stackedCast m (compPointEquiv (twiceHoles m) m (inr o)) =
        compPointEquiv (stackedHoles m) m (inr o) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- The arcs from the disc. -/
theorem compArc_disc (t : Fin m) :
    ((attach m).comp (twiceInner m)).arc
          (compPointEquiv (twiceHoles m) m (inl ⟨(0 : Fin 2), (0 : Fin 2), t⟩)) =
        compPointEquiv (twiceHoles m) m (inl ⟨(0 : Fin 2), (1 : Fin 2), innerEnd t⟩) ∧
      ((attach m).comp (stackedInner m)).arc
          (compPointEquiv (stackedHoles m) m (inl ⟨(0 : Fin 2), (0 : Fin 1), t⟩)) =
        compPointEquiv (stackedHoles m) m (inl ⟨(1 : Fin 2), (0 : Fin 2), innerEnd t⟩) :=
  ⟨compArc_of_inner (attach m) (twiceInner m) (i := (0 : Fin 2)) (a := ⟨(0 : Fin 2), t⟩)
      (b := ⟨(1 : Fin 2), innerEnd t⟩) rfl,
    compArc_of_outer (attach m) (stackedInner m) (i := (0 : Fin 2)) (i' := (1 : Fin 2))
      (a := ⟨(0 : Fin 1), t⟩) (b := ⟨(0 : Fin 2), innerEnd t⟩) (j := t) (j' := innerEnd t) rfl rfl
      (stackPairing_zero_innerEnd m t)⟩

/-- The arcs between the two strips. -/
theorem compArc_between (j : Fin m) :
    ((attach m).comp (twiceInner m)).arc
          (compPointEquiv (twiceHoles m) m (inl ⟨(0 : Fin 2), (1 : Fin 2), outerEnd j⟩)) =
        compPointEquiv (twiceHoles m) m (inl ⟨(1 : Fin 2), (0 : Fin 1), innerEnd j⟩) ∧
      ((attach m).comp (stackedInner m)).arc
          (compPointEquiv (stackedHoles m) m (inl ⟨(1 : Fin 2), (0 : Fin 2), outerEnd j⟩)) =
        compPointEquiv (stackedHoles m) m (inl ⟨(1 : Fin 2), (1 : Fin 2), innerEnd j⟩) :=
  ⟨compArc_of_outer (attach m) (twiceInner m) (i := (0 : Fin 2)) (i' := (1 : Fin 2))
      (a := ⟨(1 : Fin 2), outerEnd j⟩) (b := ⟨(0 : Fin 1), innerEnd j⟩) (j := j)
      (j' := innerEnd j) (attachPairing_outerEnd m j) rfl rfl,
    compArc_of_inner (attach m) (stackedInner m) (i := (1 : Fin 2))
      (a := ⟨(0 : Fin 2), outerEnd j⟩) (b := ⟨(1 : Fin 2), innerEnd j⟩)
      (stackPairing_zero_outerEnd m j)⟩

/-- The arcs to the rim. -/
theorem compArc_rim (o : Fin m) :
    ((attach m).comp (twiceInner m)).arc
          (compPointEquiv (twiceHoles m) m (inl ⟨(1 : Fin 2), (0 : Fin 1), outerEnd o⟩)) =
        compPointEquiv (twiceHoles m) m (inr o) ∧
      ((attach m).comp (stackedInner m)).arc
          (compPointEquiv (stackedHoles m) m (inl ⟨(1 : Fin 2), (1 : Fin 2), outerEnd o⟩)) =
        compPointEquiv (stackedHoles m) m (inr o) :=
  ⟨compArc_of_rim (attach m) (twiceInner m) (i := (1 : Fin 2)) (a := ⟨(0 : Fin 1), outerEnd o⟩)
      (j := outerEnd o) rfl (attachPairing_outerEnd m o),
    compArc_of_rim (attach m) (stackedInner m) (i := (1 : Fin 2)) (a := ⟨(1 : Fin 2), outerEnd o⟩)
      (j := outerEnd o) (stackPairing_one_outerEnd m o) (attachPairing_outerEnd m o)⟩

/-- Attaching two strips in turn is attaching their stack. -/
theorem attach_comp_eq :
    ((attach m).comp (twiceInner m)).numFreeCircles =
        ((attach m).comp (stackedInner m)).numFreeCircles ∧
      ∀ x, stackedCast m (((attach m).comp (twiceInner m)).arc x) =
        ((attach m).comp (stackedInner m)).arc (stackedCast m x) := by
  let q := compPointEquiv (twiceHoles m) m
  obtain ⟨hT, hA, hB, hR⟩ := stackedCast_place m
  have hrimT : ∀ i j, ∃ a, (twiceInner m i).arc (inr j) = inl a := by
    intro i
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact fun j => ⟨⟨(1 : Fin 2), outerEnd j⟩, rfl⟩
    · exact fun j => ⟨⟨(0 : Fin 1), j⟩, rfl⟩
  have hrimS : ∀ i j, ∃ a, (stackedInner m i).arc (inr j) = inl a := by
    intro i
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact fun j => ⟨⟨(0 : Fin 1), j⟩, rfl⟩
    · intro j
      obtain ⟨c, rfl⟩ | ⟨c, rfl⟩ := exists_end (m := m) j
      exacts [⟨_, stackPairing_rim_outerEnd m c⟩, ⟨_, stackPairing_rim_innerEnd m c⟩]
  refine ⟨?_, fun x => ?_⟩
  · rw [numFreeCircles_comp _ _ hrimT, numFreeCircles_comp _ _ hrimS, Fin.sum_univ_two,
      Fin.sum_univ_two]
    rfl
  -- each arc is followed from either end
  have both : ∀ {u v u' v'}, ((attach m).comp (twiceInner m)).arc u = v ∧
      ((attach m).comp (stackedInner m)).arc u' = v' → stackedCast m u = u' →
      stackedCast m v = v' →
        stackedCast m (((attach m).comp (twiceInner m)).arc u) =
            ((attach m).comp (stackedInner m)).arc (stackedCast m u) ∧
          stackedCast m (((attach m).comp (twiceInner m)).arc v) =
            ((attach m).comp (stackedInner m)).arc (stackedCast m v) := by
    rintro u v u' v' ⟨h, h'⟩ hu hv
    subst hu hv h
    exact ⟨h'.symm, by rw [ArcCode.arc_arc, ← h', ArcCode.arc_arc]⟩
  obtain ⟨y, rfl⟩ := q.surjective x
  rcases y with ⟨i, j, r⟩ | o
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · obtain rfl | rfl : j = (0 : Fin 2) ∨ j = (1 : Fin 2) := by
        have : (j : ℕ) < 2 := j.isLt
        rcases j with ⟨_ | _ | k, hk⟩
        exacts [.inl rfl, .inr rfl, absurd this (by simp)]
      · exact (both (compArc_disc m r) (hT r) (hA _)).1
      · obtain ⟨c, rfl⟩ | ⟨c, rfl⟩ := exists_end (m := m) r
        exacts [(both (compArc_between m c) (hA _) (hB _)).1,
          (both (compArc_disc m c) (hT c) (hA _)).2]
    · obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      obtain ⟨c, rfl⟩ | ⟨c, rfl⟩ := exists_end (m := m) r
      exacts [(both (compArc_rim m c) (hB _) (hR c)).1,
        (both (compArc_between m c) (hA _) (hB _)).2]
  · exact (both (compArc_rim m o) (hB _) (hR o)).2

end Canon.ArcCode
