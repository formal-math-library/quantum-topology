import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.FilledLoops
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Regluing
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Undotted

/-!
# Cobordisms glued into the holes of an arc diagram form surfaces

The components glued from cobordisms in the holes, curtains, cylinders and loop pieces share out
the boundary between the two filled diagrams and are connected orientable surfaces.
-/

namespace Canon.ArcCode

open Sum BarNatan BarNatan.ComponentData

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ} (D : ArcCode k l) {S T : ∀ i, Smoothing (k i)}

theorem holeLabel_injective (i : Fin d) : Function.Injective (D.holeLabel S T i) := by
  rintro (c | c | x) (c' | c' | x') h <;> cases h <;> rfl

theorem mem_joiningPieces {p : ComponentData (D.FillLabel S T)} :
    p ∈ D.joiningPieces S T ↔
      (∃ x, p = ⟨({x, D.arc x} : Finset (Point k l)).image (D.pointLabel S T), 0, 0⟩) ∨
      (∃ c, p = ⟨{inl (inl (inr (inr c))), inl (inr (inl (inr (inr c))))}, 0, 0⟩) ∨
      (∃ C, p = ⟨insert (inl (inl (inr (inl C))))
        ((D.loopPoints S C).image (D.pointLabel S T)), 0, 0⟩) ∨
      ∃ C, p = ⟨insert (inl (inr (inl (inr (inl C)))))
        ((D.loopPoints T C).image (D.pointLabel S T)), 0, 0⟩ := by
  simp only [joiningPieces, Multiset.mem_add, Multiset.mem_map, Finset.mem_val, Finset.mem_image,
    Finset.mem_univ, true_and, or_assoc, exists_exists_eq_and, loopPoints, eq_comm (a := p)]

/-- The components in all holes, each with its hole. -/
def holeFamily (F : ∀ i, Multiset (ComponentData (Atom (S i) (T i)))) :
    Multiset (Σ i, ComponentData (Atom (S i) (T i))) :=
  (Finset.univ : Finset (Fin d)).val.bind fun i => (F i).map (Sigma.mk i)

/-- A component in a hole on the labels of the big disc. -/
def liftPiece (q : Σ i, ComponentData (Atom (S i) (T i))) : ComponentData (D.FillLabel S T) :=
  q.2.map (D.holeLabel S T q.1)

theorem holePieces_eq (F : ∀ i, Multiset (ComponentData (Atom (S i) (T i)))) :
    D.holePieces S T F = (holeFamily F).map D.liftPiece := by
  simp only [holePieces, holeFamily, Multiset.map_bind, Multiset.map_map]
  rfl

variable (f : ∀ i, Cobordism (S i) (T i))

theorem mem_holeFamily {F : ∀ i, Multiset (ComponentData (Atom (S i) (T i)))}
    {q : Σ i, ComponentData (Atom (S i) (T i))} : q ∈ holeFamily F ↔ q.2 ∈ F q.1 := by
  obtain ⟨i, p⟩ := q
  simp only [holeFamily, Multiset.mem_bind, Multiset.mem_map, Finset.mem_val, Finset.mem_univ,
    true_and, Sigma.mk.injEq]
  exact ⟨fun ⟨j, p', hp, e, e'⟩ => by subst e; exact eq_of_heq e' ▸ hp,
    fun h => ⟨i, p, h, rfl, HEq.rfl⟩⟩

theorem countP_holeFamily (i : Fin d) (b : Atom (S i) (T i)) :
    (holeFamily fun j => (f j).components).countP
      (fun q => D.holeLabel S T i b ∈ (D.liftPiece q).boundary) = 1 := by
  simp only [holeFamily, Multiset.countP_eq_card_filter, Multiset.filter_bind, Multiset.card_bind,
    Function.comp_def, Multiset.filter_map, Multiset.card_map, liftPiece, map_boundary]
  rw [Finset.sum_map_val, Finset.sum_eq_single i]
  · rw [← Multiset.countP_eq_card_filter]
    refine Eq.trans (Multiset.countP_congr rfl fun q _ => ?_) ((f i).countP_eq_one b)
    simp [(D.holeLabel_injective i).eq_iff]
  · intro j _ hj
    rw [← Multiset.countP_eq_card_filter, Multiset.countP_eq_zero]
    intro q _ h
    obtain ⟨a, -, ha⟩ := Finset.mem_image.1 h
    rcases a with a | a | a <;> rcases b with b | b | b <;> cases ha <;> exact hj rfl
  · simp

/-- The pieces from which the glued cobordism is made. -/
abbrev gluingPieces : Multiset (ComponentData (D.FillLabel S T)) :=
  D.holePieces S T (fun i => (f i).components) + D.joiningPieces S T

theorem exists_piece_of_point (x : Point k l) :
    ∃ p ∈ D.gluingPieces f, D.pointLabel S T x ∈ p.boundary ∧
      D.pointLabel S T (D.arc x) ∈ p.boundary :=
  ⟨⟨({x, D.arc x} : Finset (Point k l)).image (D.pointLabel S T), 0, 0⟩,
    Multiset.mem_add.2 (.inr (D.mem_joiningPieces.2 (.inl ⟨x, rfl⟩))), by simp⟩

theorem exists_piece_of_hole (i : Fin d) (b : Atom (S i) (T i)) :
    ∃ q, q ∈ (f i).components ∧ b ∈ q.boundary ∧
      q.map (D.holeLabel S T i) ∈ D.gluingPieces f := by
  obtain ⟨q, hq, hb⟩ := Multiset.countP_pos.1
    (by rw [(f i).countP_eq_one b]; exact Nat.one_pos)
  exact ⟨q, hq, hb, Multiset.mem_add.2 (.inl (Multiset.mem_bind.2
    ⟨i, by simp, Multiset.mem_map_of_mem _ hq⟩))⟩

/-- Each label of the filled diagrams lies on exactly one glued component. -/
theorem countP_fillComponents (a : Atom (D.fillSmoothing S) (D.fillSmoothing T)) :
    (D.fillComponents S T fun i => (f i).components).countP (fun p => a ∈ p.boundary) = 1 := by
  rw [fillComponents, Multiset.countP_map, ← Multiset.countP_eq_card_filter]
  simp only [mem_comap_boundary]
  refine countP_amalgamate ?_
  rcases a with (⟨i, c⟩ | C | c) | (⟨i, c⟩ | C | c) | o
  · obtain ⟨q, -, hb, hq⟩ := D.exists_piece_of_hole f i (inl c)
    exact ⟨_, hq, Finset.mem_image.2 ⟨_, hb, rfl⟩⟩
  · exact ⟨_, Multiset.mem_add.2 (.inr (D.mem_joiningPieces.2 (.inr (.inr (.inl ⟨C, rfl⟩))))),
      Finset.mem_insert_self _ _⟩
  · exact ⟨_, Multiset.mem_add.2 (.inr (D.mem_joiningPieces.2 (.inr (.inl ⟨c, rfl⟩)))),
      Finset.mem_insert_self _ _⟩
  · obtain ⟨q, -, hb, hq⟩ := D.exists_piece_of_hole f i (inr (inl c))
    exact ⟨_, hq, Finset.mem_image.2 ⟨_, hb, rfl⟩⟩
  · exact ⟨_, Multiset.mem_add.2 (.inr (D.mem_joiningPieces.2 (.inr (.inr (.inr ⟨C, rfl⟩))))),
      Finset.mem_insert_self _ _⟩
  · exact ⟨_, Multiset.mem_add.2 (.inr (D.mem_joiningPieces.2 (.inr (.inl ⟨c, rfl⟩)))),
      Finset.mem_insert.2 (.inr (Finset.mem_singleton_self _))⟩
  · obtain ⟨p, hp, h, -⟩ := D.exists_piece_of_point f (inr o)
    exact ⟨p, hp, h⟩

section component

variable {f} {Q : ComponentData (D.FillLabel S T)} (hQ : Q ∈ amalgamate (D.gluingPieces f))

/-- The marked points over which a glued component has a vertical segment. -/
def componentPoints (Q : ComponentData (D.FillLabel S T)) : Finset (Point k l) :=
  {x | D.pointLabel S T x ∈ Q.boundary}

theorem mem_componentPoints {x : Point k l} :
    x ∈ D.componentPoints Q ↔ D.pointLabel S T x ∈ Q.boundary := by
  simp [componentPoints]

include hQ

theorem arc_mem_componentPoints {x : Point k l} (hx : x ∈ D.componentPoints Q) :
    D.arc x ∈ D.componentPoints Q := by
  rw [mem_componentPoints] at hx ⊢
  obtain ⟨p, hp, h₁, h₂⟩ := D.exists_piece_of_point f x
  exact mem_boundary_of_share hQ hp h₁ h₂ hx

theorem holePartner_mem_componentPoints {x : Point k l} (hx : x ∈ D.componentPoints Q) :
    holePartner S x ∈ D.componentPoints Q ∧ holePartner T x ∈ D.componentPoints Q := by
  rcases x with ⟨i, j⟩ | o
  · rw [mem_componentPoints] at hx
    obtain ⟨q, hq, hb, hmem⟩ := D.exists_piece_of_hole f i (inr (inr j))
    obtain ⟨hcl, -⟩ := (f i).isSurface q hq
    have h := hcl j (by simpa [walls] using hb)
    simp only [mem_componentPoints]
    exact ⟨mem_boundary_of_share hQ hmem (Finset.mem_image.2 ⟨_, hb, rfl⟩)
        (Finset.mem_image.2 ⟨inr (inr ((S i).arc j)), by simpa [walls] using h.1, rfl⟩) hx,
      mem_boundary_of_share hQ hmem (Finset.mem_image.2 ⟨_, hb, rfl⟩)
        (Finset.mem_image.2 ⟨inr (inr ((T i).arc j)), by simpa [walls] using h.2, rfl⟩) hx⟩
  · exact ⟨hx, hx⟩

/-- A component is closed under the paths and loops of either level. -/
theorem orbitSet_subset_componentPoints {U : ∀ i, Smoothing (k i)} (hU : U = S ∨ U = T)
    {x : Point k l} (hx : x ∈ D.componentPoints Q) :
    orbitSet [holePartner U, D.arc] x ⊆ D.componentPoints Q := by
  have hU' : ∀ y ∈ D.componentPoints Q, holePartner U y ∈ D.componentPoints Q := fun y hy => by
    rcases hU with rfl | rfl
    exacts [(D.holePartner_mem_componentPoints hQ hy).1,
      (D.holePartner_mem_componentPoints hQ hy).2]
  refine orbitSet_subset (fun σ hσ y => ?_) hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
  rcases hσ with rfl | rfl
  · exact ⟨fun hy => holePartner_apply_apply U y ▸ hU' _ hy, hU' y⟩
  · exact ⟨fun hy => D.arc_arc y ▸ D.arc_mem_componentPoints hQ hy, D.arc_mem_componentPoints hQ⟩

theorem rimPartner_mem_componentPoints {U : ∀ i, Smoothing (k i)} (hU : U = S ∨ U = T)
    {x : Point k l} (hx : x ∈ D.componentPoints Q) :
    D.rimPartner U x ∈ D.componentPoints Q := by
  rcases x with x | o
  · exact hx
  · refine D.orbitSet_subset_componentPoints hQ hU hx (mem_orbitSet.2 ((D.eqvGen_inr_iff U).2 ?_))
    exact .inr (D.fillSmoothing_arc U o)

theorem loopAtom_mem_iff_left {C : D.HoleLoop S} {x : Point k l} (hx : x ∈ D.loopPoints S C) :
    inl (inl (inr (inl C))) ∈ Q.boundary ↔ x ∈ D.componentPoints Q := by
  have hp : (⟨insert (inl (inl (inr (inl C))))
      ((D.loopPoints S C).image (D.pointLabel S T)), 0, 0⟩ :
      ComponentData (D.FillLabel S T)) ∈ D.gluingPieces f :=
    Multiset.mem_add.2 (.inr (D.mem_joiningPieces.2 (.inr (.inr (.inl ⟨C, rfl⟩)))))
  have hx' := Finset.mem_insert_of_mem (a := D.pointLabel S T x)
    (b := inl (inl (inr (inl C)))) (Finset.mem_image_of_mem (D.pointLabel S T) hx)
  rw [mem_componentPoints]
  exact ⟨mem_boundary_of_share hQ hp (Finset.mem_insert_self _ _) hx',
    mem_boundary_of_share hQ hp hx' (Finset.mem_insert_self _ _)⟩

theorem loopAtom_mem_iff_right {C : D.HoleLoop T} {x : Point k l} (hx : x ∈ D.loopPoints T C) :
    inl (inr (inl (inr (inl C)))) ∈ Q.boundary ↔ x ∈ D.componentPoints Q := by
  have hp : (⟨insert (inl (inr (inl (inr (inl C))))) ((D.loopPoints T C).image (D.pointLabel S T)),
      0, 0⟩ : ComponentData (D.FillLabel S T)) ∈ D.gluingPieces f :=
    Multiset.mem_add.2 (.inr (D.mem_joiningPieces.2 (.inr (.inr (.inr ⟨C, rfl⟩)))))
  have hx' := Finset.mem_insert_of_mem (a := D.pointLabel S T x)
    (b := inl (inr (inl (inr (inl C))))) (Finset.mem_image_of_mem (D.pointLabel S T) hx)
  rw [mem_componentPoints]
  exact ⟨mem_boundary_of_share hQ hp (Finset.mem_insert_self _ _) hx',
    mem_boundary_of_share hQ hp hx' (Finset.mem_insert_self _ _)⟩

omit hQ in
/-- The loops on a component are its classes without points of the rim. -/
theorem card_loops {U : ∀ i, Smoothing (k i)}
    (s : Finset (D.HoleLoop U))
    (hs : ∀ C x, x ∈ D.loopPoints U C → (C ∈ s ↔ x ∈ D.componentPoints Q)) :
    s.card = (((D.componentPoints Q).image (orbitSet [holePartner U, D.arc])).filter
      fun C => Disjoint C (rimPoints k l)).card := by
  rw [← Finset.card_image_of_injective _ (loopPoints_injective (D := D) (S := U))]
  congr 1
  ext P
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨C, hC, rfl⟩
    obtain ⟨x, hx⟩ := loopPoints_nonempty C
    refine ⟨⟨x, (hs C x hx).1 hC, (loopPoints_eq_orbitSet hx).symm⟩,
      Finset.disjoint_left.2 fun y hy hyR => ?_⟩
    obtain ⟨o, rfl⟩ := mem_rimPoints.1 hyR
    exact inr_notMem_loopPoints C o hy
  · rintro ⟨⟨x, hx, rfl⟩, hdis⟩
    obtain ⟨C, hC⟩ := exists_loopPoints_eq (D := D) (S := U) (x := x)
      fun o ho => Finset.disjoint_left.1 hdis ho (mem_rimPoints.2 ⟨o, rfl⟩)
    exact ⟨C, (hs C x (hC ▸ mem_orbitSet_self)).2 hx, hC⟩

end component

/-- The hole and the boundary circle of the walls at a point on a hole. -/
def holeCircle (x : Point k l) : (Σ i, Finset (Fin (k i))) ⊕ Fin l :=
  Sum.elim (fun z => inl ⟨z.1, closureUnder ((S z.1).arc) ((T z.1).arc) z.2⟩) inr x

/-- Two points on hole boundaries are joined by the arcs of both fillings only within a hole. -/
theorem holeCircle_eq {x y : Point k l}
    (h : Relation.EqvGen (Step [holePartner S, holePartner T]) x y) :
    holeCircle (S := S) (T := T) x = holeCircle (S := S) (T := T) y := by
  induction h with
  | rel x y h =>
    obtain ⟨σ, hσ, rfl⟩ := h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
    rcases x with ⟨i, j⟩ | o
    · have : ∀ τ ∈ [(S i).arc, (T i).arc],
          closureUnder (S i).arc (T i).arc (τ j) = closureUnder (S i).arc (T i).arc j :=
        fun τ hτ => by rw [← Cobordism.orbitSet_pair, orbitSet_apply hτ]
      rcases hσ with rfl | rfl
      · exact congrArg (fun c => (inl ⟨i, c⟩ : (Σ i, Finset (Fin (k i))) ⊕ Fin l))
          (this (S i).arc (by simp)).symm
      · exact congrArg (fun c => (inl ⟨i, c⟩ : (Σ i, Finset (Fin (k i))) ⊕ Fin l))
          (this (T i).arc (by simp)).symm
    · rcases hσ with rfl | rfl <;> rfl
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- One boundary circle of walls in a hole is one class on the marked points. -/
theorem orbitSet_inl_iff {i : Fin d} {j j' : Fin (k i)} :
    orbitSet [holePartner S, holePartner T] (inl ⟨i, j⟩ : Point k l) =
        orbitSet [holePartner S, holePartner T] (inl ⟨i, j'⟩) ↔
      closureUnder (S i).arc (T i).arc j = closureUnder (S i).arc (T i).arc j' := by
  constructor
  · intro h
    simpa [holeCircle] using holeCircle_eq (S := S) (T := T) (orbitSet_eq_iff.1 h)
  · intro h
    rw [← Cobordism.orbitSet_pair, orbitSet_eq_iff] at h
    refine orbitSet_eq_iff.2 ?_
    induction h with
    | rel a b h =>
      obtain ⟨σ, hσ, rfl⟩ := h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
      rcases hσ with rfl | rfl
      · exact .rel _ _ ⟨holePartner S, by simp, rfl⟩
      · exact .rel _ _ ⟨holePartner T, by simp, rfl⟩
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

variable (S T) in
/-- The nodes of the graph by which a glued component is connected: circles, and classes of
marked points under all arcs, to which the loops belong. -/
noncomputable def nodeOf : D.FillLabel S T →
    ((Σ i, (S i).Circle) ⊕ ((Σ i, (T i).Circle) ⊕ Fin D.numFreeCircles)) ⊕ Finset (Point k l) :=
  let orb := orbitSet [holePartner S, holePartner T, D.arc]
  Sum.elim
    (Sum.elim
      (Sum.elim (fun c => inl (inl c))
        (Sum.elim (fun C => inr ((D.loopPoints S C).biUnion orb)) fun c => inl (inr (inr c))))
      (Sum.elim
        (Sum.elim (fun c => inl (inr (inl c)))
          (Sum.elim (fun C => inr ((D.loopPoints T C).biUnion orb)) fun c => inl (inr (inr c))))
        fun o => inr (orb (inr o))))
    fun x => inr (orb (inl x))

theorem nodeOf_pointLabel (x : Point k l) :
    D.nodeOf S T (D.pointLabel S T x) =
      inr (orbitSet [holePartner S, holePartner T, D.arc] x) := by
  rcases x with x | o <;> rfl

theorem biUnion_loopPoints {U : ∀ i, Smoothing (k i)} (hU : U = S ∨ U = T) {C : D.HoleLoop U}
    {x : Point k l} (hx : x ∈ D.loopPoints U C) :
    (D.loopPoints U C).biUnion (orbitSet [holePartner S, holePartner T, D.arc]) =
      orbitSet [holePartner S, holePartner T, D.arc] x := by
  have h : ∀ y ∈ D.loopPoints U C, orbitSet [holePartner S, holePartner T, D.arc] y =
      orbitSet [holePartner S, holePartner T, D.arc] x := by
    intro y hy
    rw [loopPoints_eq_orbitSet hx] at hy
    refine orbitSet_eq_of_subset (l := [holePartner U, D.arc]) ?_
      (orbitSet_eq_iff.2 (mem_orbitSet.1 hy)).symm
    rcases hU with rfl | rfl <;> simp
  ext z
  simp only [Finset.mem_biUnion]
  exact ⟨fun ⟨y, hy, hz⟩ => h y hy ▸ hz, fun hz => ⟨x, hx, hz⟩⟩

/-- A piece added by the diagram has one node. -/
theorem card_image_nodeOf_le_one {p : ComponentData (D.FillLabel S T)}
    (hp : p ∈ D.joiningPieces S T) : (p.boundary.image (D.nodeOf S T)).card ≤ 1 := by
  rw [Finset.card_le_one]
  simp only [Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  suffices ∃ v, ∀ a ∈ p.boundary, D.nodeOf S T a = v by
    obtain ⟨v, hv⟩ := this
    exact fun a ha b hb => (hv a ha).trans (hv b hb).symm
  rcases D.mem_joiningPieces.1 hp with ⟨x, rfl⟩ | ⟨c, rfl⟩ | ⟨C, rfl⟩ | ⟨C, rfl⟩
  · refine ⟨inr (orbitSet [holePartner S, holePartner T, D.arc] x), fun a ha => ?_⟩
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 ha
    rw [nodeOf_pointLabel]
    rcases Finset.mem_insert.1 hy with rfl | hy
    · rfl
    · rw [Finset.mem_singleton.1 hy, orbitSet_apply (by simp)]
  · refine ⟨inl (inr (inr c)), fun a ha => ?_⟩
    rcases Finset.mem_insert.1 ha with rfl | ha
    · rfl
    · rw [Finset.mem_singleton.1 ha]
      rfl
  · obtain ⟨x, hx⟩ := loopPoints_nonempty C
    refine ⟨inr (orbitSet [holePartner S, holePartner T, D.arc] x), fun a ha => ?_⟩
    rcases Finset.mem_insert.1 ha with rfl | ha
    · exact congrArg inr (D.biUnion_loopPoints (S := S) (T := T) (.inl rfl) hx)
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 ha
      rw [nodeOf_pointLabel, ← D.biUnion_loopPoints (S := S) (T := T) (.inl rfl) hx,
        D.biUnion_loopPoints (S := S) (T := T) (.inl rfl) hy]
  · obtain ⟨x, hx⟩ := loopPoints_nonempty C
    refine ⟨inr (orbitSet [holePartner S, holePartner T, D.arc] x), fun a ha => ?_⟩
    rcases Finset.mem_insert.1 ha with rfl | ha
    · exact congrArg inr (D.biUnion_loopPoints (S := S) (T := T) (.inr rfl) hx)
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 ha
      rw [nodeOf_pointLabel, ← D.biUnion_loopPoints (S := S) (T := T) (.inr rfl) hx,
        D.biUnion_loopPoints (S := S) (T := T) (.inr rfl) hy]

/-- The component of a cobordism in a hole has no more nodes than boundary circles. -/
theorem card_image_nodeOf_liftPiece_le (q : Σ i, ComponentData (Atom (S i) (T i))) :
    ((D.liftPiece q).boundary.image (D.nodeOf S T)).card ≤ boundaryCircles q.2 := by
  obtain ⟨i, p⟩ := q
  simp only [liftPiece, map_boundary, Finset.image_image]
  have hsub : p.boundary.image (D.nodeOf S T ∘ D.holeLabel S T i) ⊆
      (p.boundary.toLeft.image fun c => D.nodeOf S T (D.holeLabel S T i (inl c))) ∪
        ((p.boundary.toRight.toLeft.image fun c => D.nodeOf S T (D.holeLabel S T i (inr (inl c)))) ∪
          (walls p).image fun x => inr (orbitSet [holePartner S, holePartner T, D.arc]
            (inl ⟨i, x⟩))) := by
    intro v hv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hv
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_toLeft, Finset.mem_toRight, walls]
    rcases a with a | a | a
    exacts [.inl ⟨a, ha, rfl⟩, .inr (.inl ⟨a, ha, rfl⟩), .inr (.inr ⟨a, ha, rfl⟩)]
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  refine le_trans (Nat.add_le_add_left (Finset.card_union_le _ _) _) ?_
  have h₁ := Finset.card_image_le (s := p.boundary.toLeft)
    (f := fun c => D.nodeOf S T (D.holeLabel S T i (inl c)))
  have h₂ := Finset.card_image_le (s := p.boundary.toRight.toLeft)
    (f := fun c => D.nodeOf S T (D.holeLabel S T i (inr (inl c))))
  have h₃ : ((walls p).image fun x => (inr (orbitSet [holePartner S, holePartner T, D.arc]
      (inl ⟨i, x⟩ : Point k l)) : ((Σ i, (S i).Circle) ⊕ ((Σ i, (T i).Circle) ⊕
        Fin D.numFreeCircles)) ⊕ Finset (Point k l))).card ≤
      ((walls p).image (closureUnder (S i).arc (T i).arc)).card :=
    Cobordism.card_image_le_of_factors _ fun a b h => congrArg inr <|
      orbitSet_eq_of_subset (l := [holePartner S, holePartner T]) (by simp)
        (orbitSet_inl_iff.2 h)
  rw [boundaryCircles]
  omega

open scoped Classical in
/-- Every glued component is a connected orientable surface. -/
theorem isSurface_fillComponents {q : ComponentData (Atom (D.fillSmoothing S) (D.fillSmoothing T))}
    (hq : q ∈ D.fillComponents S T fun i => (f i).components) : q.IsSurface := by
  obtain ⟨Q, hQ, rfl⟩ := Multiset.mem_map.1 hq
  replace hQ : Q ∈ amalgamate (D.gluingPieces f) := hQ
  set W := D.componentPoints Q with hWdef
  have hW : ∀ x, x ∈ W ↔ D.pointLabel S T x ∈ Q.boundary := fun x => D.mem_componentPoints
  -- the rim
  have hrim : walls (Q.comap (inl : Atom (D.fillSmoothing S) (D.fillSmoothing T) → _)) =
      ({o | inr o ∈ W} : Finset (Fin l)) := by
    ext o
    simp [walls, hW, pointLabel]
  refine ⟨fun o ho => ?_, ?_⟩
  · simp only [hrim, Finset.mem_filter, Finset.mem_univ, true_and] at ho ⊢
    exact ⟨D.rimPartner_mem_componentPoints hQ (.inl rfl) ho,
      D.rimPartner_mem_componentPoints hQ (.inr rfl) ho⟩
  -- split the pieces
  obtain ⟨P, hPle, hPsum, hPcount, hconn⟩ := exists_pieces_of_mem_amalgamate hQ
  set Φ := holeFamily fun i => (f i).components with hΦ
  simp only [gluingPieces, holePieces_eq, ← hΦ] at hPle hPcount
  obtain ⟨f₀, P₀, hf₀, hP₀, rfl⟩ : ∃ f₀ P₀, f₀ ≤ Φ ∧ P₀ ≤ D.joiningPieces S T ∧
      P = f₀.map D.liftPiece + P₀ := by
    obtain ⟨f₀, hf₀, e₁⟩ := Cobordism.exists_le_of_le_map _
      (Multiset.inter_le_right (s := P) (t := Φ.map D.liftPiece))
    refine ⟨f₀, P - Φ.map D.liftPiece, hf₀, tsub_le_iff_left.2 hPle, ?_⟩
    rw [← e₁, Multiset.ext]
    intro x
    simp only [Multiset.count_add, Multiset.count_inter, Multiset.count_sub]
    omega
  have hsub : ∀ r ∈ f₀, ∀ a ∈ (D.liftPiece r).boundary, a ∈ Q.boundary := fun r hr a ha =>
    hPsum ▸ mem_boundary_sum.2 ⟨_, Multiset.mem_add.2 (.inl (Multiset.mem_map_of_mem _ hr)), ha⟩
  have hone : ∀ a ∈ Q.boundary, Φ.countP (fun r => a ∈ (D.liftPiece r).boundary) = 1 →
      f₀.countP (fun r => a ∈ (D.liftPiece r).boundary) = 1 := by
    intro a ha h1
    have h := hPcount a ha
    rw [Multiset.countP_add, Multiset.countP_add, Multiset.countP_map, Multiset.countP_map,
      ← Multiset.countP_eq_card_filter, ← Multiset.countP_eq_card_filter] at h
    have h₂ := Multiset.countP_le_of_le (fun p => a ∈ p.boundary) hP₀
    have h₃ := Multiset.countP_le_of_le (fun r => a ∈ (D.liftPiece r).boundary) hf₀
    omega
  have hcount : ∀ i b, D.holeLabel S T i b ∈ Q.boundary →
      f₀.countP (fun r => D.holeLabel S T i b ∈ (D.liftPiece r).boundary) = 1 := fun i b hb =>
    hone _ hb (D.countP_holeFamily f i b)
  -- circles in the holes
  set AS : Finset (Σ i, (S i).Circle) := {c | inl (inl (inl c)) ∈ Q.boundary} with hAS
  set AT : Finset (Σ i, (T i).Circle) := {c | inl (inr (inl (inl c))) ∈ Q.boundary} with hAT
  set AF : Finset (Fin D.numFreeCircles) := {c | inl (inl (inr (inr c))) ∈ Q.boundary} with hAF
  set LS : Finset (D.HoleLoop S) := {C | inl (inl (inr (inl C))) ∈ Q.boundary} with hLS
  set LT : Finset (D.HoleLoop T) := {C | inl (inr (inl (inr (inl C)))) ∈ Q.boundary} with hLT
  have hfree : ∀ c, inl (inr (inl (inr (inr c)))) ∈ Q.boundary ↔ c ∈ AF := by
    intro c
    have hp : (⟨{inl (inl (inr (inr c))), inl (inr (inl (inr (inr c))))}, 0, 0⟩ :
        ComponentData (D.FillLabel S T)) ∈ D.gluingPieces f :=
      Multiset.mem_add.2 (.inr (D.mem_joiningPieces.2 (.inr (.inl ⟨c, rfl⟩))))
    simp only [hAF, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨mem_boundary_of_share hQ hp (Finset.mem_insert.2 (.inr (Finset.mem_singleton_self _)))
        (Finset.mem_insert_self _ _),
      mem_boundary_of_share hQ hp (Finset.mem_insert_self _ _)
        (Finset.mem_insert.2 (.inr (Finset.mem_singleton_self _)))⟩
  have hleft : (Q.comap
          (inl : Atom (D.fillSmoothing S) (D.fillSmoothing T) → _)).boundary.toLeft.card
      = AS.card + (LS.card + AF.card) := by
    rw [← Finset.card_disjSum, ← Finset.card_disjSum]
    congr 1
    ext (c | C | c) <;> simp [hAS, hLS, hAF]
  have hright :
      (Q.comap
          (inl : Atom (D.fillSmoothing S) (D.fillSmoothing T) → _)).boundary.toRight.toLeft.card
      = AT.card + (LT.card + AF.card) := by
    rw [← Finset.card_disjSum, ← Finset.card_disjSum]
    congr 1
    ext (c | C | c)
    · simp [hAT]
    · simp [hLT]
    · simp [hfree]
  have sumS : (f₀.map fun r => r.2.boundary.toLeft.card).sum = AS.card := by
    rw [← sum_card_eq_card f₀ (fun r => r.2.boundary.toLeft.image (Sigma.mk r.1)) AS
      (fun r hr c hc => by
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hc
        simp only [hAS, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hsub r hr _ (Finset.mem_image.2 ⟨inl a, by simpa using ha, rfl⟩))
      (fun c hc => by
        obtain ⟨i, c⟩ := c
        refine Eq.trans (Multiset.countP_congr rfl fun r _ => propext ⟨fun h => ?_, fun h => ?_⟩)
          (hcount i (inl c) (by simpa [hAS, holeLabel] using hc))
        · obtain ⟨a, ha, e⟩ := Finset.mem_image.1 h
          cases e
          exact Finset.mem_image.2 ⟨inl a, by simpa using ha, rfl⟩
        · obtain ⟨b, hb, e⟩ := Finset.mem_image.1 h
          rcases b with b | b | b <;> cases e
          exact Finset.mem_image.2 ⟨_, by simpa using hb, rfl⟩)]
    exact congrArg Multiset.sum (Multiset.map_congr rfl fun r _ =>
      (Finset.card_image_of_injective _ fun a b h => by simpa using h).symm)
  have sumT : (f₀.map fun r => r.2.boundary.toRight.toLeft.card).sum = AT.card := by
    rw [← sum_card_eq_card f₀ (fun r => r.2.boundary.toRight.toLeft.image (Sigma.mk r.1)) AT
      (fun r hr c hc => by
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hc
        simp only [hAT, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hsub r hr _ (Finset.mem_image.2 ⟨inr (inl a), by simpa using ha, rfl⟩))
      (fun c hc => by
        obtain ⟨i, c⟩ := c
        refine Eq.trans (Multiset.countP_congr rfl fun r _ => propext ⟨fun h => ?_, fun h => ?_⟩)
          (hcount i (inr (inl c)) (by simpa [hAT, holeLabel] using hc))
        · obtain ⟨a, ha, e⟩ := Finset.mem_image.1 h
          cases e
          exact Finset.mem_image.2 ⟨inr (inl a), by simpa using ha, rfl⟩
        · obtain ⟨b, hb, e⟩ := Finset.mem_image.1 h
          rcases b with b | b | b <;> cases e
          exact Finset.mem_image.2 ⟨_, by simpa using hb, rfl⟩)]
    exact congrArg Multiset.sum (Multiset.map_congr rfl fun r _ =>
      (Finset.card_image_of_injective _ fun a b h => by simpa using h).symm)
  -- the walls on the holes
  have hinner : ∀ x ∈ W \ rimPoints k l, ∃ i j, inl ⟨i, j⟩ = x := by
    rintro (⟨i, j⟩ | o) hx
    · exact ⟨i, j, rfl⟩
    · exact absurd (mem_rimPoints.2 ⟨o, rfl⟩) (Finset.mem_sdiff.1 hx).2
  have hwallmem : ∀ r ∈ f₀, ∀ j ∈ walls r.2, inl ⟨r.1, j⟩ ∈ W \ rimPoints k l := by
    intro r hr j hj
    refine Finset.mem_sdiff.2 ⟨(hW _).2 (hsub r hr _
      (Finset.mem_image.2 ⟨inr (inr j), by simpa [walls] using hj, rfl⟩)), ?_⟩
    simp [mem_rimPoints]
  have sumN : (f₀.map fun r => (walls r.2).card).sum = (W \ rimPoints k l).card := by
    rw [← sum_card_eq_card f₀ (fun r => (walls r.2).image fun j => (inl ⟨r.1, j⟩ : Point k l))
      (W \ rimPoints k l)
      (fun r hr x hx => by
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
        exact hwallmem r hr j hj)
      (fun x hx => by
        obtain ⟨i, j, rfl⟩ := hinner x hx
        refine Eq.trans (Multiset.countP_congr rfl fun r _ => propext ⟨fun h => ?_, fun h => ?_⟩)
          (hcount i (inr (inr j)) ((hW _).1 (Finset.mem_sdiff.1 hx).1))
        · obtain ⟨a, ha, e⟩ := Finset.mem_image.1 h
          cases e
          exact Finset.mem_image.2 ⟨inr (inr a), by simpa [walls] using ha, rfl⟩
        · obtain ⟨b, hb, e⟩ := Finset.mem_image.1 h
          rcases b with b | b | b <;> cases e
          exact Finset.mem_image.2 ⟨_, by simpa [walls] using hb, rfl⟩)]
    exact congrArg Multiset.sum (Multiset.map_congr rfl fun r _ =>
      (Finset.card_image_of_injective _ fun a b h => by simpa using h).symm)
  have sumO : (f₀.map fun r => ((walls r.2).image (closureUnder (S r.1).arc (T r.1).arc)).card).sum
      = orbitCount [holePartner S, holePartner T] (W \ rimPoints k l) := by
    rw [orbitCount, ← sum_card_eq_card f₀ (fun r => (walls r.2).image fun j =>
      orbitSet [holePartner S, holePartner T] (inl ⟨r.1, j⟩ : Point k l))
      ((W \ rimPoints k l).image (orbitSet [holePartner S, holePartner T]))
      (fun r hr c hc => by
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hc
        exact Finset.mem_image_of_mem _ (hwallmem r hr j hj))
      (fun c hc => by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hc
        obtain ⟨i, j, rfl⟩ := hinner x hx
        refine Eq.trans (Multiset.countP_congr rfl fun r hr => propext ⟨fun h => ?_, fun h => ?_⟩)
          (hcount i (inr (inr j)) ((hW _).1 (Finset.mem_sdiff.1 hx).1))
        · obtain ⟨a, ha, e⟩ := Finset.mem_image.1 h
          obtain ⟨i', p⟩ := r
          have hl := holeCircle_eq (S := S) (T := T) (orbitSet_eq_iff.1 e)
          simp only [holeCircle, Sum.elim_inl, inl.injEq, Sigma.mk.injEq] at hl
          obtain ⟨rfl, hl⟩ := hl
          have hl := eq_of_heq hl
          obtain ⟨hcl, -⟩ := (f i').isSurface p
            (mem_holeFamily.1 (Multiset.mem_of_le hf₀ hr))
          have hj : j ∈ walls p := by
            refine orbitSet_subset (l := [(S i').arc, (T i').arc]) (fun σ hσ b => ?_) ha ?_
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
              rcases hσ with rfl | rfl
              · exact ⟨fun h => by simpa [Smoothing.arc_arc] using (hcl _ h).1,
                  fun h => (hcl b h).1⟩
              · exact ⟨fun h => by simpa [Smoothing.arc_arc] using (hcl _ h).2,
                  fun h => (hcl b h).2⟩
            · rw [Cobordism.orbitSet_pair, hl, ← Cobordism.orbitSet_pair]
              exact mem_orbitSet_self
          exact Finset.mem_image.2 ⟨inr (inr j), by simpa [walls] using hj, rfl⟩
        · obtain ⟨b, hb, e⟩ := Finset.mem_image.1 h
          rcases b with b | b | b <;> cases e
          exact Finset.mem_image.2 ⟨_, by simpa [walls] using hb, rfl⟩)]
    exact congrArg Multiset.sum (Multiset.map_congr rfl fun r _ => le_antisymm
      (Cobordism.card_image_le_of_factors _ fun a b h => orbitSet_inl_iff.1 h)
      (Cobordism.card_image_le_of_factors _ fun a b h => orbitSet_inl_iff.2 h))
  -- the rim
  have hRW : (W ∩ rimPoints k l) = ({o | inr o ∈ W} : Finset (Fin l)).image inr := by
    ext x
    simp only [Finset.mem_inter, mem_rimPoints, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hx, o, rfl⟩
      exact ⟨o, hx, rfl⟩
    · rintro ⟨o, ho, rfl⟩
      exact ⟨ho, o, rfl⟩
  have hclo : ∀ a b : Fin l, orbitSet [D.rimPartner S, D.rimPartner T] (inr a) =
        orbitSet [D.rimPartner S, D.rimPartner T] (inr b) ↔
      closureUnder (D.fillSmoothing S).arc (D.fillSmoothing T).arc a =
        closureUnder (D.fillSmoothing S).arc (D.fillSmoothing T).arc b := by
    intro a b
    rw [← Cobordism.orbitSet_pair, orbitSet_eq_iff, orbitSet_eq_iff]
    constructor
    · intro h
      let π : Point k l → Fin l := Sum.elim (fun _ => a) id
      suffices ∀ x y, Relation.EqvGen (Step [D.rimPartner S, D.rimPartner T]) x y →
          ((∃ o, x = inr o) ↔ ∃ o, y = inr o) ∧
            Relation.EqvGen (Step [(D.fillSmoothing S).arc, (D.fillSmoothing T).arc])
              (π x) (π y) from
        (this _ _ h).2
      intro x y h
      induction h with
      | rel x y h =>
        obtain ⟨σ, hσ, rfl⟩ := h
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
        rcases x with x | o
        · rcases hσ with rfl | rfl <;> exact ⟨Iff.rfl, .refl _⟩
        · rcases hσ with rfl | rfl
          · exact ⟨⟨fun _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩⟩, .rel _ _ ⟨_, by simp, rfl⟩⟩
          · exact ⟨⟨fun _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩⟩, .rel _ _ ⟨_, List.mem_cons_of_mem _
              List.mem_cons_self, rfl⟩⟩
      | refl => exact ⟨Iff.rfl, .refl _⟩
      | symm _ _ _ ih => exact ⟨ih.1.symm, .symm _ _ ih.2⟩
      | trans _ _ _ _ _ ih ih' => exact ⟨ih.1.trans ih'.1, .trans _ _ _ ih.2 ih'.2⟩
    · intro h
      induction h with
      | rel a b h =>
        obtain ⟨σ, hσ, rfl⟩ := h
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
        rcases hσ with rfl | rfl
        · exact .rel _ _ ⟨D.rimPartner S, by simp, rfl⟩
        · exact .rel _ _ ⟨D.rimPartner T, by simp, rfl⟩
      | refl => exact .refl _
      | symm _ _ _ ih => exact .symm _ _ ih
      | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'
  have hO : orbitCount [D.rimPartner S, D.rimPartner T] (W ∩ rimPoints k l) =
      (({o | inr o ∈ W} : Finset (Fin l)).image
        (closureUnder (D.fillSmoothing S).arc (D.fillSmoothing T).arc)).card := by
    rw [orbitCount, hRW, Finset.image_image]
    exact le_antisymm (Cobordism.card_image_le_of_factors _ fun a b h => (hclo a b).2 h)
      (Cobordism.card_image_le_of_factors _ fun a b h => (hclo a b).1 h)
  -- the genus of the glued surface
  obtain ⟨col, hcol, hcol'⟩ := D.exists_colour S T
  obtain ⟨g₃, hg₃⟩ := exists_genus_two_fillings (W := W) D.arc_arc hcol (D.pairsRim S)
    (D.pairsRim T) (hcol' S (by simp)).1 (hcol' S (by simp)).2 (hcol' T (by simp)).1
    (hcol' T (by simp)).2 (fun x => D.arc_mem_componentPoints hQ)
    (fun x hx => (D.holePartner_mem_componentPoints hQ hx).1)
    (fun x hx => (D.holePartner_mem_componentPoints hQ hx).2)
    (fun x => D.rimPartner_mem_componentPoints hQ (.inl rfl))
    (fun x => D.rimPartner_mem_componentPoints hQ (.inr rfl))
  rw [hO, ← D.card_loops LS (fun C x hx => by
      simpa [hLS] using D.loopAtom_mem_iff_left hQ hx),
    ← D.card_loops LT (fun C x hx => by simpa [hLT] using D.loopAtom_mem_iff_right hQ hx)] at hg₃
  -- connectedness
  have hν := hconn (D.nodeOf S T)
  have hnodes : AS.card + AT.card + AF.card +
      orbitCount [holePartner S, holePartner T, D.arc] W ≤
        (Q.boundary.image (D.nodeOf S T)).card := by
    refine le_of_eq_of_le ?_ (Finset.card_le_card
      (s := (AS.disjSum (AT.disjSum AF)).disjSum
        (W.image (orbitSet [holePartner S, holePartner T, D.arc]))) ?_)
    · simp [Finset.card_disjSum, orbitCount, add_assoc]
    intro v hv
    rcases v with (c | c | c) | P
    all_goals simp only [Finset.inl_mem_disjSum, Finset.inr_mem_disjSum, Finset.mem_image] at hv
    · exact Finset.mem_image.2 ⟨_, by simpa [hAS] using hv, rfl⟩
    · exact Finset.mem_image.2 ⟨_, by simpa [hAT] using hv, rfl⟩
    · exact Finset.mem_image.2 ⟨_, by simpa [hAF] using hv, rfl⟩
    · obtain ⟨x, hx, rfl⟩ := hv
      exact Finset.mem_image.2 ⟨_, (hW x).1 hx, D.nodeOf_pointLabel x⟩
  have hsumν : ((f₀.map D.liftPiece + P₀).map fun p => (p.boundary.image (D.nodeOf S T)).card).sum ≤
      (f₀.map fun r => boundaryCircles r.2).sum + Multiset.card P₀ := by
    rw [Multiset.map_add, Multiset.sum_add, Multiset.map_map]
    refine Nat.add_le_add (Multiset.sum_map_le_sum_map _ _ fun r _ =>
      D.card_image_nodeOf_liftPiece_le r) ?_
    refine (Multiset.sum_map_le_sum_map _ (fun _ => 1) fun p hp =>
      D.card_image_nodeOf_le_one (Multiset.mem_of_le hP₀ hp)).trans (by simp)
  have hB : (f₀.map fun r => boundaryCircles r.2).sum = AS.card + AT.card +
      orbitCount [holePartner S, holePartner T] (W \ rimPoints k l) := by
    rw [← sumS, ← sumT, ← sumO, ← Multiset.sum_map_add, ← Multiset.sum_map_add]
    exact congrArg Multiset.sum (Multiset.map_congr rfl fun r _ => rfl)
  -- the degree
  choose! g hg using fun (r : Σ i, ComponentData (Atom (S i) (T i))) (hr : r ∈ f₀) =>
    ((f r.1).isSurface r.2 (mem_holeFamily.1 (Multiset.mem_of_le hf₀ hr))).2
  have hdeg : 2 * Q.degree + ((W \ rimPoints k l).card : ℤ) + 4 * ((f₀.map g).sum : ℕ) +
      2 * ((f₀.map fun r => boundaryCircles r.2).sum : ℕ) = 4 * (Multiset.card f₀ : ℤ) := by
    have h₀ : P₀.sum.degree = 0 := by
      rw [Cobordism.degree_sum]
      refine Multiset.sum_eq_zero fun z hz => ?_
      obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hz
      rcases D.mem_joiningPieces.1 (Multiset.mem_of_le hP₀ hp) with
        ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
    rw [← hPsum, Multiset.sum_add, add_degree, h₀, add_zero, Cobordism.degree_sum,
      Multiset.map_map, ← sumN]
    clear hPsum hPle hPcount hsub hone hcount sumS sumT sumN sumO hwallmem hconn hν hsumν hB hf₀
    induction f₀ using Multiset.induction with
    | empty => simp
    | cons r F ih =>
      have h₁ := hg r (Multiset.mem_cons_self _ _)
      have h₂ := ih fun r' hr' => hg r' (Multiset.mem_cons_of_mem hr')
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Function.comp_apply,
        liftPiece, map_degree, Nat.cast_add, Nat.cast_one] at h₂ ⊢
      linarith
  have hWcard := Finset.card_sdiff_add_card_inter W (rimPoints k l)
  have hRcard : (W ∩ rimPoints k l).card = ({o | inr o ∈ W} : Finset (Fin l)).card := by
    rw [hRW, Finset.card_image_of_injective _ inr_injective]
  rw [boundaryCircles, hleft, hright, hrim, comap_degree]
  rw [Multiset.card_add, Multiset.card_map] at hν
  refine ⟨(f₀.map g).sum + g₃ + (orbitCount [holePartner S, holePartner T] (W \ rimPoints k l) + 1 -
    (orbitCount [holePartner S, holePartner T, D.arc] W + AF.card + Multiset.card f₀)), ?_⟩
  omega

end Canon.ArcCode
