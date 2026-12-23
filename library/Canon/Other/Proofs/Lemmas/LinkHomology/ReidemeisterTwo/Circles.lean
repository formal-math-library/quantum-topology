import Canon.Other.Proofs.Lemmas.LinkHomology.ReidemeisterTwo.Bigon
import Canon.Other.Proofs.LinkHomology.Khovanov.ReidemeisterII

/-!
# The circles of the states at a second Reidemeister move

At the two new crossings of the move one mixed resolution cuts off the bigon as a small circle.
Off the bigon it has the circles of the other two resolutions next to it in the cube, and the
circles of the remaining resolution are those of the diagram before the move.
-/

namespace Canon.LinkHomology.ReidemeisterTwoData

open UnorientedDiagram

variable {D D' : LinkDiagram} (M : ReidemeisterTwoData D D')

theorem mem_range_old (c : Fin D'.numCrossings) :
    c ∈ Set.range M.old ↔ c ∉ ({M.crossingA, M.crossingB} : Finset _) :=
  M.isErasure.mem_range c

theorem old_ne_crossingA (c : Fin D.numCrossings) : M.old c ≠ M.crossingA := fun h => by
  have := M.isErasure.apply_not_mem c
  exact this (Finset.mem_insert.2 (Or.inl h))

theorem old_ne_crossingB (c : Fin D.numCrossings) : M.old c ≠ M.crossingB := fun h => by
  have := M.isErasure.apply_not_mem c
  exact this (Finset.mem_insert.2 (Or.inr (Finset.mem_singleton.2 h)))

theorem crossingA_ne_crossingB : M.crossingA ≠ M.crossingB := M.isBigon.1

theorem crossingA_lt_crossingB : M.crossingA < M.crossingB := by
  show D.numCrossings + 0 < D.numCrossings + 1
  omega

theorem old_lt_crossingA (c : Fin D.numCrossings) : M.old c < M.crossingA := by
  show (c : ℕ) < D.numCrossings + 0
  omega

theorem old_injective : Function.Injective M.old := M.isErasure.injective

theorem exists_old_of_ne {c : Fin D'.numCrossings} (ha : c ≠ M.crossingA)
    (hb : c ≠ M.crossingB) : ∃ c₀, M.old c₀ = c :=
  (M.mem_range_old c).2 (by simp [ha, hb])

theorem t_even : (M.t : ℕ) % 2 = 0 := M.isBigon.2.2.2.symm.trans M.s_even

theorem edge_s : D'.edge (M.crossingA, M.s) = (M.crossingB, M.t) := M.isBigon.2.1

theorem edge_s_add_three : D'.edge (M.crossingA, M.s + 3) = (M.crossingB, M.t + 1) :=
  M.isBigon.2.2.1

theorem edge_t : D'.edge (M.crossingB, M.t) = (M.crossingA, M.s) := by
  rw [← M.edge_s, D'.edge_edge]

theorem edge_t_add_one : D'.edge (M.crossingB, M.t + 1) = (M.crossingA, M.s + 3) := by
  rw [← M.edge_s_add_three, D'.edge_edge]

/-- At an even slot the `A`-smoothing joins with the next slot and the `B`-smoothing with the one
before. -/
theorem smoothPartner_even {D : UnorientedDiagram} (B : Finset (Fin D.numCrossings))
    (c : Fin D.numCrossings) {u : Fin 4} (hu : (u : ℕ) % 2 = 0) :
    (c ∈ B →
      D.smoothPartner B (c, u) = (c, u + 3) ∧ D.smoothPartner B (c, u + 1) = (c, u + 2) ∧
      D.smoothPartner B (c, u + 2) = (c, u + 1) ∧ D.smoothPartner B (c, u + 3) = (c, u)) ∧
    (c ∉ B →
      D.smoothPartner B (c, u) = (c, u + 1) ∧ D.smoothPartner B (c, u + 1) = (c, u) ∧
      D.smoothPartner B (c, u + 2) = (c, u + 3) ∧ D.smoothPartner B (c, u + 3) = (c, u + 2)) := by
  constructor <;> intro h <;> simp only [smoothPartner, h, if_true, if_false, Prod.mk.injEq,
    true_and] <;> fin_cases u <;> simp at hu ⊢

theorem even_slot_eq {u : Fin 4} (hu : (u : ℕ) % 2 = 0) :
    u = 0 ∧ u + 2 = 2 ∨ u = 2 ∧ u + 2 = 0 := by
  revert u; decide

/-- A slot on one of the two sides of the bigon. -/
def IsInner (x : Fin D'.numCrossings × Fin 4) : Prop :=
  x = (M.crossingA, M.s) ∨ x = (M.crossingA, M.s + 3) ∨ x = (M.crossingB, M.t) ∨
    x = (M.crossingB, M.t + 1)

theorem not_isInner_old (c : Fin D.numCrossings) (u : Fin 4) : ¬ M.IsInner (M.old c, u) := by
  rintro (h | h | h | h)
  exacts [M.old_ne_crossingA c (congrArg Prod.fst h), M.old_ne_crossingA c (congrArg Prod.fst h),
    M.old_ne_crossingB c (congrArg Prod.fst h), M.old_ne_crossingB c (congrArg Prod.fst h)]

theorem isInner_crossingA_iff (u : Fin 4) :
    M.IsInner (M.crossingA, u) ↔ u = M.s ∨ u = M.s + 3 := by
  simp [IsInner, M.crossingA_ne_crossingB]

theorem isInner_crossingB_iff (u : Fin 4) :
    M.IsInner (M.crossingB, u) ↔ u = M.t ∨ u = M.t + 1 := by
  simp [IsInner, M.crossingA_ne_crossingB.symm]

theorem not_isInner_a₁ : ¬ M.IsInner (M.crossingA, M.s + 1) := by
  rw [M.isInner_crossingA_iff]
  generalize M.s = u
  revert u; decide

theorem not_isInner_a₂ : ¬ M.IsInner (M.crossingA, M.s + 2) := by
  rw [M.isInner_crossingA_iff]
  generalize M.s = u
  revert u; decide

theorem not_isInner_b₂ : ¬ M.IsInner (M.crossingB, M.t + 2) := by
  rw [M.isInner_crossingB_iff]
  generalize M.t = u
  revert u; decide

/-- The small circle: with the `1`-smoothing at `a` and the `0`-smoothing at `b` the sides of the
bigon form a circle by themselves. -/
theorem stateSetoid_small {B : Finset (Fin D'.numCrossings)} (ha : M.crossingA ∈ B)
    (hb : M.crossingB ∉ B) {x : Fin D'.numCrossings × Fin 4} :
    D'.stateSetoid B (M.crossingA, M.s) x ↔ M.IsInner x := by
  have pa := (smoothPartner_even B M.crossingA M.s_even).1 ha
  have pb := (smoothPartner_even B M.crossingB M.t_even).2 hb
  constructor
  · intro h
    have hclosed : ∀ y z, D'.stateSetoid B y z → (M.IsInner y ↔ M.IsInner z) := by
      intro y z hyz
      have step : ∀ w, M.IsInner w → M.IsInner (D'.edge w) ∧ M.IsInner (D'.smoothPartner B w) := by
        rintro w (rfl | rfl | rfl | rfl)
        · rw [M.edge_s, pa.1]; simp [IsInner]
        · rw [M.edge_s_add_three, pa.2.2.2]; simp [IsInner]
        · rw [M.edge_t, pb.1]; simp [IsInner]
        · rw [M.edge_t_add_one, pb.2.1]; simp [IsInner]
      induction hyz with
      | rel y z r =>
        rcases r with rfl | rfl
        · exact ⟨fun hy => (step y hy).1, fun hz => D'.edge_edge y ▸ (step _ hz).1⟩
        · exact ⟨fun hy => (step y hy).2,
            fun hz => D'.smoothPartner_involutive B y ▸ (step _ hz).2⟩
      | refl y => rfl
      | symm y z _ ih => exact ih.symm
      | trans y z w _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    exact (hclosed _ _ h).1 (Or.inl rfl)
  · rintro (rfl | rfl | rfl | rfl)
    · exact .refl _
    · exact .rel _ _ (Or.inr pa.1)
    · exact .rel _ _ (Or.inl M.edge_s)
    · exact .trans _ _ _ (.rel _ _ (Or.inr pa.1)) (.rel _ _ (Or.inl M.edge_s_add_three))

theorem stateSetoid_small_left {B : Finset (Fin D'.numCrossings)} (ha : M.crossingA ∈ B)
    (hb : M.crossingB ∉ B) {x y : Fin D'.numCrossings × Fin 4} (hx : M.IsInner x) :
    D'.stateSetoid B x y ↔ M.IsInner y := by
  rw [← M.stateSetoid_small ha hb]
  have hx' := (M.stateSetoid_small ha hb).2 hx
  exact ⟨fun h => .trans _ _ _ hx' h, fun h => .trans _ _ _ (.symm _ _ hx') h⟩

/-- With the `0`-smoothing at `b`, changing `a` from the `1`- to the `0`-smoothing merges the small
circle into another one. -/
theorem isMerge_crossingA (hD' : D'.IsPlanar) {B : Finset (Fin D'.numCrossings)}
    (ha : M.crossingA ∉ B) (hb : M.crossingB ∉ B) :
    IsMerge (D'.stateSetoid (insert M.crossingA B)) (D'.stateSetoid B)
      (M.crossingA, M.s) (M.crossingA, M.s + 2) := by
  have hsep : ¬ D'.stateSetoid (insert M.crossingA B)
      (M.crossingA, M.s) (M.crossingA, M.s + 2) := by
    rw [M.stateSetoid_small (Finset.mem_insert_self _ _)
      (by simp [hb, M.crossingA_ne_crossingB.symm])]
    exact M.not_isInner_a₂
  have hm := hD'.isMerge_or_isMerge ha
  rcases even_slot_eq M.s_even with ⟨h₀, h₂⟩ | ⟨h₀, h₂⟩ <;> rw [h₂] at hsep ⊢ <;> rw [h₀] at hsep ⊢
  · exact (hm.resolve_left fun h => hsep (h.2.rel)).2
  · exact ((hm.resolve_left fun h => hsep (.symm _ _ h.2.rel)).2).symm

/-- With the `1`-smoothing at `a`, changing `b` from the `0`- to the `1`-smoothing merges the
small circle into another one. -/
theorem isMerge_crossingB (hD' : D'.IsPlanar) {B : Finset (Fin D'.numCrossings)}
    (ha : M.crossingA ∈ B) (hb : M.crossingB ∉ B) :
    IsMerge (D'.stateSetoid B) (D'.stateSetoid (insert M.crossingB B))
      (M.crossingB, M.t) (M.crossingB, M.t + 2) := by
  have hsep : ¬ D'.stateSetoid B (M.crossingB, M.t) (M.crossingB, M.t + 2) := by
    rw [M.stateSetoid_small_left ha hb (by simp [IsInner])]
    exact M.not_isInner_b₂
  have hm := hD'.isMerge_or_isMerge hb
  rcases even_slot_eq M.t_even with ⟨h₀, h₂⟩ | ⟨h₀, h₂⟩ <;> rw [h₂] at hsep ⊢ <;> rw [h₀] at hsep ⊢
  · exact (hm.resolve_right fun h => hsep h.1).2
  · exact ((hm.resolve_right fun h => hsep (.symm _ _ h.1)).2).symm

/-- A point on one of the two sides of the bigon. -/
def IsInnerPoint (p : MarkedPoint D'.toUnorientedDiagram) : Prop :=
  ∃ x, p = .inl x ∧ M.IsInner x

theorem markedCircle_small {B : Finset (Fin D'.numCrossings)} (ha : M.crossingA ∈ B)
    (hb : M.crossingB ∉ B) {p : MarkedPoint D'.toUnorientedDiagram} :
    markedCircle p B = markedCircle (.inl (M.crossingA, M.s)) B ↔ M.IsInnerPoint p := by
  rcases p with x | i
  · rw [markedCircle_inl_eq_iff]
    refine Iff.trans ⟨fun h => .symm _ _ h, fun h => .symm _ _ h⟩ ?_
    refine (M.stateSetoid_small ha hb).trans ?_
    simp [IsInnerPoint]
  · simp [IsInnerPoint, markedCircle_inr_ne_inl]

theorem markedCircle_eq_of_isMerge {D : UnorientedDiagram} {B B' : Finset (Fin D.numCrossings)}
    {p q : Fin D.numCrossings × Fin 4} (h : IsMerge (D.stateSetoid B) (D.stateSetoid B') p q)
    {x y : MarkedPoint D} (hx : markedCircle x B ≠ markedCircle (.inl p) B)
    (hy : markedCircle y B ≠ markedCircle (.inl p) B) :
    markedCircle x B = markedCircle y B ↔ markedCircle x B' = markedCircle y B' := by
  rcases x with x | i
  · rcases y with y | j
    · rw [Ne, markedCircle_inl_eq_iff] at hx hy
      rw [markedCircle_inl_eq_iff, markedCircle_inl_eq_iff, h.rel_iff]
      refine ⟨Or.inl, ?_⟩
      rintro (h' | ⟨h₁, h₂⟩)
      · exact h'
      · exact .trans _ _ _ (h₁.resolve_left hx) (.symm _ _ (h₂.resolve_left hy))
    · simp [(markedCircle_inr_ne_inl _ _ _).symm]
  · rw [markedCircle_inr_eq_iff, markedCircle_inr_eq_iff]

/-- Off the bigon the resolutions `00` and `10` have the same circles. -/
theorem markedCircle_iff₀₀ (hD' : D'.IsPlanar) {B : Finset (Fin D'.numCrossings)}
    (ha : M.crossingA ∉ B) (hb : M.crossingB ∉ B) {p q : MarkedPoint D'.toUnorientedDiagram}
    (hp : ¬ M.IsInnerPoint p) (hq : ¬ M.IsInnerPoint q) :
    markedCircle p (insert M.crossingA B) = markedCircle q (insert M.crossingA B) ↔
      markedCircle p B = markedCircle q B := by
  have hb' : M.crossingB ∉ insert M.crossingA B := by simp [hb, M.crossingA_ne_crossingB.symm]
  exact markedCircle_eq_of_isMerge (M.isMerge_crossingA hD' ha hb)
    (fun h => hp ((M.markedCircle_small (Finset.mem_insert_self _ _) hb').1 h))
    (fun h => hq ((M.markedCircle_small (Finset.mem_insert_self _ _) hb').1 h))

/-- Off the bigon the resolutions `10` and `11` have the same circles. -/
theorem markedCircle_iff₁₁ (hD' : D'.IsPlanar) {B : Finset (Fin D'.numCrossings)}
    (ha : M.crossingA ∈ B) (hb : M.crossingB ∉ B) {p q : MarkedPoint D'.toUnorientedDiagram}
    (hp : ¬ M.IsInnerPoint p) (hq : ¬ M.IsInnerPoint q) :
    markedCircle p B = markedCircle q B ↔
      markedCircle p (insert M.crossingB B) = markedCircle q (insert M.crossingB B) := by
  have hsmall : markedCircle (.inl (M.crossingB, M.t)) B =
      markedCircle (.inl (M.crossingA, M.s)) B :=
    (M.markedCircle_small ha hb).2 ⟨_, rfl, by simp [IsInner]⟩
  exact markedCircle_eq_of_isMerge (M.isMerge_crossingB hD' ha hb)
    (fun h => hp ((M.markedCircle_small ha hb).1 (h.trans hsmall)))
    (fun h => hq ((M.markedCircle_small ha hb).1 (h.trans hsmall)))

open Classical in
/-- Moves a point of the bigon to a point off it on the same circle of the resolution `00`. -/
noncomputable def retractA (p : MarkedPoint D'.toUnorientedDiagram) :
    MarkedPoint D'.toUnorientedDiagram :=
  if M.IsInnerPoint p then .inl (M.crossingA, M.s + 1) else p

open Classical in
/-- Moves a point of the bigon to a point off it on the same circle of the resolution `11`. -/
noncomputable def retractB (p : MarkedPoint D'.toUnorientedDiagram) :
    MarkedPoint D'.toUnorientedDiagram :=
  if M.IsInnerPoint p then .inl (M.crossingB, M.t + 2) else p

theorem retractA_of_not {p : MarkedPoint D'.toUnorientedDiagram} (hp : ¬ M.IsInnerPoint p) :
    M.retractA p = p := if_neg hp

theorem retractB_of_not {p : MarkedPoint D'.toUnorientedDiagram} (hp : ¬ M.IsInnerPoint p) :
    M.retractB p = p := if_neg hp

theorem retractA_not_inner (p : MarkedPoint D'.toUnorientedDiagram) :
    ¬ M.IsInnerPoint (M.retractA p) := by
  by_cases hp : M.IsInnerPoint p
  · rw [retractA, if_pos hp]
    rintro ⟨x, hx, h⟩
    exact M.not_isInner_a₁ (Sum.inl.inj hx ▸ h)
  · rwa [retractA, if_neg hp]

theorem retractB_not_inner (p : MarkedPoint D'.toUnorientedDiagram) :
    ¬ M.IsInnerPoint (M.retractB p) := by
  by_cases hp : M.IsInnerPoint p
  · rw [retractB, if_pos hp]
    rintro ⟨x, hx, h⟩
    exact M.not_isInner_b₂ (Sum.inl.inj hx ▸ h)
  · rwa [retractB, if_neg hp]

theorem markedCircle_retractA {B : Finset (Fin D'.numCrossings)} (ha : M.crossingA ∉ B)
    (hb : M.crossingB ∉ B) (p : MarkedPoint D'.toUnorientedDiagram) :
    markedCircle (M.retractA p) B = markedCircle p B := by
  by_cases hp : M.IsInnerPoint p
  · obtain ⟨x, rfl, hx⟩ := hp
    rw [retractA, if_pos ⟨x, rfl, hx⟩, markedCircle_inl_eq_iff]
    have pa := (smoothPartner_even B M.crossingA M.s_even).2 ha
    have pb := (smoothPartner_even B M.crossingB M.t_even).2 hb
    -- the circle runs from `(a, s + 1)` along one side of the bigon and back along the other
    have h₀ : D'.stateSetoid B (M.crossingA, M.s + 1) (M.crossingA, M.s) :=
      .rel _ _ (Or.inr pa.2.1)
    have h₁ : D'.stateSetoid B (M.crossingA, M.s + 1) (M.crossingB, M.t) :=
      .trans _ _ _ h₀ (.rel _ _ (Or.inl M.edge_s))
    have h₂ : D'.stateSetoid B (M.crossingA, M.s + 1) (M.crossingB, M.t + 1) :=
      .trans _ _ _ h₁ (.rel _ _ (Or.inr pb.1))
    have h₃ : D'.stateSetoid B (M.crossingA, M.s + 1) (M.crossingA, M.s + 3) :=
      .trans _ _ _ h₂ (.rel _ _ (Or.inl M.edge_t_add_one))
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  · rw [retractA, if_neg hp]

theorem markedCircle_retractB {B : Finset (Fin D'.numCrossings)} (ha : M.crossingA ∈ B)
    (hb : M.crossingB ∈ B) (p : MarkedPoint D'.toUnorientedDiagram) :
    markedCircle (M.retractB p) B = markedCircle p B := by
  by_cases hp : M.IsInnerPoint p
  · obtain ⟨x, rfl, hx⟩ := hp
    rw [retractB, if_pos ⟨x, rfl, hx⟩, markedCircle_inl_eq_iff]
    have pa := (smoothPartner_even B M.crossingA M.s_even).1 ha
    have pb := (smoothPartner_even B M.crossingB M.t_even).1 hb
    have h₀ : D'.stateSetoid B (M.crossingB, M.t + 2) (M.crossingB, M.t + 1) :=
      .rel _ _ (Or.inr pb.2.2.1)
    have h₁ : D'.stateSetoid B (M.crossingB, M.t + 2) (M.crossingA, M.s + 3) :=
      .trans _ _ _ h₀ (.rel _ _ (Or.inl M.edge_t_add_one))
    have h₂ : D'.stateSetoid B (M.crossingB, M.t + 2) (M.crossingA, M.s) :=
      .trans _ _ _ h₁ (.rel _ _ (Or.inr pa.2.2.2))
    have h₃ : D'.stateSetoid B (M.crossingB, M.t + 2) (M.crossingB, M.t) :=
      .trans _ _ _ h₂ (.rel _ _ (Or.inl M.edge_s))
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  · rw [retractB, if_neg hp]

/-- The circles of `00` are the circles of `10` other than the small one. -/
theorem circlesAgree_retractA (hD' : D'.IsPlanar) {B : Finset (Fin D'.numCrossings)}
    (ha : M.crossingA ∉ B) (hb : M.crossingB ∉ B) :
    CirclesAgree M.retractA B (insert M.crossingA B) := fun p q => by
  rw [M.markedCircle_iff₀₀ hD' ha hb (M.retractA_not_inner p) (M.retractA_not_inner q),
    M.markedCircle_retractA ha hb, M.markedCircle_retractA ha hb]

/-- The circles of `11` are the circles of `10` other than the small one. -/
theorem circlesAgree_retractB (hD' : D'.IsPlanar) {B : Finset (Fin D'.numCrossings)}
    (ha : M.crossingA ∈ B) (hb : M.crossingB ∉ B) :
    CirclesAgree M.retractB (insert M.crossingB B) B := fun p q => by
  rw [M.markedCircle_iff₁₁ hD' ha hb (M.retractB_not_inner p) (M.retractB_not_inner q),
    M.markedCircle_retractB (Finset.mem_insert_of_mem ha) (Finset.mem_insert_self _ _),
    M.markedCircle_retractB (Finset.mem_insert_of_mem ha) (Finset.mem_insert_self _ _)]

/-- Steps through the two new crossings in the mixed resolution `01`, stopping at the others. -/
def runStep (x : Fin D'.numCrossings × Fin 4) : Fin D'.numCrossings × Fin 4 :=
  D'.bigonStep M.crossingA M.crossingB x

theorem isStopAt_runStep {B : Finset (Fin D'.numCrossings)} (ha : M.crossingA ∉ B)
    (hb : M.crossingB ∈ B) :
    IsStopAt (D'.smoothPartner B) M.runStep (Prod.map M.old (id : Fin 4 → Fin 4)) :=
  isStopAt_bigonStep M.crossingA_ne_crossingB M.isErasure ha hb

/-- The ends of an edge of `D` are joined in `01` through the new crossings alone. -/
theorem runRel_edge (y : Fin D.numCrossings × Fin 4) :
    generatedSetoid D'.edge M.runStep (Prod.map M.old id y) (Prod.map M.old id (D.edge y)) :=
  M.isBigon.bigonStep_rel_edge M.s_even M.isErasure y

/-- The state of `D'` that corresponds to a state of `D` in the resolution `01`. -/
def liftState (B : Finset (Fin D.numCrossings)) : Finset (Fin D'.numCrossings) :=
  B.image M.old ∪ {M.crossingB}

theorem crossingA_not_mem_liftState (B : Finset (Fin D.numCrossings)) :
    M.crossingA ∉ M.liftState B := by
  simp [liftState, M.old_ne_crossingA, M.crossingA_ne_crossingB]

theorem crossingB_mem_liftState (B : Finset (Fin D.numCrossings)) :
    M.crossingB ∈ M.liftState B := by
  simp [liftState]

theorem old_mem_liftState {B : Finset (Fin D.numCrossings)} {c : Fin D.numCrossings} :
    M.old c ∈ M.liftState B ↔ c ∈ B := by
  simp [liftState, M.old_ne_crossingB, M.old_injective.eq_iff]

theorem map_smoothPartner (B : Finset (Fin D.numCrossings)) (y : Fin D.numCrossings × Fin 4) :
    Prod.map M.old id (D.smoothPartner B y) =
      D'.smoothPartner (M.liftState B) (Prod.map M.old id y) := by
  simp [smoothPartner, Prod.map, M.old_mem_liftState]

theorem stateSetoid_old (B : Finset (Fin D.numCrossings)) (x y : Fin D.numCrossings × Fin 4) :
    D'.stateSetoid (M.liftState B) (Prod.map M.old id x) (Prod.map M.old id y) ↔
      D.stateSetoid B x y :=
  (M.isStopAt_runStep (M.crossingA_not_mem_liftState B) (M.crossingB_mem_liftState B)).rel_kept_iff
    M.isErasure.map_injective D'.edge_edge D'.edge_ne (D'.smoothPartner_involutive _)
    (fun z h => by
      obtain ⟨c, u⟩ := z
      revert h
      simp only [smoothPartner]
      split_ifs <;> fin_cases u <;> simp)
    M.runRel_edge D.edge_ne (M.map_smoothPartner B)

/-- A slot of `D'` from which no run through the new crossings reaches an old slot. -/
def IsLost (x : Fin D'.numCrossings × Fin 4) : Prop :=
  ∀ z, ¬ generatedSetoid D'.edge M.runStep x (Prod.map M.old id z)

theorem stateSetoid_of_isLost {B : Finset (Fin D'.numCrossings)} (ha : M.crossingA ∉ B)
    (hb : M.crossingB ∈ B) {x y : Fin D'.numCrossings × Fin 4} (hx : M.IsLost x) :
    D'.stateSetoid B x y ↔ generatedSetoid D'.edge M.runStep x y :=
  ⟨(M.isStopAt_runStep ha hb).rel_of_lost hx, fun h => (M.isStopAt_runStep ha hb).le h⟩

/-- The map of points by which `D` is identified with the resolution `01` of `D'`. -/
def identify : MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram :=
  mapPoint M.old M.freeCircle

theorem isLost_freeCircle {k : Fin D.numFreeCircles} {x : Fin D'.numCrossings × Fin 4}
    (h : M.freeCircle k = .inl x) : M.IsLost x := fun z hz => by
  have hav := (M.freeCircle_range _).1 ⟨k, rfl⟩ z.1 z.2
  refine hav ?_
  rw [h]
  exact (D'.circleThrough_eq_iff _).2 (.symm _ _
    ((M.isStopAt_runStep (by simp [M.crossingA_ne_crossingB])
      (Finset.mem_singleton_self _)).le hz))

/-- Every point of `D'` lies, in every resolution `01`, on the circle of one identified point. -/
theorem exists_identify (q : MarkedPoint D'.toUnorientedDiagram) :
    ∃ p, ∀ B : Finset (Fin D'.numCrossings), M.crossingA ∉ B → M.crossingB ∈ B →
      markedCircle q B = markedCircle (M.identify p) B := by
  have free : (∀ (c : Fin D.numCrossings) (u : Fin 4),
      markedCircle (.inl (M.old c, u)) {M.crossingB} ≠ markedCircle q {M.crossingB}) →
      ∃ k, markedCircle (M.freeCircle k) {M.crossingB} = markedCircle q {M.crossingB} :=
    fun h => (M.freeCircle_range _).2 h
  rcases q with x | i
  · by_cases hx : M.IsLost x
    · have ha : M.crossingA ∉ ({M.crossingB} : Finset (Fin D'.numCrossings)) := by
        simp [M.crossingA_ne_crossingB]
      obtain ⟨k, hk⟩ := free fun c u h => by
        rw [markedCircle_inl_eq_iff] at h
        exact hx (c, u) ((M.stateSetoid_of_isLost ha (Finset.mem_singleton_self _) hx).1
          (.symm _ _ h))
      refine ⟨.inr k, fun B hA hB => ?_⟩
      show markedCircle (.inl x) B = markedCircle (M.freeCircle k) B
      rcases hf : M.freeCircle k with y | i
      · rw [hf, markedCircle_inl_eq_iff] at hk
        rw [markedCircle_inl_eq_iff, M.stateSetoid_of_isLost hA hB hx]
        exact (M.stateSetoid_of_isLost ha (Finset.mem_singleton_self _) hx).1 (.symm _ _ hk)
      · rw [hf] at hk
        exact absurd hk (markedCircle_inr_ne_inl _ _ _)
    · simp only [IsLost, not_forall, not_not] at hx
      obtain ⟨z, hz⟩ := hx
      refine ⟨.inl z, fun B hA hB => ?_⟩
      exact (markedCircle_inl_eq_iff B).2 ((M.isStopAt_runStep hA hB).le hz)
  · obtain ⟨k, hk⟩ := free fun c u => (markedCircle_inr_ne_inl _ _ _).symm
    refine ⟨.inr k, fun B _ _ => ?_⟩
    have : M.freeCircle k = .inr i := (markedCircle_inr_eq_iff _).1 hk.symm
    exact congrArg (fun p => markedCircle p B) this.symm

/-- The circles of a state of `D` are those of the corresponding state in the resolution `01`. -/
theorem circlesAgree_identify (B : Finset (Fin D.numCrossings)) :
    CirclesAgree M.identify B (M.liftState B) := by
  have hA := M.crossingA_not_mem_liftState B
  have hB := M.crossingB_mem_liftState B
  have hA₀ : M.crossingA ∉ ({M.crossingB} : Finset (Fin D'.numCrossings)) := by
    simp [M.crossingA_ne_crossingB]
  have mixed : ∀ k (z : Fin D.numCrossings × Fin 4),
      markedCircle (M.freeCircle k) (M.liftState B) ≠
        markedCircle (.inl (Prod.map M.old id z)) (M.liftState B) := by
    intro k z h
    rcases hf : M.freeCircle k with x | i
    · rw [hf, markedCircle_inl_eq_iff] at h
      exact M.isLost_freeCircle hf z ((M.stateSetoid_of_isLost hA hB (M.isLost_freeCircle hf)).1 h)
    · rw [hf] at h
      exact markedCircle_inr_ne_inl _ _ _ h
  rintro (x | k) (y | l)
  · exact (markedCircle_inl_eq_iff _).trans ((M.stateSetoid_old B x y).trans
      (markedCircle_inl_eq_iff (D := D.toUnorientedDiagram) B).symm)
  · simp only [(markedCircle_inr_ne_inl B _ _).symm, iff_false]
    exact (mixed l x).symm
  · simp only [markedCircle_inr_ne_inl B _ _, iff_false]
    exact mixed k y
  · refine ⟨fun h => congrArg _ (congrArg Sum.inr ?_), fun h => ?_⟩
    · apply M.freeCircle_injective
      change markedCircle (M.freeCircle k) (M.liftState B) =
        markedCircle (M.freeCircle l) (M.liftState B) at h
      show markedCircle (M.freeCircle k) {M.crossingB} = markedCircle (M.freeCircle l) {M.crossingB}
      rcases hf : M.freeCircle k with x | i <;> rcases hg : M.freeCircle l with y | j <;>
        rw [hf, hg] at h
      · rw [markedCircle_inl_eq_iff] at h ⊢
        have hl := M.isLost_freeCircle hf
        exact (M.stateSetoid_of_isLost hA₀ (Finset.mem_singleton_self _) hl).2
          ((M.stateSetoid_of_isLost hA hB hl).1 h)
      · exact absurd h.symm (markedCircle_inr_ne_inl _ _ _)
      · exact absurd h (markedCircle_inr_ne_inl _ _ _)
      · exact congrArg _ ((markedCircle_inr_eq_iff _).1 h).symm
    · have : l = k := Sum.inr.inj ((markedCircle_inr_eq_iff B).1 h)
      subst this
      rfl

end Canon.LinkHomology.ReidemeisterTwoData
