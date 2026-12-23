import Canon.Other.Proofs.Lemmas.LinkHomology.Kink.Circles
import Canon.Other.Proofs.Lemmas.LinkHomology.StateSaddle

/-!
# The generators of a diagram with a curl

A generator of the diagram with a curl is the same as a generator of the diagram without it
together with, if the curl has the `0`-smoothing, a label on the small circle.
-/

namespace Canon

namespace LinkHomology.KhovanovGenerator

variable {D D' : UnorientedDiagram}

/-- The generator `g'` of the diagram with a curl restricts to the generator `g` of the diagram
without it: the old crossings are smoothed alike and corresponding circles carry equal labels. -/
def RestrictsTo (e : Fin D.numCrossings → Fin D'.numCrossings) (a : Fin D'.numCrossings)
    (s : Fin 4) (g' : KhovanovGenerator D') (g : KhovanovGenerator D) : Prop :=
  (∀ c, c ∈ g.state ↔ e c ∈ g'.state) ∧
    (∀ x, g.label (D.circleThrough g.state x) =
      g'.label (D'.circleThrough g'.state (Prod.map e id x))) ∧
    ∀ i : Fin D.numFreeCircles, g.label (.inr i) =
      if h : (i : ℕ) < D'.numFreeCircles then g'.label (.inr ⟨i, h⟩)
      else g'.label (D'.circleThrough g'.state (a, s + 2))

instance (e : Fin D.numCrossings → Fin D'.numCrossings) (a : Fin D'.numCrossings) (s : Fin 4)
    (g' : KhovanovGenerator D') (g : KhovanovGenerator D) : Decidable (RestrictsTo e a s g' g) :=
  inferInstanceAs (Decidable (_ ∧ _))

end LinkHomology.KhovanovGenerator

namespace UnorientedDiagram.IsSplitKink

open LinkHomology KhovanovGenerator

variable {D D' : UnorientedDiagram} {e : Fin D.numCrossings → Fin D'.numCrossings}
  {a : Fin D'.numCrossings} {s : Fin 4}
  {B : Finset (Fin D.numCrossings)} {B' : Finset (Fin D'.numCrossings)}

theorem circleThrough_map_eq_iff (h : D'.IsSplitKink D e a s) (hB : ∀ c, c ∈ B ↔ e c ∈ B')
    {x y : Fin D.numCrossings × Fin 4} :
    D'.circleThrough B' (slotMap e x) = D'.circleThrough B' (slotMap e y) ↔
      D.circleThrough B x = D.circleThrough B y := by
  rw [D'.circleThrough_eq_iff, D.circleThrough_eq_iff, h.stateSetoid_map_iff hB]

theorem circleCode_small (h : D'.IsSplitKink D e a s) (ha : a ∉ B') :
    h.circleCode B B' (a, s) = .inr true := by
  simp [circleCode, ha]

theorem circleCode_arc_loop (h : D'.IsSplitKink D e a s)
    (hloop : D'.edge (a, s + 2) = (a, s + 3)) : h.circleCode B B' (a, s + 2) = .inr false := by
  simp [circleCode, hloop, slot_ne s]

/-- The small circle passes through no old slot. -/
theorem small_ne_map (h : D'.IsSplitKink D e a s) (hB : ∀ c, c ∈ B ↔ e c ∈ B') (ha : a ∉ B')
    (x : Fin D.numCrossings × Fin 4) :
    D'.circleThrough B' (a, s) ≠ D'.circleThrough B' (slotMap e x) := fun he => by
  have := h.circleCode_eq_of_rel hB ((D'.circleThrough_eq_iff B').1 he)
  simp [h.circleCode_small ha, h.circleCode_map] at this

/-- The small circle is not the circle through the arc of the curl. -/
theorem small_ne_arc (h : D'.IsSplitKink D e a s) (hB : ∀ c, c ∈ B ↔ e c ∈ B') (ha : a ∉ B') :
    D'.circleThrough B' (a, s) ≠ D'.circleThrough B' (a, s + 2) := fun he => by
  have := h.circleCode_eq_of_rel hB ((D'.circleThrough_eq_iff B').1 he)
  rw [h.circleCode_small ha] at this
  simp only [circleCode, ne_eq, not_true, dite_false, slot_ne s, or_self, and_false,
    if_false] at this
  split_ifs at this <;> simp at this

/-- An arc of the curl that closes on itself passes through no old slot. -/
theorem arc_ne_map (h : D'.IsSplitKink D e a s) (hB : ∀ c, c ∈ B ↔ e c ∈ B')
    (hloop : D'.edge (a, s + 2) = (a, s + 3)) (x : Fin D.numCrossings × Fin 4) :
    D'.circleThrough B' (a, s + 2) ≠ D'.circleThrough B' (slotMap e x) := fun he => by
  have := h.circleCode_eq_of_rel hB ((D'.circleThrough_eq_iff B').1 he)
  simp [h.circleCode_arc_loop hloop, h.circleCode_map] at this

/-- When the curl has the `1`-smoothing, its loop lies on the circle of its arc. -/
theorem loop_eq_arc (h : D'.IsSplitKink D e a s) (ha : a ∈ B') :
    D'.circleThrough B' (a, s) = D'.circleThrough B' (a, s + 2) := by
  refine (D'.circleThrough_eq_iff B').2 ?_
  exact .trans _ _ _ (.rel _ _ (Or.inl h.edge_loop))
    (.rel _ _ (Or.inr ((h.smoothPartner_curl B').2 ha).2.1))

theorem circleThrough_loop' (h : D'.IsSplitKink D e a s) :
    D'.circleThrough B' (a, s + 1) = D'.circleThrough B' (a, s) :=
  (D'.circleThrough_eq_iff B').2 (.rel _ _ (Or.inl h.edge_loop'))

theorem circleThrough_arc' (h : D'.IsSplitKink D e a s) :
    D'.circleThrough B' (a, s + 3) = D'.circleThrough B' (a, s + 2) :=
  (D'.circleThrough_eq_iff B').2 (.symm _ _ h.arc_joined)

/-- Every circle of a state of the diagram with a curl is an old circle, the small circle, the
arc of the curl closed up, or a free circle. -/
theorem circle_cases (h : D'.IsSplitKink D e a s) (C : D'.Circle B') :
    (∃ x, C = D'.circleThrough B' (slotMap e x)) ∨ (a ∉ B' ∧ C = D'.circleThrough B' (a, s)) ∨
      (D'.edge (a, s + 2) = (a, s + 3) ∧ C = D'.circleThrough B' (a, s + 2)) ∨
      ∃ i, C = .inr i := by
  obtain ⟨z | i, rfl⟩ := D'.circleOf_surjective B' C
  swap
  · exact Or.inr (Or.inr (Or.inr ⟨i, rfl⟩))
  simp only [circleOf, Sum.elim_inl]
  by_cases hz : z.1 = a
  swap
  · obtain ⟨x, rfl⟩ := h.exists_map_eq hz
    exact Or.inl ⟨x, rfl⟩
  obtain ⟨c, u⟩ := z
  subst hz
  have arc : (∃ x, D'.circleThrough B' (c, s + 2) = D'.circleThrough B' (slotMap e x)) ∨
      D'.edge (c, s + 2) = (c, s + 3) := by
    rcases h.edge_arc with hf | ⟨hP, -⟩
    · exact Or.inr hf
    · obtain ⟨x, hx⟩ := h.exists_map_eq hP
      exact Or.inl ⟨x, (D'.circleThrough_eq_iff B').2 (.rel _ _ (Or.inl hx.symm))⟩
  have arc_case : D'.circleThrough B' (c, u) = D'.circleThrough B' (c, s + 2) →
      (∃ x, D'.circleThrough B' (c, u) = D'.circleThrough B' (slotMap e x)) ∨
        (c ∉ B' ∧ D'.circleThrough B' (c, u) = D'.circleThrough B' (c, s)) ∨
        (D'.edge (c, s + 2) = (c, s + 3) ∧
          D'.circleThrough B' (c, u) = D'.circleThrough B' (c, s + 2)) ∨
        ∃ i, D'.circleThrough B' (c, u) = .inr i := by
    intro hu
    rcases arc with ⟨x, hx⟩ | hl
    · exact Or.inl ⟨x, hu.trans hx⟩
    · exact Or.inr (Or.inr (Or.inl ⟨hl, hu⟩))
  rcases slot_cases s u with rfl | rfl | rfl | rfl
  · by_cases hc : c ∈ B'
    · exact arc_case (h.loop_eq_arc hc)
    · exact Or.inr (Or.inl ⟨hc, rfl⟩)
  · by_cases hc : c ∈ B'
    · exact arc_case (h.circleThrough_loop'.trans (h.loop_eq_arc hc))
    · exact Or.inr (Or.inl ⟨hc, h.circleThrough_loop'⟩)
  · exact arc_case rfl
  · exact arc_case h.circleThrough_arc'

/-- The circle of the new state that continues a circle of the old one. -/
noncomputable def mapCircle (_h : D'.IsSplitKink D e a s) (B : Finset (Fin D.numCrossings))
    (B' : Finset (Fin D'.numCrossings)) (C : D.Circle B) : D'.Circle B' :=
  (Function.surjInv (D.circleOf_surjective B) C).elim (fun x => D'.circleThrough B' (slotMap e x))
    fun i => if hi : (i : ℕ) < D'.numFreeCircles then .inr ⟨i, hi⟩
      else D'.circleThrough B' (a, s + 2)

theorem mapCircle_through (h : D'.IsSplitKink D e a s) (hB : ∀ c, c ∈ B ↔ e c ∈ B')
    (x : Fin D.numCrossings × Fin 4) :
    h.mapCircle B B' (D.circleThrough B x) = D'.circleThrough B' (slotMap e x) := by
  have hs := Function.surjInv_eq (D.circleOf_surjective B) (D.circleThrough B x)
  rw [mapCircle]
  generalize Function.surjInv (D.circleOf_surjective B) (D.circleThrough B x) = w at hs
  rcases w with y | i
  · exact (h.circleThrough_map_eq_iff hB).2 hs
  · simp [circleOf, circleThrough] at hs

theorem mapCircle_free (h : D'.IsSplitKink D e a s) (i : Fin D.numFreeCircles) :
    h.mapCircle B B' (.inr i) =
      if hi : (i : ℕ) < D'.numFreeCircles then .inr ⟨i, hi⟩
        else D'.circleThrough B' (a, s + 2) := by
  have hs := Function.surjInv_eq (D.circleOf_surjective B) (Sum.inr i)
  rw [mapCircle]
  generalize Function.surjInv (D.circleOf_surjective B) (Sum.inr i) = w at hs
  rcases w with y | j
  · simp [circleOf, circleThrough] at hs
  · simp only [circleOf, Sum.elim_inr, Sum.inr.injEq] at hs
    subst hs
    rfl

theorem loop_of_not_lt (h : D'.IsSplitKink D e a s) {i : Fin D.numFreeCircles}
    (hi : ¬ (i : ℕ) < D'.numFreeCircles) :
    D'.edge (a, s + 2) = (a, s + 3) ∧ (i : ℕ) = D'.numFreeCircles := by
  have := h.numFreeCircles_eq
  have := i.isLt
  split_ifs at * with hl
  · exact ⟨hl, by omega⟩
  · omega

theorem mapCircle_injective (h : D'.IsSplitKink D e a s) (hB : ∀ c, c ∈ B ↔ e c ∈ B') :
    Function.Injective (h.mapCircle B B') := by
  intro C C' hC
  obtain ⟨x | i, rfl⟩ := D.circleOf_surjective B C <;>
    obtain ⟨y | j, rfl⟩ := D.circleOf_surjective B C' <;>
    simp only [circleOf, Sum.elim_inl, Sum.elim_inr, h.mapCircle_through hB,
      h.mapCircle_free] at hC ⊢
  · exact (h.circleThrough_map_eq_iff hB).1 hC
  · split_ifs at hC with hj
    · simp [circleThrough] at hC
    · exact absurd hC.symm (h.arc_ne_map hB (h.loop_of_not_lt hj).1 x)
  · split_ifs at hC with hi
    · simp [circleThrough] at hC
    · exact absurd hC (h.arc_ne_map hB (h.loop_of_not_lt hi).1 y)
  · split_ifs at hC with hi hj hj
    · simpa [Fin.ext_iff] using hC
    · simp [circleThrough] at hC
    · simp [circleThrough] at hC
    · have := (h.loop_of_not_lt hi).2
      have := (h.loop_of_not_lt hj).2
      exact congrArg Sum.inr (Fin.ext (by omega))

theorem mapCircle_ne_small (h : D'.IsSplitKink D e a s) (hB : ∀ c, c ∈ B ↔ e c ∈ B')
    (ha : a ∉ B') (C : D.Circle B) : h.mapCircle B B' C ≠ D'.circleThrough B' (a, s) := by
  obtain ⟨x | i, rfl⟩ := D.circleOf_surjective B C
  · simp only [circleOf, Sum.elim_inl, h.mapCircle_through hB]
    exact (h.small_ne_map hB ha x).symm
  · simp only [circleOf, Sum.elim_inr, h.mapCircle_free]
    split_ifs with hi
    · simp [circleThrough]
    · exact (h.small_ne_arc hB ha).symm

theorem mapCircle_cases (h : D'.IsSplitKink D e a s) (hB : ∀ c, c ∈ B ↔ e c ∈ B')
    (C' : D'.Circle B') :
    (a ∉ B' ∧ C' = D'.circleThrough B' (a, s)) ∨ ∃ C, h.mapCircle B B' C = C' := by
  rcases h.circle_cases C' with ⟨x, rfl⟩ | hsm | ⟨hl, rfl⟩ | ⟨i, rfl⟩
  · exact Or.inr ⟨_, h.mapCircle_through hB x⟩
  · exact Or.inl hsm
  · have hf := h.numFreeCircles_eq
    rw [if_pos hl] at hf
    exact Or.inr ⟨.inr ⟨D'.numFreeCircles, by omega⟩, by rw [h.mapCircle_free, dif_neg (by simp)]⟩
  · have hf := h.numFreeCircles_eq
    have := i.isLt
    exact Or.inr ⟨.inr ⟨i, by split_ifs at hf <;> omega⟩,
      by rw [h.mapCircle_free, dif_pos i.isLt]⟩

/-- Restricting means that the old crossings are smoothed alike and each old circle has the label of
the circle that continues it. -/
theorem restrictsTo_iff (h : D'.IsSplitKink D e a s) {g' : KhovanovGenerator D'}
    {g : KhovanovGenerator D} :
    RestrictsTo e a s g' g ↔ (∀ c, c ∈ g.state ↔ e c ∈ g'.state) ∧
      ∀ C, g.label C = g'.label (h.mapCircle g.state g'.state C) := by
  constructor
  · rintro ⟨hB, hx, hi⟩
    refine ⟨hB, fun C => ?_⟩
    obtain ⟨x | i, rfl⟩ := D.circleOf_surjective g.state C
    · simp only [circleOf, Sum.elim_inl, h.mapCircle_through hB, hx]
    · simp only [circleOf, Sum.elim_inr, h.mapCircle_free, hi i, apply_dite g'.label]
  · rintro ⟨hB, hC⟩
    refine ⟨hB, fun x => by rw [hC, h.mapCircle_through hB], fun i => ?_⟩
    rw [hC, h.mapCircle_free, apply_dite g'.label]

theorem exists_unique_restrictsTo (h : D'.IsSplitKink D e a s) (g' : KhovanovGenerator D') :
    ∃! g, RestrictsTo e a s g' g := by
  classical
  let B : Finset (Fin D.numCrossings) := Finset.univ.filter fun c => e c ∈ g'.state
  have hB : ∀ c, c ∈ B ↔ e c ∈ g'.state := by simp [B]
  refine ⟨⟨B, fun C => g'.label (h.mapCircle B g'.state C)⟩,
    h.restrictsTo_iff.2 ⟨hB, fun C => rfl⟩, ?_⟩
  rintro ⟨B₁, l₁⟩ h₁
  obtain ⟨hB₁, hl₁⟩ := h.restrictsTo_iff.1 h₁
  obtain rfl : B₁ = B := Finset.ext fun c => (hB₁ c).trans (hB c).symm
  exact congrArg (KhovanovGenerator.mk B) (funext hl₁)

/-- The new generator over an old one with given smoothing of the curl and label of the small
circle. -/
theorem exists_unique_lift (h : D'.IsSplitKink D e a s) (g : KhovanovGenerator D) (b : Bool)
    (l : KhovanovLabel) :
    ∃! g' : KhovanovGenerator D', decide (a ∈ g'.state) = b ∧ RestrictsTo e a s g' g ∧
      (a ∉ g'.state → g'.label (D'.circleThrough g'.state (a, s)) = l) := by
  classical
  let B' : Finset (Fin D'.numCrossings) := g.state.image e ∪ if b then {a} else ∅
  have hB : ∀ c, c ∈ g.state ↔ e c ∈ B' := fun c => by
    cases b <;> simp [B', h.e_injective.eq_iff, h.e_ne c]
  have hb : decide (a ∈ B') = b := by
    have : ∀ c ∈ g.state, e c ≠ a := fun c _ => h.e_ne c
    cases b <;> simp [B'] <;> exact this
  let L : D'.Circle B' → KhovanovLabel := fun C' =>
    if hC : ∃ C, h.mapCircle g.state B' C = C' then g.label hC.choose else l
  have hL : ∀ C, L (h.mapCircle g.state B' C) = g.label C := fun C => by
    have hC : ∃ C₁, h.mapCircle g.state B' C₁ = h.mapCircle g.state B' C := ⟨C, rfl⟩
    simp only [L, dif_pos hC]
    exact congrArg g.label (h.mapCircle_injective hB hC.choose_spec)
  refine ⟨⟨B', L⟩, ⟨hb, h.restrictsTo_iff.2 ⟨hB, fun C => (hL C).symm⟩, fun ha => ?_⟩, ?_⟩
  · have : ¬ ∃ C, h.mapCircle g.state B' C = D'.circleThrough B' (a, s) := fun ⟨C, hC⟩ =>
      h.mapCircle_ne_small hB ha C hC
    simp only [L, dif_neg this]
  · rintro ⟨B₁, L₁⟩ ⟨hb₁, hr, hl⟩
    obtain ⟨hB₁, hC₁⟩ := h.restrictsTo_iff.1 hr
    obtain rfl : B₁ = B' := by
      ext c
      by_cases hc : c = a
      · subst hc; simpa using congrArg (· = true) (hb₁.trans hb.symm)
      · obtain ⟨c, rfl⟩ := h.mem_range_iff.2 hc
        rw [← hB₁, hB]
    refine congrArg (KhovanovGenerator.mk B') (funext fun C' => ?_)
    rcases h.mapCircle_cases hB C' with ⟨ha, rfl⟩ | ⟨C, rfl⟩
    · have : ¬ ∃ C, h.mapCircle g.state B' C = D'.circleThrough B' (a, s) := fun ⟨C, hC⟩ =>
        h.mapCircle_ne_small hB ha C hC
      simp only [L, dif_neg this]
      exact hl ha
    · rw [hL]
      exact (hC₁ C).symm

end UnorientedDiagram.IsSplitKink

end Canon
