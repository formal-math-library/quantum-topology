import Canon.Other.Proofs.LinkHomology.Khovanov.ReidemeisterI
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister

/-!
# The circles of a diagram with a curl

When a curl with the loop between two slots of one arc of the `0`-smoothing is erased, every
circle through an old slot stays one circle, the loop is a circle of its own in the
`0`-resolution, and the arc of the curl either continues an old edge or was a free circle.
-/

namespace Canon

namespace UnorientedDiagram

/-- The slots of the old crossings among those of the new diagram. -/
abbrev slotMap {n m : ℕ} (e : Fin n → Fin m) : Fin n × Fin 4 → Fin m × Fin 4 := Prod.map e id

namespace IsSplitKink

variable {D D' : UnorientedDiagram} {e : Fin D.numCrossings → Fin D'.numCrossings}
  {a : Fin D'.numCrossings} {s : Fin 4}

theorem e_injective (h : D'.IsSplitKink D e a s) : Function.Injective e := h.2.2.1.1

theorem mem_range_iff (h : D'.IsSplitKink D e a s) {c : Fin D'.numCrossings} :
    c ∈ Set.range e ↔ c ≠ a := by simpa using h.2.2.1.2.1 c

theorem e_ne (h : D'.IsSplitKink D e a s) (c : Fin D.numCrossings) : e c ≠ a :=
  h.mem_range_iff.1 ⟨c, rfl⟩

theorem map_injective (h : D'.IsSplitKink D e a s) : Function.Injective (slotMap e) :=
  h.e_injective.prodMap Function.injective_id

theorem exists_map_eq (h : D'.IsSplitKink D e a s) {z : Fin D'.numCrossings × Fin 4}
    (hz : z.1 ≠ a) : ∃ y, (slotMap e) y = z := by
  obtain ⟨c, hc⟩ := h.mem_range_iff.2 hz
  exact ⟨(c, z.2), Prod.ext hc rfl⟩

theorem edge_loop (h : D'.IsSplitKink D e a s) : D'.edge (a, s) = (a, s + 1) := h.1

theorem edge_loop' (h : D'.IsSplitKink D e a s) : D'.edge (a, s + 1) = (a, s) := by
  rw [← h.edge_loop, D'.edge_edge]

theorem slot_cases (s u : Fin 4) : u = s ∨ u = s + 1 ∨ u = s + 2 ∨ u = s + 3 := by
  revert s u; decide

theorem slot_ne (s : Fin 4) : s + 2 ≠ s ∧ s + 2 ≠ s + 1 ∧ s + 3 ≠ s ∧ s + 3 ≠ s + 1 ∧
    s + 2 ≠ s + 3 ∧ s + 3 ≠ s + 2 := by
  revert s; decide

/-- The other end of an edge that ends at the arc of the curl is at an old crossing, unless the
arc closes on itself. -/
theorem edge_arc (h : D'.IsSplitKink D e a s) :
    D'.edge (a, s + 2) = (a, s + 3) ∨
      (D'.edge (a, s + 2)).1 ≠ a ∧ (D'.edge (a, s + 3)).1 ≠ a := by
  by_cases h23 : D'.edge (a, s + 2) = (a, s + 3)
  · exact Or.inl h23
  refine Or.inr ?_
  have key : ∀ u v : Fin 4, D'.edge (a, u) = (a, v) → (u = s + 2 ∨ u = s + 3) →
      (u = s + 2 ∧ v = s + 3) ∨ (u = s + 3 ∧ v = s + 2) := by
    intro u v huv hu
    have hne : u ≠ v := fun he => D'.edge_ne (a, u) (he ▸ huv)
    have hs : v ≠ s := fun he => by
      have := congrArg D'.edge huv
      rw [D'.edge_edge, he, h.edge_loop, Prod.mk.injEq] at this
      rcases hu with rfl | rfl <;> exact absurd this.2 (by simp [slot_ne s])
    have hs' : v ≠ s + 1 := fun he => by
      have := congrArg D'.edge huv
      rw [D'.edge_edge, he, h.edge_loop', Prod.mk.injEq] at this
      rcases hu with rfl | rfl <;> exact absurd this.2 (by simp [slot_ne s])
    rcases hu with rfl | rfl <;> rcases slot_cases s v with rfl | rfl | rfl | rfl <;> simp_all
  constructor <;> intro hc
  · rcases key (s + 2) (D'.edge (a, s + 2)).2 (Prod.ext hc rfl) (Or.inl rfl) with ⟨-, h'⟩ | ⟨h', -⟩
    · exact h23 (Prod.ext hc h')
    · exact absurd h' (by simp [slot_ne s])
  · rcases key (s + 3) (D'.edge (a, s + 3)).2 (Prod.ext hc rfl) (Or.inr rfl) with ⟨h', -⟩ | ⟨-, h'⟩
    · exact absurd h' (by simp [slot_ne s])
    · have : D'.edge (a, s + 3) = (a, s + 2) := Prod.ext hc h'
      exact h23 (by rw [← this, D'.edge_edge])

/-- An edge of the old diagram is an edge of the new one, or its two halves end at the arc of
the curl. -/
theorem edge_old (h : D'.IsSplitKink D e a s) (x : Fin D.numCrossings × Fin 4) :
    D'.edge (slotMap e x) = (slotMap e) (D.edge x) ∨
      (D'.edge (a, s + 2) = (slotMap e) x ∧ D'.edge (a, s + 3) = (slotMap e) (D.edge x)) ∨
      (D'.edge (a, s + 3) = (slotMap e) x ∧ D'.edge (a, s + 2) = (slotMap e) (D.edge x)) := by
  by_cases hz : (D'.edge (slotMap e x)).1 = a
  · obtain ⟨u, hu⟩ : ∃ u, D'.edge (slotMap e x) = (a, u) := ⟨_, Prod.ext hz rfl⟩
    have hback : D'.edge (a, u) = (slotMap e) x := by rw [← hu, D'.edge_edge]
    rcases slot_cases s u with rfl | rfl | rfl | rfl
    · exact absurd (congrArg Prod.fst (h.edge_loop.symm.trans hback)).symm (h.e_ne x.1)
    · exact absurd (congrArg Prod.fst (h.edge_loop'.symm.trans hback)).symm (h.e_ne x.1)
    · rcases h.edge_arc with hf | ⟨-, hQ⟩
      · exact absurd (congrArg Prod.fst (hf.symm.trans hback)).symm (h.e_ne x.1)
      · obtain ⟨y, hy⟩ := h.exists_map_eq hQ
        exact Or.inr (Or.inl ⟨hback, by rw [h.1.edge_eq h.2.2.1 hback hy.symm, hy]⟩)
    · rcases h.edge_arc with hf | ⟨hP, -⟩
      · have hf' : D'.edge (a, s + 3) = (a, s + 2) := by rw [← hf, D'.edge_edge]
        exact absurd (congrArg Prod.fst (hf'.symm.trans hback)).symm (h.e_ne x.1)
      · obtain ⟨y, hy⟩ := h.exists_map_eq hP
        have hyx : D.edge y = x := h.1.edge_eq h.2.2.1 hy.symm hback
        exact Or.inr (Or.inr ⟨hback, by rw [← hyx, D.edge_edge, hy]⟩)
  · obtain ⟨y, hy⟩ := h.exists_map_eq hz
    exact Or.inl (by rw [h.2.2.1.edge_eq_of_edge hy.symm, hy])

theorem arc_old (h : D'.IsSplitKink D e a s) {x : Fin D.numCrossings × Fin 4}
    (hx : D'.edge (a, s + 2) = (slotMap e) x) : D'.edge (a, s + 3) = (slotMap e) (D.edge x) := by
  rcases h.edge_old x with h1 | ⟨-, h1⟩ | ⟨h1, -⟩
  · have := congrArg D'.edge hx
    rw [D'.edge_edge, h1] at this
    exact absurd (congrArg Prod.fst this.symm) (h.e_ne _)
  · exact h1
  · exact absurd (congrArg Prod.snd (D'.edge_injective (hx.trans h1.symm)))
      (slot_ne s).2.2.2.2.1

theorem smoothPartner_map (_h : D'.IsSplitKink D e a s) {B : Finset (Fin D.numCrossings)}
    {B' : Finset (Fin D'.numCrossings)} (hB : ∀ c, c ∈ B ↔ e c ∈ B')
    (x : Fin D.numCrossings × Fin 4) :
    D'.smoothPartner B' (slotMap e x) = (slotMap e) (D.smoothPartner B x) := by
  simp [smoothPartner, hB x.1]

/-- The two smoothings at the curl: `0` pairs the loop with itself, `1` joins it to the arc. -/
theorem smoothPartner_curl (h : D'.IsSplitKink D e a s) (B' : Finset (Fin D'.numCrossings)) :
    (a ∉ B' → D'.smoothPartner B' (a, s) = (a, s + 1) ∧
      D'.smoothPartner B' (a, s + 1) = (a, s) ∧
      D'.smoothPartner B' (a, s + 2) = (a, s + 3) ∧
      D'.smoothPartner B' (a, s + 3) = (a, s + 2)) ∧
    (a ∈ B' → D'.smoothPartner B' (a, s) = (a, s + 3) ∧
      D'.smoothPartner B' (a, s + 1) = (a, s + 2) ∧
      D'.smoothPartner B' (a, s + 2) = (a, s + 1) ∧
      D'.smoothPartner B' (a, s + 3) = (a, s)) := by
  obtain rfl | rfl := h.2.1 <;> constructor <;> intro hb <;> simp [smoothPartner, hb]

variable {B : Finset (Fin D.numCrossings)} {B' : Finset (Fin D'.numCrossings)}

theorem arc_joined (h : D'.IsSplitKink D e a s) :
    D'.stateSetoid B' (a, s + 2) (a, s + 3) := by
  by_cases hb : a ∈ B'
  · refine .trans _ (a, s + 1) _ ?_ (.trans _ (a, s) _ ?_ ?_)
    · exact .rel _ _ (Or.inr ((h.smoothPartner_curl B').2 hb).2.2.1)
    · exact .rel _ _ (Or.inl h.edge_loop')
    · exact .rel _ _ (Or.inr ((h.smoothPartner_curl B').2 hb).1)
  · exact .rel _ _ (Or.inr ((h.smoothPartner_curl B').1 hb).2.2.1)

/-- Slots on one circle of the old diagram are on one circle of the new one. -/
theorem stateSetoid_map (h : D'.IsSplitKink D e a s) (hB : ∀ c, c ∈ B ↔ e c ∈ B')
    {x y : Fin D.numCrossings × Fin 4} (hxy : D.stateSetoid B x y) :
    D'.stateSetoid B' (slotMap e x) (slotMap e y) := by
  refine generatedSetoid_map (slotMap e) (fun z => ?_) (fun z => ?_) hxy
  · rcases h.edge_old z with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .rel _ _ (Or.inl h1)
    · refine .trans _ _ _ (.symm _ _ (.rel _ _ (Or.inl h1))) (.trans _ _ _ h.arc_joined ?_)
      exact .rel _ _ (Or.inl h2)
    · refine .trans _ _ _ (.symm _ _ (.rel _ _ (Or.inl h1)))
        (.trans _ _ _ (.symm _ _ h.arc_joined) ?_)
      exact .rel _ _ (Or.inl h2)
  · exact .rel _ _ (Or.inr (h.smoothPartner_map hB z))

open Classical in
/-- The circle of the old state that a slot of the new one stands for: an old circle, the arc of
the curl on a free circle, or the small circle. -/
noncomputable def circleCode (h : D'.IsSplitKink D e a s) (B : Finset (Fin D.numCrossings))
    (B' : Finset (Fin D'.numCrossings)) (z : Fin D'.numCrossings × Fin 4) :
    Quotient (D.stateSetoid B) ⊕ Bool :=
  if hz : z.1 ≠ a then .inl (Quotient.mk _ (h.exists_map_eq hz).choose)
  else if a ∉ B' ∧ (z.2 = s ∨ z.2 = s + 1) then .inr true
  else if hP : (D'.edge (a, s + 2)).1 ≠ a then .inl (Quotient.mk _ (h.exists_map_eq hP).choose)
  else .inr false

theorem circleCode_map (h : D'.IsSplitKink D e a s) (x : Fin D.numCrossings × Fin 4) :
    h.circleCode B B' (slotMap e x) = .inl (Quotient.mk _ x) := by
  have hz : (slotMap e x).1 ≠ a := h.e_ne x.1
  rw [circleCode, dif_pos hz, h.map_injective (h.exists_map_eq hz).choose_spec]

theorem circleCode_edge_arc (h : D'.IsSplitKink D e a s) :
    h.circleCode B B' (a, s + 3) = h.circleCode B B' (a, s + 2) ∧
    h.circleCode B B' (D'.edge (a, s + 2)) = h.circleCode B B' (a, s + 2) ∧
    h.circleCode B B' (D'.edge (a, s + 3)) = h.circleCode B B' (a, s + 2) := by
  have hn : ∀ u : Fin 4, u = s + 2 ∨ u = s + 3 → ¬ (a ∉ B' ∧ (u = s ∨ u = s + 1)) := by
    rintro u hu ⟨-, hv⟩
    rcases hu with rfl | rfl <;> simp [slot_ne s] at hv
  have h3 : h.circleCode B B' (a, s + 3) = h.circleCode B B' (a, s + 2) := by
    simp only [circleCode, ne_eq, not_true, dite_false, if_neg (hn _ (Or.inl rfl)),
      if_neg (hn _ (Or.inr rfl))]
  refine ⟨h3, ?_⟩
  rcases h.edge_arc with hf | ⟨hP, hQ⟩
  · have hf' : D'.edge (a, s + 3) = (a, s + 2) := by rw [← hf, D'.edge_edge]
    rw [hf, hf']
    exact ⟨h3, rfl⟩
  · obtain ⟨x, hx⟩ := h.exists_map_eq hP
    have hval : h.circleCode B B' (a, s + 2) = .inl (Quotient.mk _ x) := by
      simp only [circleCode, ne_eq, not_true, dite_false, if_neg (hn _ (Or.inl rfl)), hP,
        not_false_eq_true, dite_true]
      rw [h.map_injective ((h.exists_map_eq hP).choose_spec.trans hx.symm)]
    constructor
    · rw [← hx, h.circleCode_map, hval]
    · rw [h.arc_old hx.symm, h.circleCode_map, hval]
      exact congrArg Sum.inl (Quotient.sound (.symm _ _ (.rel _ _ (Or.inl rfl))))

theorem circleCode_eq_of_rel (h : D'.IsSplitKink D e a s) (hB : ∀ c, c ∈ B ↔ e c ∈ B')
    {z w : Fin D'.numCrossings × Fin 4} (hzw : D'.stateSetoid B' z w) :
    h.circleCode B B' z = h.circleCode B B' w := by
  induction hzw with
  | refl z => rfl
  | symm z w _ ih => exact ih.symm
  | trans z w v _ _ i1 i2 => exact i1.trans i2
  | rel z w r =>
    obtain ⟨c, u⟩ := z
    obtain ⟨hA, hB1⟩ := h.smoothPartner_curl B'
    obtain ⟨k3, kP, kQ⟩ := h.circleCode_edge_arc (B := B) (B' := B')
    have hloop : h.circleCode B B' (a, s) = h.circleCode B B' (a, s + 1) := by
      simp [circleCode]
    rcases r with rfl | rfl
    · by_cases hc : c = a
      · subst hc
        rcases slot_cases s u with rfl | rfl | rfl | rfl
        · rw [h.edge_loop, hloop]
        · rw [h.edge_loop', hloop]
        · rw [kP]
        · rw [kQ, k3]
      · obtain ⟨x, hx⟩ := h.exists_map_eq (z := (c, u)) hc
        rw [← hx]
        rcases h.edge_old x with h1 | ⟨h1, -⟩ | ⟨h1, -⟩
        · rw [h1, h.circleCode_map, h.circleCode_map]
          exact congrArg Sum.inl (Quotient.sound (.rel _ _ (Or.inl rfl)))
        · rw [← h1, D'.edge_edge, kP]
        · rw [← h1, D'.edge_edge, kQ, k3]
    · by_cases hc : c = a
      · subst hc
        by_cases hb : c ∈ B'
        · obtain ⟨h0, h1, h2, h3⟩ := hB1 hb
          have e0 : h.circleCode B B' (c, s) = h.circleCode B B' (c, s + 2) := by
            simp [circleCode, hb]
          rcases slot_cases s u with rfl | rfl | rfl | rfl
          · rw [h0, k3, e0]
          · rw [h1, ← hloop, e0]
          · rw [h2, ← hloop, e0]
          · rw [h3, k3, e0]
        · obtain ⟨h0, h1, h2, h3⟩ := hA hb
          rcases slot_cases s u with rfl | rfl | rfl | rfl
          · rw [h0, hloop]
          · rw [h1, hloop]
          · rw [h2, k3]
          · rw [h3, k3]
      · obtain ⟨x, hx⟩ := h.exists_map_eq (z := (c, u)) hc
        rw [← hx, h.smoothPartner_map hB, h.circleCode_map, h.circleCode_map]
        exact congrArg Sum.inl (Quotient.sound (.rel _ _ (Or.inr rfl)))

/-- The circles through the old slots are the same in the two diagrams. -/
theorem stateSetoid_map_iff (h : D'.IsSplitKink D e a s) (hB : ∀ c, c ∈ B ↔ e c ∈ B')
    {x y : Fin D.numCrossings × Fin 4} :
    D'.stateSetoid B' (slotMap e x) (slotMap e y) ↔ D.stateSetoid B x y := by
  refine ⟨fun hxy => ?_, h.stateSetoid_map hB⟩
  have := h.circleCode_eq_of_rel hB hxy
  rw [h.circleCode_map, h.circleCode_map] at this
  exact Quotient.exact (Sum.inl_injective this)

/-- The number of free circles: one more in the old diagram exactly when the arc closes up. -/
theorem numFreeCircles_eq (h : D'.IsSplitKink D e a s) :
    D.numFreeCircles = D'.numFreeCircles +
      if D'.edge (a, s + 2) = (a, s + 3) then 1 else 0 := by
  split_ifs with hloop
  · exact h.1.numFreeCircles_of_loop h.2.2.1 hloop
  · exact h.1.numFreeCircles_eq h.2.2.1 hloop

end IsSplitKink

end UnorientedDiagram

end Canon
