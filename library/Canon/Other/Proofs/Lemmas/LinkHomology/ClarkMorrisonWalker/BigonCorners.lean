import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.BigonSurfaces
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.StrandPoints
import Canon.Other.Proofs.Lemmas.LinkHomology.ReidemeisterTwo.Circles

/-!
# The slots at the corners of the bigon of a second move

Each slot of the second corner is across from one of the first: the slot that a side leads to at
an end of a side, and the slot that the pass through the bigon leads to otherwise. Seams between
the corners join sides at slots across from each other.

## Main definitions

* `ClarkMorrisonWalker.BigonPoints.aSlot`, `ClarkMorrisonWalker.BigonPoints.across`;
* `ClarkMorrisonWalker.BigonPoints.IsEntrance`: the four slots that are no ends of sides.

## Main results

* `ClarkMorrisonWalker.isOuterPoint_bigon_iff`, `ClarkMorrisonWalker.eqvGen_bigonStep_iff`.
-/

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker

open LinkHomology Function UnorientedDiagram ReidemeisterTwoData

variable {D D' : LinkDiagram} (M : ReidemeisterTwoData D D')

/-- The two sides of the bigon are its inner slots. -/
theorem isOuterPoint_bigon_iff (q : MarkedPoint D'.toUnorientedDiagram) :
    IsOuterPoint [(M.crossingA, M.s), (M.crossingA, M.s + 3)] q ↔ ¬M.IsInnerPoint q := by
  rcases q with y | i
  · refine not_congr ?_
    simp only [IsSideSlot, List.mem_cons, List.not_mem_nil, or_false,
      ReidemeisterTwoData.IsInnerPoint, Sum.inl.injEq, exists_eq_left',
      ReidemeisterTwoData.IsInner]
    refine ⟨?_, ?_⟩
    · rintro ((h | h) | h | h)
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl (by rw [← D'.edge_edge y, h, M.edge_s])))
      · exact .inr (.inr (.inr (by rw [← D'.edge_edge y, h, M.edge_s_add_three])))
    · rintro (h | h | rfl | rfl)
      · exact .inl (.inl h)
      · exact .inl (.inr h)
      · exact .inr (.inl M.edge_t)
      · exact .inr (.inr M.edge_t_add_one)
  · exact iff_of_true trivial fun ⟨_, e, _⟩ => Sum.inr_ne_inl e

/-- A side that starts at a slot under at both ends runs from an outgoing to an incoming slot. -/
theorem t_eq_s_add_two : M.t = M.s + 2 := by
  have e := D'.edge_outgoing (M.crossingA, M.s)
  rw [M.edge_s] at e
  dsimp only at e
  have hs := M.s_even
  have ht := M.t_even
  revert e hs ht
  generalize M.s = u
  generalize M.t = v
  generalize D'.isPositive M.crossingA = p
  generalize D'.isPositive M.crossingB = q
  revert u v p q
  decide

/-- The steps along the strands through the bigon are those of the runs through it. -/
theorem eqvGen_bigonStep_iff (x y : Fin D'.numCrossings × Fin 4) :
    Relation.EqvGen (BigonStep M) x y ↔ generatedSetoid D'.edge M.runStep x y := by
  refine ⟨fun h => Relation.EqvGen.mono ?_ _ _ h,
    fun h => Setoid.eqvGen_le (s := Relation.EqvGen.setoid (BigonStep M)) ?_ h⟩
  · rintro u v (rfl | ⟨hu, rfl⟩)
    exacts [.inl rfl, .inr (if_pos (by simpa using hu))]
  · rintro u v (rfl | rfl)
    · exact .rel _ _ (.inl rfl)
    · by_cases hu : u.1 = M.crossingA ∨ u.1 = M.crossingB
      · exact .rel _ _ (.inr ⟨hu, if_pos (by simpa using hu)⟩)
      · simp only [runStep, bigonStep, Finset.mem_insert, Finset.mem_singleton, if_neg hu]
        exact .refl _

namespace BigonPoints

theorem t_eq : M.t = 2 - M.s := by
  have hs := M.s_even
  rw [t_eq_s_add_two M]
  revert hs
  generalize M.s = s
  revert s
  decide

/-- The slots of the first corner, counted from the start of a side. -/
abbrev aSlot (i : Fin 4) : Fin D'.numCrossings × Fin 4 := (M.crossingA, M.s + i)

/-- The slot across the bigon. -/
def across (x : Fin D'.numCrossings × Fin 4) : Fin D'.numCrossings × Fin 4 :=
  (Equiv.swap M.crossingA M.crossingB x.1, 2 - x.2)

/-- A slot at a corner that is no end of a side. -/
def IsEntrance (x : Fin D'.numCrossings × Fin 4) : Prop :=
  (x.1 = M.crossingA ∨ x.1 = M.crossingB) ∧ ¬M.IsInner x

theorem across_across (x : Fin D'.numCrossings × Fin 4) : across M (across M x) = x := by
  simp [across]

theorem across_aSlot (i : Fin 4) : across M (aSlot M i) = (M.crossingB, M.t - i) :=
  Prod.ext (Equiv.swap_apply_left _ _) (by
    rw [t_eq]
    exact (sub_sub _ _ _).symm)

theorem across_new {x : Fin D'.numCrossings × Fin 4}
    (hx : x.1 = M.crossingA ∨ x.1 = M.crossingB) :
    (across M x).1 = M.crossingA ∨ (across M x).1 = M.crossingB := by
  rcases hx with h | h <;> simp [across, h]

theorem across_ne {x : Fin D'.numCrossings × Fin 4}
    (hx : x.1 = M.crossingA ∨ x.1 = M.crossingB) : across M x ≠ x := fun h => by
  have h₁ : Equiv.swap M.crossingA M.crossingB x.1 = x.1 := congrArg Prod.fst h
  rcases hx with hx | hx <;>
    simp [hx, M.crossingA_ne_crossingB, M.crossingA_ne_crossingB.symm] at h₁

/-- Every slot at a corner is one of the first or across from one of them. -/
theorem exists_aSlot {x : Fin D'.numCrossings × Fin 4}
    (hx : x.1 = M.crossingA ∨ x.1 = M.crossingB) :
    ∃ i, x = aSlot M i ∨ x = across M (aSlot M i) := by
  obtain ⟨c, u⟩ := x
  rcases hx with rfl | rfl
  · exact ⟨u - M.s, .inl (by simp [aSlot])⟩
  · refine ⟨M.t - u, .inr ?_⟩
    rw [across_aSlot, sub_sub_cancel]

theorem isInner_aSlot_iff (i : Fin 4) : M.IsInner (aSlot M i) ↔ i = 0 ∨ i = 3 := by
  rw [aSlot, M.isInner_crossingA_iff]
  simp [add_eq_left]

theorem isInner_across_iff (i : Fin 4) :
    M.IsInner (across M (aSlot M i)) ↔ i = 0 ∨ i = 3 := by
  rw [across_aSlot, M.isInner_crossingB_iff]
  generalize M.t = u
  revert u i
  decide

theorem edge_aSlot {i : Fin 4} (hi : i = 0 ∨ i = 3) :
    D'.edge (aSlot M i) = across M (aSlot M i) := by
  rw [across_aSlot]
  rcases hi with rfl | rfl
  · simpa [aSlot] using M.edge_s
  · rw [M.edge_s_add_three]
    refine congrArg (Prod.mk _) ?_
    generalize M.t = u
    revert u
    decide

theorem edge_of_isInner {x : Fin D'.numCrossings × Fin 4} (hx : M.IsInner x) :
    D'.edge x = across M x := by
  have hnew : x.1 = M.crossingA ∨ x.1 = M.crossingB := by
    rcases hx with rfl | rfl | rfl | rfl <;> simp
  obtain ⟨i, rfl | rfl⟩ := exists_aSlot M hnew
  · exact edge_aSlot M ((isInner_aSlot_iff M i).1 hx)
  · rw [← edge_aSlot M ((isInner_across_iff M i).1 hx), D'.edge_edge,
      edge_aSlot M ((isInner_across_iff M i).1 hx), across_across]

theorem isInner_edge_iff (x : Fin D'.numCrossings × Fin 4) :
    M.IsInner (D'.edge x) ↔ M.IsInner x := by
  have key : ∀ x, M.IsInner x → M.IsInner (D'.edge x) := fun x hx => by
    rcases hx with rfl | rfl | rfl | rfl <;>
      simp [ReidemeisterTwoData.IsInner, M.edge_s, M.edge_s_add_three, M.edge_t, M.edge_t_add_one]
  exact ⟨fun h => D'.edge_edge x ▸ key _ h, key x⟩

theorem isInner_across {x : Fin D'.numCrossings × Fin 4} (hx : M.IsInner x) :
    M.IsInner (across M x) :=
  edge_of_isInner M hx ▸ (isInner_edge_iff M x).2 hx

theorem isEntrance_across {x : Fin D'.numCrossings × Fin 4} (hx : IsEntrance M x) :
    IsEntrance M (across M x) :=
  ⟨across_new M hx.1, fun h => hx.2 (across_across M x ▸ isInner_across M h)⟩

theorem isEntrance_aSlot {i : Fin 4} (hi : i = 1 ∨ i = 2) :
    IsEntrance M (aSlot M i) ∧ IsEntrance M (across M (aSlot M i)) := by
  have h : ¬(i = 0 ∨ i = 3) := by rcases hi with rfl | rfl <;> decide
  exact ⟨⟨.inl rfl, mt (isInner_aSlot_iff M i).1 h⟩,
    ⟨across_new M (.inl rfl), mt (isInner_across_iff M i).1 h⟩⟩

theorem entrance_cases {x : Fin D'.numCrossings × Fin 4} (hx : IsEntrance M x) :
    x = aSlot M 1 ∨ x = aSlot M 2 ∨ x = across M (aSlot M 1) ∨ x = across M (aSlot M 2) := by
  obtain ⟨i, rfl | rfl⟩ := exists_aSlot M hx.1
  · have := mt (isInner_aSlot_iff M i).2 hx.2
    fin_cases i <;> simp_all
  · have := mt (isInner_across_iff M i).2 hx.2
    fin_cases i <;> simp_all

/-- In the pass through the bigon each entrance is joined to an end of a side. -/
theorem runStep_aSlot (i : Fin 4) :
    M.runStep (aSlot M i) = aSlot M (1 - i) ∧
      M.runStep (across M (aSlot M i)) = across M (aSlot M (1 - i)) := by
  rw [across_aSlot, across_aSlot]
  have hs := M.s_even
  have ht := M.t_even
  simp only [runStep, bigonStep, aSlot, smoothPartner, Finset.mem_insert, Finset.mem_singleton,
    M.crossingA_ne_crossingB, or_true, true_or, if_true, if_false, Prod.mk.injEq, true_and]
  revert hs ht
  generalize M.s = u
  generalize M.t = v
  revert u v i
  decide

theorem runStep_old (y : Fin D.numCrossings × Fin 4) :
    M.runStep (Prod.map M.old id y) = Prod.map M.old id y :=
  if_neg (M.isErasure.apply_not_mem y.1)

theorem runStep_new {x : Fin D'.numCrossings × Fin 4}
    (hx : x.1 = M.crossingA ∨ x.1 = M.crossingB) :
    (M.runStep x).1 = x.1 ∧ M.runStep (M.runStep x) = x ∧
      (M.IsInner x → IsEntrance M (M.runStep x)) := by
  obtain ⟨i, rfl | rfl⟩ := exists_aSlot M hx
  · refine ⟨by rw [(runStep_aSlot M i).1], ?_, fun h => ?_⟩
    · rw [(runStep_aSlot M i).1, (runStep_aSlot M _).1, sub_sub_cancel]
    · rw [(runStep_aSlot M i).1]
      rcases (isInner_aSlot_iff M i).1 h with rfl | rfl <;>
        exact (isEntrance_aSlot M (by decide)).1
  · refine ⟨by rw [(runStep_aSlot M i).2]; rfl, ?_, fun h => ?_⟩
    · rw [(runStep_aSlot M i).2, (runStep_aSlot M _).2, sub_sub_cancel]
    · rw [(runStep_aSlot M i).2]
      rcases (isInner_across_iff M i).1 h with rfl | rfl <;>
        exact (isEntrance_aSlot M (by decide)).2

/-- Where the negative crossing is the first, the oriented resolution turns back at both corners. -/
theorem orientedPartner_aSlot (h : D'.isPositive M.crossingA = false) (i : Fin 4) :
    orientedPartner D' (aSlot M i) = aSlot M (3 - i) ∧
      orientedPartner D' (across M (aSlot M i)) = across M (aSlot M (3 - i)) := by
  rw [across_aSlot, across_aSlot]
  have hs := M.s_even
  have ht := M.t_even
  simp only [orientedPartner, aSlot, smoothPartner, Finset.mem_filter, Finset.mem_univ,
    true_and, isPositive_crossingB M, h, Bool.not_false, Bool.true_eq_false, if_true, if_false,
    Prod.mk.injEq]
  revert hs ht
  generalize M.s = u
  generalize M.t = v
  revert u v i
  decide

/-- Where it is the second, the oriented resolution passes through. -/
theorem orientedPartner_eq_runStep (h : D'.isPositive M.crossingA = true)
    {x : Fin D'.numCrossings × Fin 4} (hx : x.1 = M.crossingA ∨ x.1 = M.crossingB) :
    orientedPartner D' x = M.runStep x := by
  rw [runStep, bigonStep, if_pos (by simpa using hx)]
  refine D'.smoothPartner_of_iff ?_
  rcases hx with hx | hx <;> simp [hx, h, isPositive_crossingB M, M.crossingA_ne_crossingB]

theorem isPositive_old (c : Fin D.numCrossings) : D'.isPositive (M.old c) = D.isPositive c :=
  (M.isPositive_eq c).symm

theorem orientedPartner_old (y : Fin D.numCrossings × Fin 4) :
    orientedPartner D' (Prod.map M.old id y) = Prod.map M.old id (orientedPartner D y) := by
  simp [orientedPartner, smoothPartner, Prod.map, isPositive_old]

theorem isOutgoing_old (y : Fin D.numCrossings × Fin 4) :
    D'.isOutgoing (Prod.map M.old id y) = D.isOutgoing y := by
  simp [LinkDiagram.isOutgoing, Prod.map, isPositive_old]

/-- Slots across from each other have opposite orientations. -/
theorem isOutgoing_across {x : Fin D'.numCrossings × Fin 4}
    (hx : x.1 = M.crossingA ∨ x.1 = M.crossingB) :
    D'.isOutgoing (across M x) = !D'.isOutgoing x := by
  obtain ⟨c, u⟩ := x
  rcases hx with rfl | rfl <;>
    simp only [across, Equiv.swap_apply_left, Equiv.swap_apply_right, LinkDiagram.isOutgoing,
      isPositive_crossingB M] <;>
    generalize D'.isPositive M.crossingA = p <;> revert p u <;> decide

/-- Seams between the corners join sides at slots across from each other. -/
theorem markSlot_swap {B' : Finset (Fin D'.numCrossings)} {c : Fin D'.numCrossings}
    (hc : IsDisorientedAt D' B' c) (hn : c = M.crossingA ∨ c = M.crossingB)
    (hc' : IsDisorientedAt D' B' (Equiv.swap M.crossingA M.crossingB c)) (i β : Bool) :
    markSlot D' B' (⟨_, hc'⟩, !i) β = across M (markSlot D' B' (⟨c, hc⟩, i) β) := by
  refine Prod.ext rfl ?_
  simp only [markSlot, across]
  rcases hn with rfl | rfl <;>
    simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, isPositive_crossingB M] <;>
    generalize D'.isPositive M.crossingA = p <;> revert p i β <;> decide

end BigonPoints

end Canon.ClarkMorrisonWalker

end
