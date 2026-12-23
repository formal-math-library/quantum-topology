import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.StepMaps.MarkNames
import Mathlib.Data.PEquiv

/-!
# Marks named by slots

The usual marking for a step has a mark next to each crossing on each edge, named by its slot, but
one mark only on each of some edges, the sides of the step, named by the slot where the side
leaves; each free circle has one mark, named by the circle.

## Main definitions

* `slotNames`: these names;
* `outerSlotNames`: the partial identity of the names that are not on sides.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

variable {D : LinkDiagram}

/-- The edge at a slot is one of the given points. -/
def IsSideEnd (sides : List (Fin D.numCrossings × Fin 4)) (y : Fin D.numCrossings × Fin 4) : Prop :=
  y ∈ sides ∨ D.edge y ∈ sides

lemma isSideEnd_edge {sides : List (Fin D.numCrossings × Fin 4)}
    (y : Fin D.numCrossings × Fin 4) : IsSideEnd sides (D.edge y) ↔ IsSideEnd sides y := by
  simp only [IsSideEnd, D.edge_edge, or_comm]

lemma exists_side_iff {sides : List (Fin D.numCrossings × Fin 4)}
    {y : Fin D.numCrossings × Fin 4} :
    (∃ z ∈ sides.map Sum.inl, markAt D y = pointMark D z) ↔ IsSideEnd sides y := by
  constructor
  · rintro ⟨z, hz, he⟩
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
    by_cases h : D.isOutgoing y = true
    · rw [markAt_of_isOutgoing h] at he
      rcases (markAt_eq_inl_iff w ⟨y, h⟩).1 he.symm with e | e <;> simp only at e <;> subst e
      exacts [.inl hw, .inr (by rwa [D.edge_edge])]
    · have h' : D.isOutgoing (D.edge y) = true := by simpa [D.isOutgoing_edge] using h
      rw [← markAt_edge D y, markAt_of_isOutgoing h'] at he
      rcases (markAt_eq_inl_iff w ⟨_, h'⟩).1 he.symm with e | e <;> simp only at e
      exacts [.inr (e ▸ hw), .inl (D.edge.injective e ▸ hw)]
  · rintro (h | h)
    exacts [⟨_, List.mem_map_of_mem h, rfl⟩,
      ⟨_, List.mem_map_of_mem h, (markAt_edge D y).symm⟩]

variable (D) in
/-- The names: the slots, but the one where a side ends, and the free circles. -/
abbrev SlotName (sides : List (Fin D.numCrossings × Fin 4)) : Type :=
  {y : Fin D.numCrossings × Fin 4 // IsSideEnd sides y → D.isOutgoing y = true} ⊕
    Fin D.numFreeCircles

variable (sides : List (Fin D.numCrossings × Fin 4))

/-- The names along an edge: of its two ends, or of its first end only for a side. -/
def edgeNames (y : {x // D.isOutgoing x = true}) : List (SlotName D sides) := by
  classical
  exact if h : IsSideEnd sides y.1 then [.inl ⟨y.1, fun _ => y.2⟩]
    else [.inl ⟨y.1, fun _ => y.2⟩, .inl ⟨D.edge y.1, fun h' => absurd ((isSideEnd_edge _).1 h') h⟩]

/-- The marks named by slots, one on each side. -/
def slotNames : MarkNames D (SlotName D sides) where
  list := Sum.elim (edgeNames sides) fun f => [.inr f]
  owner := Sum.elim (fun y => markAt D y.1) Sum.inr
  list_ne_nil := by
    rintro (y | f)
    · simp only [Sum.elim_inl, edgeNames]
      split <;> simp
    · simp
  nodup := by
    rintro (y | f)
    · simp only [Sum.elim_inl, edgeNames]
      split
      · simp
      · simpa using fun h : y.1 = D.edge y.1 => D.edge_ne y.1 h.symm
    · simp
  mem_list := by
    rintro (⟨w, hw⟩ | g) (y | f)
    · simp only [Sum.elim_inl, markAt_eq_inl_iff, edgeNames]
      split
      · rename_i hy
        simp only [List.mem_singleton, Sum.inl.injEq, Subtype.mk.injEq]
        refine ⟨fun h => .inl h.symm, ?_⟩
        rintro (h | h)
        · exact h.symm
        · have hwy : D.edge y.1 = w := by rw [h, D.edge_edge]
          have h₁ := hw (hwy ▸ (isSideEnd_edge _).2 hy)
          rw [← hwy, D.isOutgoing_edge, y.2] at h₁
          simp at h₁
      · simp only [List.mem_cons, List.not_mem_nil, or_false, Sum.inl.injEq, Subtype.mk.injEq]
        constructor <;> rintro (h | h)
        exacts [.inl h.symm, .inr (by rw [h, D.edge_edge]), .inl h.symm,
          .inr (by rw [h, D.edge_edge])]
    · simp only [Sum.elim_inl, Sum.elim_inr, List.mem_singleton, reduceCtorEq, false_iff, markAt]
      split <;> exact Sum.inl_ne_inr
    · simp only [Sum.elim_inl, Sum.elim_inr, reduceCtorEq, iff_false, edgeNames]
      split <;> simp
    · simp

lemma slotNames_isArc {a b : SlotName D sides} : (slotNames sides).IsArc a b ↔
    (∃ y : {x // D.isOutgoing x = true}, ¬ IsSideEnd sides y.1 ∧
      Sum.map Subtype.val id a = .inl (D.edge y.1) ∧ Sum.map Subtype.val id b = .inl y.1) ∨
    ∃ f, a = .inr f ∧ b = .inr f := by
  refine or_congr (exists_congr fun y => ?_) (exists_congr fun f => ?_)
  · show (a, b) ∈ (edgeNames sides y).tail.zip (edgeNames sides y) ↔ _
    unfold edgeNames
    by_cases h : IsSideEnd sides y.1
    · simp [h]
    · rcases a with ⟨a, ha⟩ | a <;> rcases b with ⟨b, hb⟩ | b <;> simp [h]
  · show (a, b) ∈ (([Sum.inr f] : List (SlotName D sides)).rotate 1).zip [Sum.inr f] ↔ _
    simp

lemma slotName_of_not_side {y : Fin D.numCrossings × Fin 4} (h : ¬ IsSideEnd sides y) :
    (slotNames sides).slotName y = .inl ⟨y, fun h' => absurd h' h⟩ := by
  by_cases ho : D.isOutgoing y = true
  · simp only [MarkNames.slotName, ho, if_true, markAt_of_isOutgoing ho]
    simp [slotNames, edgeNames, h]
  · have h' : D.isOutgoing (D.edge y) = true := by simpa [D.isOutgoing_edge] using ho
    have hm : markAt D y = .inl ⟨D.edge y, h'⟩ := by
      rw [← markAt_edge D y, markAt_of_isOutgoing h']
    simp only [MarkNames.slotName, ho, hm]
    have h₂ : ¬ IsSideEnd sides (D.edge y) := by rwa [isSideEnd_edge]
    simp [slotNames, edgeNames, h₂, D.edge_edge]

/-- A name that is not on a side. -/
def IsOuterName (a : SlotName D sides) : Prop :=
  Sum.elim (fun y => ¬ IsSideEnd sides y.1) (fun _ => True) a

/-- The partial identity of the names not on sides. -/
def outerSlotNames : SlotName D sides ≃. SlotName D sides := by
  classical exact PEquiv.ofSet {a | IsOuterName sides a}

lemma mem_outerSlotNames {a b : SlotName D sides} :
    b ∈ outerSlotNames sides a ↔ b = a ∧ IsOuterName sides a := by
  classical
  simp only [outerSlotNames, PEquiv.mem_ofSet_iff, Set.mem_ofPred_eq]
  exact and_congr_right fun h => h ▸ Iff.rfl

lemma outerSlotNames_symm : (outerSlotNames sides).symm = outerSlotNames sides := by
  classical exact PEquiv.ofSet_symm _

lemma outerSlotNames_eq_none {a : SlotName D sides} :
    outerSlotNames sides a = none ↔ ¬ IsOuterName sides a := by
  rw [Option.eq_none_iff_forall_not_mem]
  simp only [mem_outerSlotNames]
  exact ⟨fun h h' => h a ⟨rfl, h'⟩, fun h b hb => h hb.2⟩

/-- A name lies on one of the sides when it is not outer. -/
lemma exists_side_slotName {a : SlotName D sides} :
    (∃ z ∈ sides.map Sum.inl, (slotNames sides).owner a = pointMark D z) ↔
      ¬ IsOuterName sides a := by
  rcases a with y | f
  · exact exists_side_iff.trans not_not.symm
  · simp only [IsOuterName, Sum.elim_inr, not_true_eq_false, iff_false]
    rintro ⟨z, hz, he⟩
    obtain ⟨w, -, rfl⟩ := List.mem_map.1 hz
    simp only [slotNames, Sum.elim_inr, pointMark, Sum.elim_inl, markAt] at he
    split at he <;> simp at he

/-- A side has one name. -/
lemma eq_of_owner_side {z : (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles}
    (hz : z ∈ sides.map Sum.inl) {a b : SlotName D sides}
    (ha : (slotNames sides).owner a = pointMark D z)
    (hb : (slotNames sides).owner b = pointMark D z) : a = b := by
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
  have h₁ := (slotNames sides).mem_list a (markAt D w) |>.2 ha
  have h₂ := (slotNames sides).mem_list b (markAt D w) |>.2 hb
  obtain ⟨y, hy⟩ : ∃ y, markAt D w = .inl y := by
    unfold markAt; split <;> exact ⟨_, rfl⟩
  have hside : IsSideEnd sides y.1 := by
    rcases (markAt_eq_inl_iff w y).1 hy with e | e <;> rw [e]
    exacts [.inl hw, (isSideEnd_edge _).2 (.inl hw)]
  rw [hy] at h₁ h₂
  simp only [slotNames, Sum.elim_inl, edgeNames, hside, ↓reduceDIte, List.mem_singleton] at h₁ h₂
  exact h₁.trans h₂.symm

/-- The name at a slot is outer only off the sides, and then it is the slot. -/
lemma not_side_of_isOuterName {y : Fin D.numCrossings × Fin 4}
    (h : IsOuterName sides ((slotNames sides).slotName y)) : ¬ IsSideEnd sides y := by
  intro hy
  exact (exists_side_slotName sides).1
    (by rw [(slotNames sides).owner_slotName]; exact exists_side_iff.2 hy) h

/-- An outer name is at one slot. -/
lemma eq_of_slotName_eq {y y' : Fin D.numCrossings × Fin 4}
    (h : IsOuterName sides ((slotNames sides).slotName y))
    (he : (slotNames sides).slotName y = (slotNames sides).slotName y') : y = y' := by
  have h' := he ▸ h
  rw [slotName_of_not_side sides (not_side_of_isOuterName sides h),
    slotName_of_not_side sides (not_side_of_isOuterName sides h')] at he
  simpa using he

end Canon.LinkHomology.KhovanovRozansky
