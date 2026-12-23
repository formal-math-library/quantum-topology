import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.StepMaps.NamedReplacement
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.StepMaps.SlotNames
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.StepMaps.PassingStrands

/-!
# The replacement of erased crossings by arcs

When each strand through some erased crossings meets one of the given sides, the larger diagram has
a mark on each side and marks at all its other slots, and the smaller one has the latter in the
order in which its strands meet them. Outside are the crossings that are kept and the pieces of
strand between them; inside are the erased crossings on one side and an arc for each strand
through them on the other.

## Main definitions

* `Passing.replacement`: this replacement.

## Main results

* `Passing.isPrescribed_replacement`: the replacement `Passing.replacement` is prescribed.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

open Equiv (Perm)

namespace Passing

variable {D D' : LinkDiagram} (P : Passing D D')

/-- The first name of an edge of the smaller diagram, and a given one for a free circle. -/
def firstName (pt : Fin D.numFreeCircles → P.FreeSlot ⊕ Fin D'.numFreeCircles) :
    Mark D → P.FreeSlot ⊕ Fin D'.numFreeCircles :=
  Sum.elim (fun y => .inl (P.oldFree y.1)) pt

variable {P} in
lemma existsUnique_firstName {pt : Fin D.numFreeCircles → P.FreeSlot ⊕ Fin D'.numFreeCircles}
    (hinj : ∀ i j, P.next.SameCycle (pt i) (pt j) → i = j)
    (hold : ∀ i x, ¬ P.next.SameCycle (pt i) (.inl (P.oldFree x)))
    (hcover : ∀ a, (∀ x, ¬ P.next.SameCycle a (.inl (P.oldFree x))) →
      ∃ i, P.next.SameCycle (pt i) a)
    (a : P.FreeSlot ⊕ Fin D'.numFreeCircles) :
    ∃! z, P.next.SameCycle (P.firstName pt z) a := by
  refine existsUnique_of_exists_of_unique ?_ ?_
  · by_cases h : ∃ x, P.next.SameCycle a (.inl (P.oldFree x))
    · obtain ⟨x, hx⟩ := h
      by_cases ho : D.isOutgoing x = true
      · exact ⟨.inl ⟨x, ho⟩, hx.symm⟩
      · have h' : D.isOutgoing (D.edge x) = true := by simpa [D.isOutgoing_edge] using ho
        refine ⟨.inl ⟨D.edge x, h'⟩, ?_⟩
        have := P.sameCycle_beyond (P.oldFree x)
        rw [P.beyond_oldFree] at this
        exact this.symm.trans hx.symm
    · obtain ⟨i, hi⟩ := hcover a fun x hx => h ⟨x, hx⟩
      exact ⟨.inr i, hi⟩
  · rintro (x | i) (z | j) h h'
    · refine congrArg Sum.inl (Subtype.ext ?_)
      rcases P.eq_or_eq_of_sameCycle (h.trans h'.symm) with e | e
      · exact e.symm
      · have h₂ := z.2
        rw [e, D.isOutgoing_edge, x.2] at h₂
        simp at h₂
    · exact absurd (h'.trans h.symm) (hold j x.1)
    · exact absurd (h.trans h'.symm) (hold i z.1)
    · exact congrArg Sum.inr (hinj i j (h.trans h'.symm))

end Passing

/-- Each side leaves one of its two ends. -/
lemma exists_outgoingEnds {D : LinkDiagram} {sides : List (Fin D.numCrossings × Fin 4)}
    (hnodup : sides.Nodup) (hedge : ∀ z ∈ sides, D.edge z ∉ sides) :
    ∃ s : Finset (Fin D.numCrossings × Fin 4),
      s.card = sides.length ∧ ∀ y, y ∈ s ↔ IsSideEnd sides y ∧ D.isOutgoing y = true := by
  classical
  refine ⟨sides.toFinset.image fun z => if D.isOutgoing z = true then z else D.edge z, ?_,
    fun y => ?_⟩
  · rw [Finset.card_image_of_injOn, List.toFinset_card_of_nodup hnodup]
    intro z hz w hw h
    simp only [List.coe_toFinset, Set.mem_ofPred_eq] at hz hw
    dsimp only at h
    split_ifs at h
    exacts [h, absurd (h ▸ hz) (hedge w hw), absurd (h.symm ▸ hw) (hedge z hz),
      D.edge.injective h]
  · simp only [Finset.mem_image, List.mem_toFinset]
    constructor
    · rintro ⟨z, hz, rfl⟩
      by_cases h : D.isOutgoing z = true
      · rw [if_pos h]
        exact ⟨.inl hz, h⟩
      · rw [if_neg h]
        exact ⟨.inr (by rwa [D.edge_edge]), by simpa [D.isOutgoing_edge] using h⟩
    · rintro ⟨hy | hy, ho⟩
      · exact ⟨y, hy, if_pos ho⟩
      · exact ⟨D.edge y, hy, by simp [D.isOutgoing_edge, ho, D.edge_edge]⟩

namespace Passing

variable {D D' : LinkDiagram} (P : Passing D D') {sides : List (Fin D'.numCrossings × Fin 4)}
  (hside : ∀ y, P.IsEnd y ↔ IsSideEnd sides y)
  {pt : Fin D.numFreeCircles → P.FreeSlot ⊕ Fin D'.numFreeCircles}
  (hbase : ∀ a, ∃! z, P.next.SameCycle (P.firstName pt z) a)

lemma slotName_cycleNames (x : Fin D.numCrossings × Fin 4) :
    (cycleNames P.next (P.firstName pt) hbase).slotName x = .inl (P.oldFree x) := by
  rw [cycleNames_slotName]
  split
  · rename_i h
    rw [markAt_of_isOutgoing h]
    rfl
  · rename_i h
    have h' : D.isOutgoing (D.edge x) = true := by simpa [D.isOutgoing_edge] using h
    rw [← markAt_edge D x, markAt_of_isOutgoing h']
    refine (P.next_symm_of_isOutgoing (y := P.oldFree (D.edge x))
      ((P.isOutgoing_oldSlot _).trans h')).trans ?_
    rw [P.beyond_oldFree, D.edge_edge]

variable (sides) in
/-- A name off the sides and the slot or circle that it is. -/
def IsSamePlace (a : P.FreeSlot ⊕ Fin D'.numFreeCircles) (a' : SlotName D' sides) : Prop :=
  Sum.map Subtype.val id a = Sum.map Subtype.val id a'

variable {P} in
lemma IsSamePlace.right_unique {a : P.FreeSlot ⊕ Fin D'.numFreeCircles} {b b' : SlotName D' sides}
    (h : P.IsSamePlace sides a b) (h' : P.IsSamePlace sides a b') : b = b' :=
  Sum.map_injective.2 ⟨Subtype.val_injective, Function.injective_id⟩ (h.symm.trans h')

variable {P} in
lemma IsSamePlace.left_unique {a a' : P.FreeSlot ⊕ Fin D'.numFreeCircles} {b : SlotName D' sides}
    (h : P.IsSamePlace sides a b) (h' : P.IsSamePlace sides a' b) : a = a' :=
  Sum.map_injective.2 ⟨Subtype.val_injective, Function.injective_id⟩ (h.trans h'.symm)

lemma old_right_unique {c : Fin D.numCrossings} {d d' : Fin D'.numCrossings}
    (h : c ∉ (∅ : Finset _) ∧ P.old c = d) (h' : c ∉ (∅ : Finset _) ∧ P.old c = d') : d = d' :=
  h.2.symm.trans h'.2

lemma old_left_unique {c c' : Fin D.numCrossings} {d : Fin D'.numCrossings}
    (h : c ∉ (∅ : Finset _) ∧ P.old c = d) (h' : c' ∉ (∅ : Finset _) ∧ P.old c' = d) : c = c' :=
  P.isErasure.injective (h.2.trans h'.2.symm)

include hside in
lemma not_isSideEnd_oldSlot (x : Fin D.numCrossings × Fin 4) :
    ¬ IsSideEnd sides (P.oldSlot x) :=
  fun h => P.oldSlot_fst_not_mem x (P.fst_mem _ ((hside _).2 h))

include hside in
/-- The replacement of the erased crossings. -/
def replacement : NamedReplacement D D' (P.FreeSlot ⊕ Fin D'.numFreeCircles)
    (SlotName D' sides) where
  names := cycleNames P.next (P.firstName pt) hbase
  names' := slotNames sides
  common := pequivOfRelation (P.IsSamePlace sides) IsSamePlace.right_unique
    IsSamePlace.left_unique
  crossings := pequivOfRelation (fun c c' => c ∉ (∅ : Finset _) ∧ P.old c = c')
    P.old_right_unique P.old_left_unique
  isPositive_eq c c' h := by
    obtain ⟨-, rfl⟩ : c ∉ (∅ : Finset _) ∧ P.old c = c' := (mem_pequivOfRelation
      (R := fun c c' => c ∉ (∅ : Finset _) ∧ P.old c = c')
      P.old_right_unique P.old_left_unique).1 h
    exact P.isPositive_eq c
  slot_eq c c' h j := by
    obtain ⟨-, rfl⟩ : c ∉ (∅ : Finset _) ∧ P.old c = c' := (mem_pequivOfRelation
      (R := fun c c' => c ∉ (∅ : Finset _) ∧ P.old c = c')
      P.old_right_unique P.old_left_unique).1 h
    rw [P.slotName_cycleNames hbase]
    refine (mem_pequivOfRelation IsSamePlace.right_unique IsSamePlace.left_unique).2 ?_
    rw [show (P.old c, j) = P.oldSlot (c, j) from rfl,
      slotName_of_not_side sides (P.not_isSideEnd_oldSlot hside (c, j))]
    rfl

variable {hside hbase}

lemma mem_common {a : P.FreeSlot ⊕ Fin D'.numFreeCircles} {a' : SlotName D' sides} :
    a' ∈ (P.replacement hside hbase).common a ↔ P.IsSamePlace sides a a' :=
  mem_pequivOfRelation IsSamePlace.right_unique IsSamePlace.left_unique

lemma mem_crossings {c : Fin D.numCrossings} {c' : Fin D'.numCrossings} :
    c' ∈ (P.replacement hside hbase).crossings c ↔ c ∉ (∅ : Finset _) ∧ P.old c = c' :=
  mem_pequivOfRelation (R := fun c c' => c ∉ (∅ : Finset _) ∧ P.old c = c')
    P.old_right_unique P.old_left_unique

lemma crossings_ne_none (c : Fin D.numCrossings) :
    (P.replacement hside hbase).crossings c ≠ none := fun h => by
  have h' := P.mem_crossings (hside := hside) (hbase := hbase).2 ⟨Finset.notMem_empty c, rfl⟩
  rw [h] at h'
  cases h'

/-- The crossings inside the larger diagram are the erased ones. -/
lemma crossings_symm_eq_none_iff {c' : Fin D'.numCrossings} :
    (P.replacement hside hbase).crossings.symm c' = none ↔ c' ∈ P.erased := by
  rw [Option.eq_none_iff_forall_not_mem]
  simp only [PEquiv.mem_iff_mem, P.mem_crossings]
  refine ⟨fun h => ?_, fun h c hc => P.isErasure.apply_not_mem c (hc.2 ▸ h)⟩
  by_contra hc'
  obtain ⟨c, hc⟩ := (P.isErasure.mem_range c').2 hc'
  exact h c ⟨Finset.notMem_empty c, hc⟩

include hside in
lemma exists_isSamePlace :
    ∀ a : P.FreeSlot ⊕ Fin D'.numFreeCircles, ∃ a', P.IsSamePlace sides a a'
  | .inl y => ⟨.inl ⟨y.1, fun h => absurd ((hside _).2 h) y.2⟩, rfl⟩
  | .inr f => ⟨.inr f, rfl⟩

lemma common_ne_none (a : P.FreeSlot ⊕ Fin D'.numFreeCircles) :
    (P.replacement hside hbase).common a ≠ none := fun h => by
  obtain ⟨a', ha'⟩ := P.exists_isSamePlace (hside := hside) a
  have h' := P.mem_common (hside := hside) (hbase := hbase).2 ha'
  rw [h] at h'
  cases h'

lemma common_symm_eq_none_iff {a' : SlotName D' sides} :
    (P.replacement hside hbase).common.symm a' = none ↔ ¬ IsOuterName sides a' := by
  rw [Option.eq_none_iff_forall_not_mem]
  constructor
  · rintro h hout
    rcases a' with w | f
    · exact h (.inl ⟨w.1, fun he => hout ((hside _).1 he)⟩)
        ((PEquiv.mem_iff_mem _).2 (P.mem_common.2 rfl))
    · exact h (.inr f) ((PEquiv.mem_iff_mem _).2 (P.mem_common.2 rfl))
  · intro h a ha
    have he := P.mem_common.1 ((PEquiv.mem_iff_mem _).1 ha)
    refine h ?_
    rcases a with y | f <;> rcases a' with w | g <;> simp [IsSamePlace] at he
    · exact fun hs => y.2 ((hside _).2 (he ▸ hs))
    · trivial

/-- An inner arc leads from a slot off the sides through the erased crossings. -/
lemma isInnerArc_iff {a b : P.FreeSlot ⊕ Fin D'.numFreeCircles} :
    (P.replacement hside hbase).IsInnerArc a b ↔ ∃ y : P.FreeSlot,
      (y.1.1 ∈ P.erased ∧ ¬ D'.isOutgoing y.1 = true) ∧ a = .inl (P.beyond y) ∧ b = .inl y := by
  constructor
  · rintro ⟨hab, hno⟩
    obtain ⟨rfl, hb⟩ := (cycleNames_isArc _ _ hbase).1 hab
    obtain ⟨a', ha'⟩ := P.exists_isSamePlace (hside := hside) (P.next b)
    obtain ⟨b', hb'⟩ := P.exists_isSamePlace (hside := hside) b
    have hno' := hno a' b' (P.mem_common.2 ha') (P.mem_common.2 hb')
    rcases b with y | f
    · by_cases ho : D'.isOutgoing y.1 = true
      · rw [P.next_of_isOutgoing ho] at ha'
        exact absurd ((slotNames_isArc sides).2 (.inl
          ⟨⟨y.1, ho⟩, fun h => y.2 ((hside _).2 h), ha'.symm, hb'.symm⟩)) hno'
      · refine ⟨y, ⟨?_, ho⟩, P.next_of_not_isOutgoing ho, rfl⟩
        by_contra he
        obtain ⟨x, rfl⟩ := P.exists_oldFree he
        have hx : D.isOutgoing (D.edge x) = true := by
          rw [D.isOutgoing_edge, ← P.isOutgoing_oldSlot]
          simpa [oldFree] using ho
        refine hb ⟨_, hx⟩ ?_
        rw [P.next_of_not_isOutgoing ho, P.beyond_oldFree]
        rfl
    · rw [P.next_inr] at ha'
      have hinr : ∀ {c : SlotName D' sides}, P.IsSamePlace sides (.inr f) c → c = .inr f :=
        fun {c} h => by
        rcases c with w | g
        · exact absurd h Sum.inr_ne_inl
        · exact congrArg Sum.inr (Sum.inr.inj h).symm
      exact absurd ((slotNames_isArc sides).2 (.inr ⟨f, hinr ha', hinr hb'⟩)) hno'
  · rintro ⟨y, ⟨hy, ho⟩, rfl, rfl⟩
    refine ⟨(cycleNames_isArc _ _ hbase).2 ⟨(P.next_of_not_isOutgoing ho).symm,
      fun x hx => ?_⟩, fun a' b' ha hb harc => ?_⟩
    · rw [P.next_of_not_isOutgoing ho] at hx
      have h₁ : (P.beyond y).1.1 = (P.oldSlot x.1).1 :=
        congrArg (fun z : P.FreeSlot => z.1.1) (Sum.inl.inj hx)
      refine P.oldSlot_fst_not_mem x.1 (h₁ ▸ ?_)
      rw [P.beyond_of_mem hy]
      exact P.fst_partner y hy
    · rcases (slotNames_isArc sides).1 harc with ⟨z, -, -, hz⟩ | ⟨f, rfl, rfl⟩
      · rw [← P.mem_common.1 hb] at hz
        exact ho ((Sum.inl.inj hz : y.1 = z.1) ▸ z.2)
      · exact absurd (P.mem_common.1 hb) Sum.inl_ne_inr

lemma not_isInnerArc_symm (a' b' : SlotName D' sides) :
    ¬ (P.replacement hside hbase).symm.IsInnerArc a' b' := by
  rintro ⟨hab, hno⟩
  suffices ∃ a b, P.IsSamePlace sides a a' ∧ P.IsSamePlace sides b b' ∧
      (cycleNames P.next (P.firstName pt) hbase).IsArc a b by
    obtain ⟨a, b, ha, hb, h⟩ := this
    exact hno a b ((PEquiv.mem_iff_mem _).2 (P.mem_common.2 ha))
      ((PEquiv.mem_iff_mem _).2 (P.mem_common.2 hb)) h
  rcases (slotNames_isArc sides).1 hab with ⟨z, hz, ha, hb⟩ | ⟨f, rfl, rfl⟩
  · refine ⟨.inl (P.across ⟨z.1, fun h => hz ((hside _).1 h)⟩),
      .inl ⟨z.1, fun h => hz ((hside _).1 h)⟩, ha.symm, hb.symm,
      (cycleNames_isArc _ _ hbase).2 ⟨(P.next_of_isOutgoing (y := ⟨z.1, _⟩) z.2).symm,
        fun x hx => ?_⟩⟩
    rw [P.next_of_isOutgoing (y := ⟨z.1, _⟩) z.2] at hx
    have h₁ : D'.edge z.1 = P.oldSlot x.1 :=
      congrArg (fun w : P.FreeSlot => w.1) (Sum.inl.inj hx)
    have h₂ := congrArg D'.isOutgoing h₁
    rw [D'.isOutgoing_edge, z.2, P.isOutgoing_oldSlot, x.2] at h₂
    simp at h₂
  · exact ⟨.inr f, .inr f, rfl, rfl, (cycleNames_isArc _ _ hbase).2
      ⟨(P.next_inr f).symm, fun x hx => Sum.inr_ne_inl ((P.next_inr f).symm.trans hx)⟩⟩

variable (hside hbase)

/-- The replacement is prescribed, with an arc for each side. -/
theorem isPrescribed_replacement
    {point : Fin D.numFreeCircles → (Fin D'.numCrossings × Fin 4) ⊕ Fin D'.numFreeCircles → Prop}
    (hpoint : ∀ i a, P.next.SameCycle (pt i) a →
      ∃ z, point i z ∧ pointMark D' (Sum.map Subtype.val id a) = pointMark D' z)
    (hnodup : sides.Nodup) (hedge : ∀ z ∈ sides, D'.edge z ∉ sides) :
    (P.replacement hside hbase).toLocal.IsPrescribed ∅ P.old point [] (sides.map .inl)
      sides.length 0 := by
  classical
  obtain ⟨s, hs, hs'⟩ : ∃ s : Finset (Fin D'.numCrossings × Fin 4),
      s.card = sides.length ∧ ∀ y, y ∈ s ↔ P.IsEnd y ∧ D'.isOutgoing y = true := by
    obtain ⟨s, hs, hs'⟩ := exists_outgoingEnds hnodup hedge
    exact ⟨s, hs, fun y => (hs' y).trans (and_congr_left' (hside y).symm)⟩
  let R := P.replacement hside hbase
  have houter : ∀ {a'}, R.common.symm a' ≠ none → IsOuterName sides a' := fun h => by
    rwa [ne_eq, P.common_symm_eq_none_iff, not_not] at h
  refine R.isPrescribed
    (fun c c' => P.mem_crossings)
    (fun i a a' ha h => ?_) ?_ ?_ (fun a => ?_) (fun a' => ?_) (fun z hz => ?_)
    (fun z hz a b => eq_of_owner_side sides hz) ?_
    ⟨∅, rfl, fun a b => ⟨fun h => absurd h (Finset.notMem_empty _),
      fun h => absurd h (P.not_isInnerArc_symm a b)⟩⟩
  · obtain ⟨z, hz, he⟩ := hpoint i a ((cycleNames_owner_iff _ _ hbase).1 ha)
    refine ⟨z, hz, Eq.trans ?_ he⟩
    rw [P.mem_common.1 h]
    rcases a' with w | f <;> rfl
  · refine R.hasDistinctBoundary (fun y _ h => absurd h (P.crossings_ne_none y.1))
      (fun y _ _ h => absurd h (P.crossings_ne_none y.1)) fun a b c hab hca => ?_
    obtain ⟨y, ⟨-, hy⟩, rfl, -⟩ := (P.isInnerArc_iff).1 hab
    obtain ⟨y', ⟨-, hy'⟩, -, he⟩ := (P.isInnerArc_iff).1 hca
    rw [← Sum.inl.inj he, P.isOutgoing_beyond] at hy'
    simp at hy hy'
    rw [hy] at hy'
    exact absurd hy' (by simp)
  · exact R.symm.hasDistinctBoundary
      (fun y y' _ _ hc he => eq_of_slotName_eq sides (houter hc) he)
      (fun y a b _ h => absurd h (P.not_isInnerArc_symm a b))
      fun a b c h => absurd h (P.not_isInnerArc_symm a b)
  · exact iff_of_false (P.common_ne_none a) (by simp)
  · exact P.common_symm_eq_none_iff.trans (exists_side_slotName sides).symm
  · simp at hz
  · have hend : ∀ y : Fin D'.numCrossings × Fin 4, P.IsEnd y → ¬ P.IsEnd (D'.opposite y) :=
      fun y hy h => (P.isEnd_opposite y (P.fst_mem y hy)).1 h hy
    refine ⟨s.attach.image fun y => (.inl (P.beyond ⟨_, hend y.1 ((hs' y.1).1 y.2).1⟩),
      .inl ⟨_, hend y.1 ((hs' y.1).1 y.2).1⟩), ?_, fun a b => ?_⟩
    · rw [Finset.card_image_of_injective _ fun y y' h => ?_, Finset.card_attach, hs]
      have := congrArg Subtype.val (Sum.inl.inj (congrArg Prod.snd h))
      exact Subtype.ext (D'.opposite_involutive.injective this)
    · rw [P.isInnerArc_iff]
      simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Prod.mk.injEq]
      constructor
      · rintro ⟨y, hy, rfl, rfl⟩
        obtain ⟨he, ho⟩ := (hs' y).1 hy
        refine ⟨_, hend y he, ⟨P.fst_mem y he, ?_⟩, rfl, rfl⟩
        simp [D'.isOutgoing_opposite, ho]
      · rintro ⟨y, hy, ⟨hye, ho⟩, rfl, rfl⟩
        have he : P.IsEnd (D'.opposite y) := (P.isEnd_opposite y hye).2 hy
        refine ⟨D'.opposite y, (hs' _).2 ⟨he, by simpa [D'.isOutgoing_opposite] using ho⟩, ?_⟩
        have e : (⟨D'.opposite (D'.opposite y), hend _ he⟩ : P.FreeSlot) = ⟨y, hy⟩ :=
          Subtype.ext (D'.opposite_involutive y)
        rw [e]
        exact ⟨rfl, rfl⟩

end Passing

end Canon.LinkHomology.KhovanovRozansky
