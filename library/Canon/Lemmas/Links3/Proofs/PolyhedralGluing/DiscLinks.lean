/-
Patterned cell complexes with disc links.
-/
import Canon.Lemmas.Links3.Proofs.PolyhedralGluing.PatternedComplex
import Canon.Lemmas.Links3.Surface.DiscComponents
import Canon.Lemmas.NormalSurfaces.Knottedness.DiscLinks
import Canon.Published3.PolyhedralGluing.VertexLink

/-!
# Patterned cell complexes with disc links

The certificate of knottedness asks that the links of the vertices of a patterned cell complex are
discs, by a count: `PatternedComplex.HasDiscLinks`. The official condition
`Published3.PolyhedralGluing.HasDiscLinks` on the gluing of polyhedra is about the links themselves.

## Main results

* `Published3.Links.DiscLinks.hasDiscLinks_iff`: the conditions agree.
-/

open NormalSurfaces.Knottedness

namespace Published3.Links.DiscLinks

variable {C : PatternedComplex}

/-- The dart at whose start a flag of the links lies, when `u d` starts where `d` ends. -/
def start (u : Fin C.size → Fin C.size) (x : Fin C.size × Bool) : Fin C.size :=
  if x.2 then u x.1 else x.1

variable (C) in
/-- The links of the vertices. -/
noncomputable abbrev links : FlagSurface (Fin C.size × Bool) :=
  (PatternedComplex.gluing C).links

theorem switch_zero_true (d : Fin C.size) : (links C).switch 0 (d, true) = (C.next d, false) :=
  rfl

theorem switch_zero_false (d : Fin C.size) :
    (links C).switch 0 (d, false) = (C.next.symm d, true) :=
  rfl

theorem switch_one (d : Fin C.size) (b : Bool) : (links C).switch 1 (d, b) = (C.flip d, !b) :=
  rfl

theorem switch_two {d : Fin C.size} (h : C.kind d = .glued) (b : Bool) :
    (links C).switch 2 (d, b) = (C.glue d, !b) :=
  if_neg ((C.glue_ne_iff d).2 h)

theorem switch_two_self {d : Fin C.size} (h : C.kind d ≠ .glued) (b : Bool) :
    (links C).switch 2 (d, b) = (d, b) :=
  if_pos (C.glue_eq_self h)

theorem rel_of_eq {α : Type*} (s : Setoid α) {a b : α} (h : a = b) : s a b :=
  h ▸ Setoid.refl' s a

/-- The number of cells of the links, from the relation of darts that start in one cell. -/
theorem card_cell {k : Fin 3} {s : Setoid (Fin C.size)} (u : Fin C.size → Fin C.size)
    (hu : ∀ d, (links C).cellOf k (d, true) = (links C).cellOf k (u d, false))
    (hs : ∀ d e, s d e → (links C).cellOf k (d, false) = (links C).cellOf k (e, false))
    (hn : ∀ j ≠ k, ∀ x, s (start u ((links C).switch j x)) (start u x)) :
    Nat.card ((links C).Cell k) = Nat.card (Quotient s) := by
  have key : ∀ x, (links C).cellOf k x = (links C).cellOf k (start u x, false)
    | (_, false) => rfl
    | (d, true) => hu d
  refine FlagSurface.card_cell_of_name (fun x => (⟦start u x⟧ : Quotient s)) (fun q => ?_)
    (fun j hj x => Quotient.sound (hn j hj x)) fun x y h => ?_
  · obtain ⟨d, rfl⟩ := q.exists_rep
    exact ⟨(d, false), rfl⟩
  · rw [key x, key y]
    exact hs _ _ (Quotient.exact h)

/-- The points of the links are the ends of the edges. -/
theorem card_cell_zero : Nat.card ((links C).Cell 0) = Nat.card (Quotient C.endSetoid) := by
  have hflip : ∀ d b, (links C).cellOf 0 (C.flip d, !b) = (links C).cellOf 0 (d, b) := fun d b =>
    FlagSurface.cellOf_switch (j := 1) (k := 0) (by decide) (d, b)
  have hglue : ∀ d, C.kind d = .glued → C.endSetoid d (C.flip (C.glue d)) := fun d h =>
    .rel _ _ ⟨h, rfl⟩
  refine card_cell C.flip (fun d => (hflip d true).symm) (fun d e h => ?_) fun j hj x => ?_
  · induction h with
    | rel a b h =>
      obtain ⟨h, rfl⟩ := h
      rw [← FlagSurface.cellOf_switch (k := 0) (j := 2) (by decide) (a, false), switch_two h]
      exact (hflip (C.glue a) true).symm
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih ih' => exact ih.trans ih'
  · obtain ⟨d, b⟩ := x
    obtain rfl | rfl : j = 1 ∨ j = 2 := by omega
    · cases b
      · exact rel_of_eq _ (C.flip_flip d)
      · exact Setoid.refl' _ _
    · by_cases h : C.kind d = .glued
      · rw [switch_two h]
        cases b
        · exact (hglue d h).symm
        · have := hglue (C.glue d) (by rw [C.kind_glue, h])
          rwa [C.glue_glue] at this
      · rw [switch_two_self h]

/-- The sides of the links are the corners of the regions. -/
theorem card_cell_one : Nat.card ((links C).Cell 1) = Nat.card (Quotient C.cornerSetoid) := by
  have hnext : ∀ d, (links C).cellOf 1 (C.next d, false) = (links C).cellOf 1 (d, true) := fun d =>
    FlagSurface.cellOf_switch (j := 0) (k := 1) (by decide) (d, true)
  have hglue : ∀ d, C.kind d = .glued → C.cornerSetoid d (C.next (C.glue d)) := fun d h =>
    .rel _ _ ⟨h, rfl⟩
  refine card_cell C.next (fun d => (hnext d).symm) (fun d e h => ?_) fun j hj x => ?_
  · induction h with
    | rel a b h =>
      obtain ⟨h, rfl⟩ := h
      rw [← FlagSurface.cellOf_switch (k := 1) (j := 2) (by decide) (a, false), switch_two h]
      exact (hnext (C.glue a)).symm
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih ih' => exact ih.trans ih'
  · obtain ⟨d, b⟩ := x
    obtain rfl | rfl : j = 0 ∨ j = 2 := by omega
    · cases b
      · exact rel_of_eq _ (C.next.apply_symm_apply d)
      · exact Setoid.refl' _ _
    · by_cases h : C.kind d = .glued
      · rw [switch_two h]
        cases b
        · exact (hglue d h).symm
        · have := hglue (C.glue d) (by rw [C.kind_glue, h])
          rwa [C.glue_glue] at this
      · rw [switch_two_self h]

/-- The faces of the links are the corners of the cells. -/
theorem card_cell_two :
    Nat.card ((links C).Cell 2) = Nat.card (Quotient (Equiv.Perm.SameCycle.setoid C.rot)) := by
  have hnext : ∀ d, (links C).cellOf 2 (C.next d, false) = (links C).cellOf 2 (d, true) := fun d =>
    FlagSurface.cellOf_switch (j := 0) (k := 2) (by decide) (d, true)
  have hrot : ∀ d, (links C).cellOf 2 (C.rot d, false) = (links C).cellOf 2 (d, false) := by
    intro d
    rw [← C.next_flip, hnext]
    exact FlagSurface.cellOf_switch (j := 1) (k := 2) (by decide) (d, false)
  refine card_cell C.next (fun d => (hnext d).symm) (fun d e h => ?_) fun j hj x => ?_
  · obtain rfl | rfl | rfl := PatternedComplex.sameCycle_rot_iff.1 h
    · rfl
    · exact (hrot d).symm
    · rw [hrot, hrot]
  · obtain ⟨d, b⟩ := x
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · cases b
      · exact rel_of_eq _ (C.next.apply_symm_apply d)
      · exact Setoid.refl' _ _
    · cases b
      · exact Equiv.Perm.SameCycle.symm ⟨1, (C.next_flip d).symm⟩
      · exact ⟨1, rfl⟩

/-- Two flags are in one component of the links when their darts start at the same vertex. -/
theorem mem_component_iff {x y : Fin C.size × Bool} :
    y ∈ (links C).component x ↔ C.vertexSetoid (start C.next x) (start C.next y) := by
  rw [FlagSurface.mem_component_iff]
  have hrot : ∀ d, C.vertexSetoid d (C.rot d) := fun d => .rel _ _ (Or.inl rfl)
  have hglue : ∀ d, C.kind d = .glued → C.vertexSetoid d (C.next (C.glue d)) := fun d h =>
    .rel _ _ (Or.inr ⟨h, rfl⟩)
  constructor
  · intro h
    induction h with
    | rel a b h =>
      obtain ⟨j, rfl⟩ := h
      obtain ⟨d, b⟩ := a
      obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      · cases b
        · exact rel_of_eq _ (C.next.apply_symm_apply d).symm
        · exact Setoid.refl' _ _
      · cases b
        · exact Eq.subst (C.next_flip d).symm (hrot d)
        · exact (hrot (C.flip d)).symm
      · by_cases h : C.kind d = .glued
        · rw [switch_two h]
          cases b
          · exact hglue d h
          · have := hglue (C.glue d) (by rw [C.kind_glue, h])
            rw [C.glue_glue] at this
            exact this.symm
        · rw [switch_two_self h]
    | refl a => exact Setoid.refl' _ _
    | symm a b _ ih => exact Setoid.symm' _ ih
    | trans a b c _ _ ih ih' => exact Setoid.trans' _ ih ih'
  · have hj : ∀ j z, Relation.EqvGen (fun a b => ∃ j, b = (links C).switch j a) z
        ((links C).switch j z) := fun j z => .rel _ _ ⟨j, rfl⟩
    have hstart : ∀ z, Relation.EqvGen (fun a b => ∃ j, b = (links C).switch j a) z
        (start C.next z, false)
      | (_, false) => .refl _
      | (d, true) => hj 0 (d, true)
    intro h
    refine .trans _ _ _ (hstart x) (.trans _ _ _ ?_ (.symm _ _ (hstart y)))
    generalize start C.next x = d at h
    generalize start C.next y = e at h
    induction h with
    | rel a b h =>
      obtain rfl | ⟨h, rfl⟩ := h
      · rw [← C.next_flip]
        exact .trans _ _ _ (hj 1 (a, false)) (hj 0 (C.flip a, true))
      · have h2 := hj 2 (a, false)
        rw [switch_two h] at h2
        exact .trans _ _ _ h2 (hj 0 (C.glue a, true))
    | refl a => exact .refl _
    | symm a b _ ih => exact .symm _ _ ih
    | trans a b c _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- The components of the links are the vertices. -/
theorem ncard_range_component :
    (Set.range (links C).component).ncard = Nat.card (Quotient C.vertexSetoid) := by
  have h : ∀ d e, (links C).component (d, false) = (links C).component (e, false) ↔
      C.vertexSetoid e d := fun d e => MulAction.orbit_eq_iff.trans mem_component_iff
  rw [← Nat.card_coe_set_eq]
  refine (Nat.card_eq_of_bijective (Quotient.lift (fun d =>
      (⟨(links C).component (d, false), Set.mem_range_self _⟩ : Set.range (links C).component))
    fun d e hde => Subtype.ext ((h d e).2 (Setoid.symm' _ hde))) ⟨?_, ?_⟩).symm
  · rintro ⟨d⟩ ⟨e⟩ hde
    exact Quotient.sound (Setoid.symm' _ ((h d e).1 (congrArg Subtype.val hde)))
  · rintro ⟨_, x, rfl⟩
    refine ⟨⟦start C.next x⟧, Subtype.ext (MulAction.orbit_eq_iff.2 (mem_component_iff.2 ?_))⟩
    exact Setoid.refl' _ _

variable (C) in
/-- **Disc links.** The count by which the certificate says that the links of the vertices are discs
is correct: it holds exactly when the gluing of polyhedra has disc links in the official sense. -/
theorem hasDiscLinks_iff :
    C.HasDiscLinks ↔ (PatternedComplex.gluing C).HasDiscLinks := by
  have hb : ∀ x, x ∈ (links C).boundary ↔ C.kind x.1 ≠ .glued := fun (d, b) => by
    refine ⟨fun h h' => (C.glue_ne_iff d).2 h' ?_, fun h => switch_two_self h b⟩
    exact congrArg Prod.fst ((switch_two h' b).symm.trans h)
  refine Iff.trans ?_ (links C).forall_isDisc_iff.symm
  rw [FlagSurface.eulerChar, card_cell_zero, card_cell_one, card_cell_two, ncard_range_component]
  refine Iff.trans ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩ (and_congr ⟨fun h x => ?_,
    fun h d => ?_⟩ (by omega))
  · obtain ⟨e, he, he'⟩ := h (start C.next x)
    exact ⟨(e, false), mem_component_iff.2 he, (hb _).2 he'⟩
  · obtain ⟨⟨e, b⟩, he, he'⟩ := h (d, false)
    have he' := (hb _).1 he'
    cases b
    · exact ⟨e, mem_component_iff.1 he, he'⟩
    · exact ⟨C.next e, mem_component_iff.1 he, (C.kind_next e).trans_ne he'⟩

end Published3.Links.DiscLinks
