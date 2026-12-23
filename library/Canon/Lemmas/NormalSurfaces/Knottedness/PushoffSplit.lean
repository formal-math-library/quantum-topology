/-
The surface parallel to a set of regions that falls into two parts.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.PushoffKey
import Canon.Lemmas.NormalSurfaces.Knottedness.RunSign
import Canon.Lemmas.NormalSurfaces.Pattern.FlagReplace

/-!
# Splitting a pushed set of regions

Let a part of a pushable set `L` hold with a region those it meets in an edge inside or across
glued regions. The part and the rest can be pushed off, and the surface parallel to `L` has on
each edge the points of the two surfaces: numbers of points, signed numbers, crossings and keys
add up. The regions joined to a given one make up such a part, connected in itself.

## Main definitions

* `PatternedComplex.IsPushablePart`: a part of a pushable set.

## Main results

* `PatternedComplex.IsPushablePart.pushoffKey_add`: keys add up.
* `PatternedComplex.exists_isPushablePart`: the part of the regions joined to one.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv

variable {C : PatternedComplex} {L M : Finset (Fin C.size)}

/-- A part of a set of regions that meets the rest neither in edges inside nor across glued
regions. -/
structure IsPushablePart (L M : Finset (Fin C.size)) : Prop where
  /-- The part is in the set. -/
  subset : M ⊆ L
  /-- It consists of whole regions. -/
  next_mem : ∀ d, C.next d ∈ M ↔ d ∈ M
  /-- An edge inside the set is in one part. -/
  flip_mem : ∀ d ∈ M, C.flip d ∈ L → C.flip d ∈ M
  /-- Glued regions see the part on both sides alike. -/
  glue_mem : ∀ d, C.flip d ∈ M → C.flip (C.glue d) ∈ M

namespace IsPushablePart

/-- A part can be pushed off. -/
theorem pushable (hp : C.IsPushablePart L M) (h : C.IsPushable L) : C.IsPushable M where
  next_mem := hp.next_mem
  not_glued d hd := h.not_glued d (hp.subset hd)
  flip_notMem_of_cap d hd hm := h.flip_notMem_of_cap d hd (hp.subset hm)
  flip_glue_mem d := ⟨fun e => C.glue_glue d ▸ hp.glue_mem _ e, hp.glue_mem d⟩

/-- The rest of a part is one. -/
theorem compl (hp : C.IsPushablePart L M) (h : C.IsPushable L) :
    C.IsPushablePart L (L \ M) where
  subset := Finset.sdiff_subset
  next_mem d := by rw [Finset.mem_sdiff, Finset.mem_sdiff, h.next_mem, hp.next_mem]
  flip_mem d hd hL := Finset.mem_sdiff.2 ⟨hL, fun hm => (Finset.mem_sdiff.1 hd).2
    (C.flip_flip d ▸ hp.flip_mem _ hm ((C.flip_flip d).symm ▸ (Finset.mem_sdiff.1 hd).1))⟩
  glue_mem d hd := Finset.mem_sdiff.2 ⟨(h.flip_glue_mem d).2 (Finset.mem_sdiff.1 hd).1,
    fun hm => (Finset.mem_sdiff.1 hd).2 (C.glue_glue d ▸ hp.glue_mem _ hm)⟩

/-- A mark near a tail of a part is one of the set. -/
theorem isTailMark (hp : C.IsPushablePart L M) (h : C.IsPushable L) {d : Fin C.size}
    (hd : IsTailMark M d) : IsTailMark L d := by
  obtain ⟨h₁, h₂, h₃⟩ := hd
  have hnn : C.next (C.next⁻¹ d) = d := C.next.apply_symm_apply d
  refine ⟨fun e => h₁ ?_, fun e => h₂ ?_, hp.subset h₃⟩
  · have := hp.flip_mem _ h₃ (by rw [C.flip_flip]; exact (h.next_mem _).1 (by rwa [hnn]))
    rw [C.flip_flip] at this
    exact hnn ▸ (hp.next_mem _).2 this
  · have hu : C.next⁻¹ (C.flip (C.next⁻¹ d)) ∈ M := (hp.next_mem _).1
      (by rwa [show C.next (C.next⁻¹ (C.flip (C.next⁻¹ d))) = C.flip (C.next⁻¹ d) from
        C.next.apply_symm_apply _])
    have hid : C.flip (C.next⁻¹ (C.flip (C.next⁻¹ d))) = C.next (C.flip d) := by
      rw [flip_next_inv_flip, hnn]
    have := hp.flip_mem _ hu (hid ▸ (h.next_mem _).2 e)
    rw [hid, hp.next_mem] at this
    exact this

/-- The marks near tails of the set are those of the part and those of the rest. -/
theorem isTailMark_iff (hp : C.IsPushablePart L M) (h : C.IsPushable L) (d : Fin C.size) :
    IsTailMark L d ↔ IsTailMark M d ∨ IsTailMark (L \ M) d := by
  refine ⟨fun ⟨h₁, h₂, h₃⟩ => ?_, Or.rec (hp.isTailMark h) ((hp.compl h).isTailMark h)⟩
  by_cases hm : C.flip (C.next⁻¹ d) ∈ M
  · exact .inl ⟨fun e => h₁ (hp.subset e), fun e => h₂ (hp.subset e), hm⟩
  · exact .inr ⟨fun e => h₁ (Finset.mem_sdiff.1 e).1, fun e => h₂ (Finset.mem_sdiff.1 e).1,
      Finset.mem_sdiff.2 ⟨h₃, hm⟩⟩

/-- The marks near heads of the set are those of the part and those of the rest. -/
theorem isHeadMark_iff (hp : C.IsPushablePart L M) (h : C.IsPushable L) (d : Fin C.size) :
    IsHeadMark L d ↔ IsHeadMark M d ∨ IsHeadMark (L \ M) d := by
  rw [← h.isTailMark_flip, ← (hp.pushable h).isTailMark_flip,
    ← ((hp.compl h).pushable h).isTailMark_flip, hp.isTailMark_iff h]

/-- A mark is of one of the parts only. -/
theorem not_isTailMark_compl {d : Fin C.size} (hd : IsTailMark M d) : ¬ IsTailMark (L \ M) d :=
  fun e => (Finset.mem_sdiff.1 e.2.2).2 hd.2.2

/-- A mark is of one of the parts only. -/
theorem not_isHeadMark_compl {d : Fin C.size} (hd : IsHeadMark M d) : ¬ IsHeadMark (L \ M) d :=
  fun e => (Finset.mem_sdiff.1 e.2.2).2 hd.2.2

/-- **Numbers of points add up.** -/
theorem count_pushoff_add (hp : C.IsPushablePart L M) (h : C.IsPushable L) (d : Fin C.size) :
    (pushoff h).count d =
      (pushoff (hp.pushable h)).count d + (pushoff ((hp.compl h).pushable h)).count d := by
  classical
  show markCount (IsTailMark L) (IsHeadMark L) d = markCount (IsTailMark M) (IsHeadMark M) d +
    markCount (IsTailMark (L \ M)) (IsHeadMark (L \ M)) d
  simp only [markCount, hp.isTailMark_iff h, hp.isHeadMark_iff h]
  by_cases ht : IsTailMark M d <;> by_cases hh : IsHeadMark M d <;>
    (simp [ht, hh, not_isTailMark_compl, not_isHeadMark_compl]; try omega)

/-- **Signed numbers of points add up.** -/
theorem signedCount_pushoff_add (hp : C.IsPushablePart L M) (h : C.IsPushable L)
    (d : Fin C.size) :
    (pushoff h).signedCount markSide d = (pushoff (hp.pushable h)).signedCount markSide d +
      (pushoff ((hp.compl h).pushable h)).signedCount markSide d := by
  classical
  simp only [pushoff, signedCount_markSide, hp.isTailMark_iff h, hp.isHeadMark_iff h]
  by_cases ht : IsTailMark M d <;> by_cases hh : IsHeadMark M d <;>
    simp [ht, hh, not_isTailMark_compl, not_isHeadMark_compl] <;> ring

/-- Crossings add up. -/
theorem crossings_pushoff_add (hp : C.IsPushablePart L M) (h : C.IsPushable L) :
    (pushoff h).crossings =
      (pushoff (hp.pushable h)).crossings + (pushoff ((hp.compl h).pushable h)).crossings := by
  have e₁ := (pushoff h).two_mul_crossings
  have e₂ := (pushoff (hp.pushable h)).two_mul_crossings
  have e₃ := (pushoff ((hp.compl h).pushable h)).two_mul_crossings
  rw [Finset.sum_congr rfl fun d _ => hp.count_pushoff_add h d, Finset.sum_add_distrib] at e₁
  omega

/-- Regions add up. -/
theorem regionCount_add (hp : C.IsPushablePart L M) (h : C.IsPushable L) :
    C.regionCount L = C.regionCount M + C.regionCount (L \ M) := by
  let K : Set {d // d ∈ L} := {x | x.1 ∈ M}
  have hsat : ((Perm.SameCycle.setoid C.next).comap Subtype.val).IsSaturated K :=
    fun x y e hx => ((hp.pushable h).mem_iff_of_sameRegion e).2 hx
  rw [regionCount, NormalSurfaces.card_quotient_eq_add_of_isSaturated _ hsat]
  let e₁ : K ≃ {d // d ∈ M} :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun x => ⟨⟨x.1, hp.subset x.2⟩, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e₂ : (Kᶜ : Set _) ≃ {d // d ∈ L \ M} :=
    { toFun := fun x => ⟨x.1.1, Finset.mem_sdiff.2 ⟨x.1.2, x.2⟩⟩
      invFun := fun x => ⟨⟨x.1, (Finset.mem_sdiff.1 x.2).1⟩, (Finset.mem_sdiff.1 x.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact congrArg₂ (· + ·) (Nat.card_congr (Quotient.congr e₁ fun _ _ => Iff.rfl))
    (Nat.card_congr (Quotient.congr e₂ fun _ _ => Iff.rfl))

/-- Inner edges add up. -/
theorem innerEdgeEnds_add (hp : C.IsPushablePart L M) :
    C.innerEdgeEnds L = C.innerEdgeEnds M + C.innerEdgeEnds (L \ M) := by
  classical
  simp only [innerEdgeEnds]
  rw [← Finset.card_filter_add_card_filter_not (fun d => d ∈ M), Finset.filter_filter,
    Finset.filter_filter]
  congr 2 <;> ext d <;> simp only [Finset.mem_filter, Finset.mem_sdiff]
  · exact ⟨fun ⟨_, hf, hd⟩ => ⟨hd, hp.flip_mem d hd hf⟩,
      fun ⟨hd, hf⟩ => ⟨hp.subset hd, hp.subset hf, hd⟩⟩
  · refine ⟨fun ⟨hL, hf, hd⟩ => ⟨⟨hL, hd⟩, hf, fun hm => hd ?_⟩,
      fun ⟨⟨hL, hd⟩, hf, _⟩ => ⟨hL, hf, hd⟩⟩
    exact C.flip_flip d ▸ hp.flip_mem _ hm ((C.flip_flip d).symm ▸ hL)

/-- **Keys add up.** -/
theorem pushoffKey_add (hp : C.IsPushablePart L M) (h : C.IsPushable L) :
    pushoffKey h = pushoffKey (hp.pushable h) + pushoffKey ((hp.compl h).pushable h) := by
  simp only [pushoffKey, hp.crossings_pushoff_add h, hp.regionCount_add h, hp.innerEdgeEnds_add,
    show (pushoff h).count = (pushoff (hp.pushable h)).count +
      (pushoff ((hp.compl h).pushable h)).count from funext (hp.count_pushoff_add h), linKey_add]
  push_cast
  ring

/-- A part has no corner with three of its regions if the set has none. -/
theorem free (hp : C.IsPushablePart L M)
    (hfree : ∀ d ∈ L, C.flip d ∈ L → C.flip (C.next d) ∉ L) :
    ∀ d ∈ M, C.flip d ∈ M → C.flip (C.next d) ∉ M :=
  fun d hd hd' e => hfree d (hp.subset hd) (hp.subset hd') (hp.subset e)

end IsPushablePart

/-- **The regions joined to one** make up a part, connected in itself. -/
theorem exists_isPushablePart (h : C.IsPushable L) {y : Fin C.size} (hy : y ∈ L) :
    ∃ M, C.IsPushablePart L M ∧ y ∈ M ∧ ∀ a b : {d // d ∈ M},
      Relation.EqvGen (fun a b : {d // d ∈ M} => b.1 = C.next a.1 ∨ b.1 = C.flip a.1 ∨
        b.1 = C.flip (C.glue (C.flip a.1))) a b := by
  classical
  let R := fun a b : {d // d ∈ L} =>
    b.1 = C.next a.1 ∨ b.1 = C.flip a.1 ∨ b.1 = C.flip (C.glue (C.flip a.1))
  let M := L.filter fun d => ∃ hd : d ∈ L, Relation.EqvGen R ⟨y, hy⟩ ⟨d, hd⟩
  have hmem : ∀ a : {d // d ∈ L}, a.1 ∈ M ↔ Relation.EqvGen R ⟨y, hy⟩ a := fun a =>
    ⟨fun e => (Finset.mem_filter.1 e).2.2, fun e => Finset.mem_filter.2 ⟨a.2, a.2, e⟩⟩
  have hsub : M ⊆ L := Finset.filter_subset _ _
  have hstep : ∀ a b : {d // d ∈ L}, R a b → (b.1 ∈ M ↔ a.1 ∈ M) := fun a b e => by
    rw [hmem, hmem]
    exact ⟨fun e' => .trans _ _ _ e' (.symm _ _ (.rel _ _ e)),
      fun e' => .trans _ _ _ e' (.rel _ _ e)⟩
  refine ⟨M, ⟨hsub, fun d => ⟨fun e => ?_, fun e => ?_⟩, fun d hd hL => ?_, fun d hd => ?_⟩,
    (hmem ⟨y, hy⟩).2 (.refl _), fun a b => ?_⟩
  · exact (hstep ⟨d, (h.next_mem d).1 (hsub e)⟩ ⟨_, hsub e⟩ (.inl rfl)).1 e
  · exact (hstep ⟨d, hsub e⟩ ⟨_, (h.next_mem d).2 (hsub e)⟩ (.inl rfl)).2 e
  · exact (hstep ⟨d, hsub hd⟩ ⟨_, hL⟩ (.inr (.inl rfl))).2 hd
  · exact (hstep ⟨_, hsub hd⟩ ⟨_, (h.flip_glue_mem d).2 (hsub hd)⟩
      (.inr (.inr (by rw [C.flip_flip])))).2 hd
  · let R' := fun a b : {d // d ∈ M} =>
      b.1 = C.next a.1 ∨ b.1 = C.flip a.1 ∨ b.1 = C.flip (C.glue (C.flip a.1))
    have key : ∀ u v, Relation.EqvGen R u v → ∀ (hu : u.1 ∈ M) (hv : v.1 ∈ M),
        Relation.EqvGen R' ⟨u.1, hu⟩ ⟨v.1, hv⟩ := fun u v e => by
      induction e with
      | rel u v e => exact fun hu hv => .rel _ _ e
      | refl u => exact fun _ _ => .refl _
      | symm u v _ ih => exact fun hu hv => .symm _ _ (ih hv hu)
      | trans u v w huv _ ih ih' =>
        intro hu hw
        have hv : v.1 ∈ M := (hmem v).2 (.trans _ _ _ ((hmem u).1 hu) huv)
        exact .trans _ _ _ (ih hu hv) (ih' hv hw)
    exact key ⟨a.1, hsub a.2⟩ ⟨b.1, hsub b.2⟩
      (.trans _ _ _ (.symm _ _ ((hmem ⟨a.1, hsub a.2⟩).1 a.2)) ((hmem ⟨b.1, hsub b.2⟩).1 b.2))
      a.2 b.2

end NormalSurfaces.Knottedness.PatternedComplex
