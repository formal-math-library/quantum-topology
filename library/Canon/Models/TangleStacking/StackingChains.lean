import Canon.Models.TangleStacking.ChainWalk
import Canon.Topology.Knot.RibbonTangle.Core

open Set

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle ChainWalk

variable {Lab : Type w}

/-- The label and direction at a top slot. -/
theorem target_getElem_of_slot {T : RibbonTangle Lab} {b : Fin T.bands} {e : Bool}
    {k : Fin T.target.length} (hk : T.slot (b, e) = .inr k) :
    T.target[k] = (T.label (.inl b), e) := by
  have := T.slot_spec b e
  rw [hk] at this
  exact this.1

/-- The label and direction at a bottom slot. -/
theorem source_getElem_of_slot {T : RibbonTangle Lab} {b : Fin T.bands} {e : Bool}
    {k : Fin T.source.length} (hk : T.slot (b, e) = .inl k) :
    T.source[k] = (T.label (.inl b), !e) := by
  have := T.slot_spec b e
  rw [hk] at this
  exact this.1

variable (T₁ T₂ : RibbonTangle Lab)

/-- The bands of the two factors. -/
abbrev StackPiece : Type := Fin T₁.bands ⊕ Fin T₂.bands

/-- The seam has as many slots seen from below as from above. -/
theorem seam_length_eq (h : T₁.target = T₂.source) : T₁.target.length = T₂.source.length :=
  congrArg List.length h

/-- The end of a band of `T₂` at the bottom slot `k` of the seam. -/
def upperAt (h : T₁.target = T₂.source) (k : Fin T₁.target.length) : Fin T₂.bands × Bool :=
  T₂.slot.symm (.inl (Fin.cast (seam_length_eq T₁ T₂ h) k))

/-- The end of a band of `T₁` at the top slot `k` of the seam. -/
def lowerAt (h : T₁.target = T₂.source) (k : Fin T₂.source.length) : Fin T₁.bands × Bool :=
  T₁.slot.symm (.inr (Fin.cast (seam_length_eq T₁ T₂ h).symm k))

/-- The band after a band: across the seam from its end `t = 1`; none when that end lies at a
bottom slot of `T₁` or a top slot of `T₂`. -/
def stackNext (h : T₁.target = T₂.source) : StackPiece T₁ T₂ → Option (StackPiece T₁ T₂)
  | .inl b => (T₁.slot (b, true)).elim (fun _ => none) fun k => some (.inr (upperAt T₁ T₂ h k).1)
  | .inr b => (T₂.slot (b, true)).elim (fun k => some (.inl (lowerAt T₁ T₂ h k).1)) fun _ => none

variable {T₁ T₂} {h : T₁.target = T₂.source}

/-- The two sides of a seam slot: the slot of `T₁` and of `T₂` carry the same entry. -/
theorem seam_getElem (k : Fin T₁.target.length) :
    T₁.target[k] = T₂.source[Fin.cast (seam_length_eq T₁ T₂ h) k] := by
  simp only [Fin.getElem_fin, Fin.val_cast]
  exact List.getElem_of_eq h _

/-- The band above a top slot of `T₁` is entered in the direction of the band below, and carries
its label. -/
theorem upperAt_spec {b : Fin T₁.bands} {e : Bool} {k : Fin T₁.target.length}
    (hk : T₁.slot (b, e) = .inr k) :
    T₂.slot (upperAt T₁ T₂ h k) = .inl (Fin.cast (seam_length_eq T₁ T₂ h) k) ∧
      (upperAt T₁ T₂ h k).2 = !e ∧
      T₂.label (.inl (upperAt T₁ T₂ h k).1) = T₁.label (.inl b) := by
  have hs : T₂.slot ((upperAt T₁ T₂ h k).1, (upperAt T₁ T₂ h k).2) =
      .inl (Fin.cast (seam_length_eq T₁ T₂ h) k) := T₂.slot.apply_symm_apply _
  have h1 := target_getElem_of_slot hk
  have h2 := source_getElem_of_slot hs
  rw [seam_getElem (h := h), h2, Prod.mk.injEq] at h1
  exact ⟨hs, by rw [← h1.2, Bool.not_not], h1.1⟩

/-- The band below a bottom slot of `T₂` is entered in the direction of the band above, and
carries its label. -/
theorem lowerAt_spec {b : Fin T₂.bands} {e : Bool} {k : Fin T₂.source.length}
    (hk : T₂.slot (b, e) = .inl k) :
    T₁.slot (lowerAt T₁ T₂ h k) = .inr (Fin.cast (seam_length_eq T₁ T₂ h).symm k) ∧
      (lowerAt T₁ T₂ h k).2 = !e ∧
      T₁.label (.inl (lowerAt T₁ T₂ h k).1) = T₂.label (.inl b) := by
  have hs : T₁.slot ((lowerAt T₁ T₂ h k).1, (lowerAt T₁ T₂ h k).2) =
      .inr (Fin.cast (seam_length_eq T₁ T₂ h).symm k) := T₁.slot.apply_symm_apply _
  have h1 := source_getElem_of_slot hk
  have h2 := target_getElem_of_slot hs
  have h3 : T₁.target[Fin.cast (seam_length_eq T₁ T₂ h).symm k] = T₂.source[k] := by
    simp only [Fin.getElem_fin, Fin.val_cast]
    exact List.getElem_of_eq h _
  rw [h2, h1, Prod.mk.injEq] at h3
  exact ⟨hs, h3.2, h3.1⟩

/-- `stackNext` from a band of `T₁`, through the seam. -/
theorem stackNext_inl_eq_some {b : Fin T₁.bands} {q : StackPiece T₁ T₂}
    (hq : stackNext T₁ T₂ h (.inl b) = some q) :
    ∃ k, T₁.slot (b, true) = .inr k ∧ q = .inr (upperAt T₁ T₂ h k).1 := by
  cases hb : T₁.slot (b, true) with
  | inl k => simp [stackNext, hb] at hq
  | inr k =>
    refine ⟨k, rfl, ?_⟩
    simp only [stackNext, hb, Sum.elim_inr, Option.some.injEq] at hq
    exact hq.symm

/-- `stackNext` from a band of `T₂`, through the seam. -/
theorem stackNext_inr_eq_some {b : Fin T₂.bands} {q : StackPiece T₁ T₂}
    (hq : stackNext T₁ T₂ h (.inr b) = some q) :
    ∃ k, T₂.slot (b, true) = .inl k ∧ q = .inl (lowerAt T₁ T₂ h k).1 := by
  cases hb : T₂.slot (b, true) with
  | inr k => simp [stackNext, hb] at hq
  | inl k =>
    refine ⟨k, rfl, ?_⟩
    simp only [stackNext, hb, Sum.elim_inl, Option.some.injEq] at hq
    exact hq.symm

/-- `stackNext` of a band of `T₁` whose end `t = 1` lies at a top slot. -/
theorem stackNext_inl_of_slot {b : Fin T₁.bands} {k : Fin T₁.target.length}
    (hk : T₁.slot (b, true) = .inr k) :
    stackNext T₁ T₂ h (.inl b) = some (.inr (upperAt T₁ T₂ h k).1) := by
  simp only [stackNext, hk, Sum.elim_inr]

/-- `stackNext` of a band of `T₂` whose end `t = 1` lies at a bottom slot. -/
theorem stackNext_inr_of_slot {b : Fin T₂.bands} {k : Fin T₂.source.length}
    (hk : T₂.slot (b, true) = .inl k) :
    stackNext T₁ T₂ h (.inr b) = some (.inl (lowerAt T₁ T₂ h k).1) := by
  simp only [stackNext, hk, Sum.elim_inl]

/-- The band after a band of `T₁` is entered at its end `t = 0`, at the same seam slot. -/
theorem slot_of_stackNext_inl {b : Fin T₁.bands} {c : Fin T₂.bands}
    (hq : stackNext T₁ T₂ h (.inl b) = some (.inr c)) :
    ∃ k, T₁.slot (b, true) = .inr k ∧
      T₂.slot (c, false) = .inl (Fin.cast (seam_length_eq T₁ T₂ h) k) ∧
      T₂.label (.inl c) = T₁.label (.inl b) := by
  obtain ⟨k, hk, hc⟩ := stackNext_inl_eq_some hq
  obtain ⟨h1, h2, h3⟩ := upperAt_spec (h := h) hk
  have hc' : c = (upperAt T₁ T₂ h k).1 := Sum.inr.inj hc
  refine ⟨k, hk, ?_, hc' ▸ h3⟩
  rw [hc', ← h1]
  congr 1
  exact Prod.ext rfl h2.symm

/-- The band after a band of `T₂` is entered at its end `t = 0`, at the same seam slot. -/
theorem slot_of_stackNext_inr {b : Fin T₂.bands} {c : Fin T₁.bands}
    (hq : stackNext T₁ T₂ h (.inr b) = some (.inl c)) :
    ∃ k, T₂.slot (b, true) = .inl k ∧
      T₁.slot (c, false) = .inr (Fin.cast (seam_length_eq T₁ T₂ h).symm k) ∧
      T₁.label (.inl c) = T₂.label (.inl b) := by
  obtain ⟨k, hk, hc⟩ := stackNext_inr_eq_some hq
  obtain ⟨h1, h2, h3⟩ := lowerAt_spec (h := h) hk
  have hc' : c = (lowerAt T₁ T₂ h k).1 := Sum.inl.inj hc
  refine ⟨k, hk, ?_, hc' ▸ h3⟩
  rw [hc', ← h1]
  congr 1
  exact Prod.ext rfl h2.symm

/-- `stackNext` never stays in one factor. -/
theorem stackNext_inl_ne_inl (b c : Fin T₁.bands) :
    stackNext T₁ T₂ h (.inl b) ≠ some (.inl c) := fun hq => by
  obtain ⟨k, -, hc⟩ := stackNext_inl_eq_some hq
  cases hc

/-- `stackNext` never stays in one factor. -/
theorem stackNext_inr_ne_inr (b c : Fin T₂.bands) :
    stackNext T₁ T₂ h (.inr b) ≠ some (.inr c) := fun hq => by
  obtain ⟨k, -, hc⟩ := stackNext_inr_eq_some hq
  cases hc

/-- `stackNext` is injective where it is defined. -/
theorem partialInj_stackNext : PartialInj (stackNext T₁ T₂ h) := by
  intro p q r hp hq
  rcases p with b | b <;> rcases q with c | c <;> rcases r with d | d
  · exact absurd hp (stackNext_inl_ne_inl b d)
  · obtain ⟨k₁, hk₁, hd₁, -⟩ := slot_of_stackNext_inl hp
    obtain ⟨k₂, hk₂, hd₂, -⟩ := slot_of_stackNext_inl hq
    rw [hd₁] at hd₂
    have hkk : k₁ = k₂ := Fin.ext (by simpa using congrArg Fin.val (Sum.inl.inj hd₂))
    subst hkk
    rw [← hk₂] at hk₁
    exact congrArg Sum.inl (congrArg Prod.fst (T₁.slot.injective hk₁))
  · exact absurd hp (stackNext_inl_ne_inl b d)
  · exact absurd hq (stackNext_inr_ne_inr c d)
  · exact absurd hq (stackNext_inl_ne_inl c d)
  · exact absurd hp (stackNext_inr_ne_inr b d)
  · obtain ⟨k₁, hk₁, hd₁, -⟩ := slot_of_stackNext_inr hp
    obtain ⟨k₂, hk₂, hd₂, -⟩ := slot_of_stackNext_inr hq
    rw [hd₁] at hd₂
    have hkk : k₁ = k₂ := Fin.ext (by simpa using congrArg Fin.val (Sum.inr.inj hd₂))
    subst hkk
    rw [← hk₂] at hk₁
    exact congrArg Sum.inr (congrArg Prod.fst (T₂.slot.injective hk₁))
  · exact absurd hp (stackNext_inr_ne_inr b d)

/-- A band of `T₁` starts a chain exactly when its end `t = 0` lies at a bottom slot. -/
theorem isStart_inl_iff (b : Fin T₁.bands) :
    IsStart (stackNext T₁ T₂ h) (.inl b) ↔ ∃ k, T₁.slot (b, false) = .inl k := by
  constructor
  · intro hs
    cases hb : T₁.slot (b, false) with
    | inl k => exact ⟨k, rfl⟩
    | inr k =>
      exfalso
      obtain ⟨h1, h2, -⟩ := upperAt_spec (h := h) hb
      set c := upperAt T₁ T₂ h k
      have hc : T₂.slot (c.1, true) = .inl (Fin.cast (seam_length_eq T₁ T₂ h) k) := by
        rw [← h1]
        congr 1
        exact Prod.ext rfl (by rw [h2]; rfl)
      apply hs (.inr c.1)
      rw [stackNext_inr_of_slot hc]
      congr 2
      have : lowerAt T₁ T₂ h (Fin.cast (seam_length_eq T₁ T₂ h) k) = (b, false) := by
        unfold lowerAt
        rw [Equiv.symm_apply_eq, hb]
        rfl
      rw [this]
  · rintro ⟨k, hk⟩ q hq
    rcases q with c | c
    · exact stackNext_inl_ne_inl c b hq
    · obtain ⟨k', -, hb, -⟩ := slot_of_stackNext_inr hq
      rw [hk] at hb
      cases hb

/-- A band of `T₂` starts a chain exactly when its end `t = 0` lies at a top slot. -/
theorem isStart_inr_iff (b : Fin T₂.bands) :
    IsStart (stackNext T₁ T₂ h) (.inr b) ↔ ∃ k, T₂.slot (b, false) = .inr k := by
  constructor
  · intro hs
    cases hb : T₂.slot (b, false) with
    | inr k => exact ⟨k, rfl⟩
    | inl k =>
      exfalso
      obtain ⟨h1, h2, -⟩ := lowerAt_spec (h := h) hb
      set c := lowerAt T₁ T₂ h k
      have hc : T₁.slot (c.1, true) = .inr (Fin.cast (seam_length_eq T₁ T₂ h).symm k) := by
        rw [← h1]
        congr 1
        exact Prod.ext rfl (by rw [h2]; rfl)
      apply hs (.inl c.1)
      rw [stackNext_inl_of_slot hc]
      congr 2
      have : upperAt T₁ T₂ h (Fin.cast (seam_length_eq T₁ T₂ h).symm k) = (b, false) := by
        unfold upperAt
        rw [Equiv.symm_apply_eq, hb]
        rfl
      rw [this]
  · rintro ⟨k, hk⟩ q hq
    rcases q with c | c
    · obtain ⟨k', -, hb, -⟩ := slot_of_stackNext_inl hq
      rw [hk] at hb
      cases hb
    · exact stackNext_inr_ne_inr c b hq

/-- A band of `T₁` ends a chain exactly when its end `t = 1` lies at a bottom slot. -/
theorem stackNext_inl_eq_none_iff (b : Fin T₁.bands) :
    stackNext T₁ T₂ h (.inl b) = none ↔ ∃ k, T₁.slot (b, true) = .inl k := by
  cases hb : T₁.slot (b, true) with
  | inl k => simp [stackNext, hb]
  | inr k => simp [stackNext, hb]

/-- A band of `T₂` ends a chain exactly when its end `t = 1` lies at a top slot. -/
theorem stackNext_inr_eq_none_iff (b : Fin T₂.bands) :
    stackNext T₁ T₂ h (.inr b) = none ↔ ∃ k, T₂.slot (b, true) = .inr k := by
  cases hb : T₂.slot (b, true) with
  | inl k => simp [stackNext, hb]
  | inr k => simp [stackNext, hb]

/-- The bands of both factors form a finite type. -/
instance : Finite (StackPiece T₁ T₂) := inferInstance

variable (T₁ T₂ h) in
/-- A chain of bands through the seam: the bands of both factors, joined end to end. -/
abbrev StackChainStart : Type := {p : StackPiece T₁ T₂ // IsStart (stackNext T₁ T₂ h) p}

variable (T₁ T₂ h) in
/-- The new annuli of a stacking: the cycles of bands through the seam. -/
def stackCycle : Equiv.Perm (CyclePoint (stackNext T₁ T₂ h)) :=
  cyclePerm partialInj_stackNext

end TangleStacking
