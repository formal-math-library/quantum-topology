import Canon.Models.TangleStacking.StackingData

open Set

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle ChainWalk

variable {Lab : Type w} {T₁ T₂ : RibbonTangle Lab} {h : T₁.target = T₂.source}

variable (T₁ T₂) in
/-- The band end of a factor at an outer slot. -/
def outerEnd : Fin T₁.source.length ⊕ Fin T₂.target.length → StackPiece T₁ T₂ × Bool
  | .inl k => (.inl (T₁.slot.symm (.inl k)).1, (T₁.slot.symm (.inl k)).2)
  | .inr k => (.inr (T₂.slot.symm (.inr k)).1, (T₂.slot.symm (.inr k)).2)

/-- An end `t = 0` at an outer slot begins a chain. -/
theorem isStart_outerEnd {x : Fin T₁.source.length ⊕ Fin T₂.target.length}
    (he : (outerEnd T₁ T₂ x).2 = false) : IsStart (stackNext T₁ T₂ h) (outerEnd T₁ T₂ x).1 := by
  rcases x with k | k
  · have hb : T₁.slot ((T₁.slot.symm (.inl k)).1, (T₁.slot.symm (.inl k)).2) = .inl k :=
      T₁.slot.apply_symm_apply _
    simp only [outerEnd] at he ⊢
    rw [he] at hb
    exact (isStart_inl_iff _).2 ⟨k, hb⟩
  · have hb : T₂.slot ((T₂.slot.symm (.inr k)).1, (T₂.slot.symm (.inr k)).2) = .inr k :=
      T₂.slot.apply_symm_apply _
    simp only [outerEnd] at he ⊢
    rw [he] at hb
    exact (isStart_inr_iff _).2 ⟨k, hb⟩

/-- An end `t = 1` at an outer slot ends a chain. -/
theorem stackNext_outerEnd {x : Fin T₁.source.length ⊕ Fin T₂.target.length}
    (he : (outerEnd T₁ T₂ x).2 = true) : stackNext T₁ T₂ h (outerEnd T₁ T₂ x).1 = none := by
  rcases x with k | k
  · have hb : T₁.slot ((T₁.slot.symm (.inl k)).1, (T₁.slot.symm (.inl k)).2) = .inl k :=
      T₁.slot.apply_symm_apply _
    simp only [outerEnd] at he ⊢
    rw [he] at hb
    exact (stackNext_inl_eq_none_iff _).2 ⟨k, hb⟩
  · have hb : T₂.slot ((T₂.slot.symm (.inr k)).1, (T₂.slot.symm (.inr k)).2) = .inr k :=
      T₂.slot.apply_symm_apply _
    simp only [outerEnd] at he ⊢
    rw [he] at hb
    exact (stackNext_inr_eq_none_iff _).2 ⟨k, hb⟩

/-- The outer end map is injective. -/
theorem outerEnd_injective : Function.Injective (outerEnd T₁ T₂) := by
  intro x y hxy
  rcases x with k | k <;> rcases y with k' | k' <;> simp only [outerEnd, Prod.mk.injEq] at hxy
  · have : T₁.slot.symm (.inl k) = T₁.slot.symm (.inl k') :=
      Prod.ext (Sum.inl.inj hxy.1) hxy.2
    exact congrArg Sum.inl (Sum.inl.inj (T₁.slot.symm.injective this))
  · exact absurd hxy.1 Sum.inl_ne_inr
  · exact absurd hxy.1 Sum.inr_ne_inl
  · have : T₂.slot.symm (.inr k) = T₂.slot.symm (.inr k') :=
      Prod.ext (Sum.inr.inj hxy.1) hxy.2
    exact congrArg Sum.inr (Sum.inr.inj (T₂.slot.symm.injective this))

variable (h) in
/-- The chain through a piece that lies on a path. -/
def chainOf {p : StackPiece T₁ T₂} (hp : OnPath (stackNext T₁ T₂ h) p) :
    StackChainStart T₁ T₂ h :=
  ⟨hp.choose, hp.choose_spec.1⟩

/-- The chain through a piece passes through it. -/
theorem chainOf_spec {p : StackPiece T₁ T₂} (hp : OnPath (stackNext T₁ T₂ h) p) :
    ∃ i, walk (stackNext T₁ T₂ h) (chainOf h hp).1 i = some p :=
  hp.choose_spec.2

variable (T₁ T₂ h) in
/-- The end of a composite band at an outer slot: the chain begun there (end `t = 0`) or ended
there (end `t = 1`). -/
def outerChain (x : Fin T₁.source.length ⊕ Fin T₂.target.length) : StackChainStart T₁ T₂ h × Bool :=
  if he : (outerEnd T₁ T₂ x).2 = true then
    (chainOf h (onPath_of_next_eq_none (stackNext_outerEnd (h := h) he)), true)
  else (⟨(outerEnd T₁ T₂ x).1, isStart_outerEnd (Bool.eq_false_iff.2 he)⟩, false)

/-- The last piece of a chain has no successor, so its end `t = 1` lies at an outer slot. -/
theorem last_piece_next (st : StackChainStart T₁ T₂ h) :
    stackNext T₁ T₂ h (piece (stackNext T₁ T₂ h) st.1 (chainLen (stackNext T₁ T₂ h) st.1 - 1)) =
      none :=
  next_piece_last partialInj_stackNext st.2

/-- A chain that passes through a piece with no successor has that piece last. -/
theorem piece_last_of_walk {st : StackChainStart T₁ T₂ h} {p : StackPiece T₁ T₂} {i : ℕ}
    (hi : walk (stackNext T₁ T₂ h) st.1 i = some p) (hp : stackNext T₁ T₂ h p = none) :
    piece (stackNext T₁ T₂ h) st.1 (chainLen (stackNext T₁ T₂ h) st.1 - 1) = p := by
  have hL := chainLen_eq_of_walk partialInj_stackNext st.2 hi hp
  rw [hL, Nat.add_sub_cancel]
  have := walk_eq_piece partialInj_stackNext st.2 (i := i) (by omega)
  rw [hi] at this
  exact (Option.some.inj this).symm

/-- The chain found through a piece is the chain one started from. -/
theorem chainOf_eq {st : StackChainStart T₁ T₂ h} {p : StackPiece T₁ T₂} {i : ℕ}
    (hi : walk (stackNext T₁ T₂ h) st.1 i = some p) (hp : OnPath (stackNext T₁ T₂ h) p) :
    chainOf h hp = st := by
  obtain ⟨j, hj⟩ := chainOf_spec hp
  exact Subtype.ext (eq_of_walk_eq partialInj_stackNext (chainOf h hp).2 st.2 hj hi).1

/-- The outer chain map is injective. -/
theorem outerChain_injective : Function.Injective (outerChain T₁ T₂ h) := by
  intro x y hxy
  apply outerEnd_injective
  unfold outerChain at hxy
  by_cases hx : (outerEnd T₁ T₂ x).2 = true <;> by_cases hy : (outerEnd T₁ T₂ y).2 = true <;>
    simp only [hx, hy, dif_pos, dif_neg, not_false_eq_true, Prod.mk.injEq,
      Bool.true_eq_false, Bool.false_eq_true, and_false] at hxy
  ·
    have hcx := chainOf_spec (onPath_of_next_eq_none (stackNext_outerEnd (h := h) hx))
    have hcy := chainOf_spec (onPath_of_next_eq_none (stackNext_outerEnd (h := h) hy))
    obtain ⟨i, hi⟩ := hcx
    obtain ⟨j, hj⟩ := hcy
    rw [hxy.1] at hi
    have e1 := piece_last_of_walk hi (stackNext_outerEnd (h := h) hx)
    have e2 := piece_last_of_walk hj (stackNext_outerEnd (h := h) hy)
    exact Prod.ext (e1.symm.trans e2) (hx.trans hy.symm)
  ·
    have := congrArg Subtype.val hxy.1
    exact Prod.ext this ((Bool.eq_false_iff.2 hx).trans (Bool.eq_false_iff.2 hy).symm)

/-- The band end of `T₁` at its bottom slot `k`. -/
theorem outerEnd_inl {b : Fin T₁.bands} {e : Bool} {k : Fin T₁.source.length}
    (hk : T₁.slot (b, e) = .inl k) : outerEnd T₁ T₂ (.inl k) = (.inl b, e) := by
  have : T₁.slot.symm (.inl k) = (b, e) := by rw [Equiv.symm_apply_eq]; exact hk.symm
  simp only [outerEnd, this]

/-- The band end of `T₂` at its top slot `k`. -/
theorem outerEnd_inr {b : Fin T₂.bands} {e : Bool} {k : Fin T₂.target.length}
    (hk : T₂.slot (b, e) = .inr k) : outerEnd T₁ T₂ (.inr k) = (.inr b, e) := by
  have : T₂.slot.symm (.inr k) = (b, e) := by rw [Equiv.symm_apply_eq]; exact hk.symm
  simp only [outerEnd, this]

/-- An outer end `t = 0` is sent to the chain it begins. -/
theorem outerChain_of_start {x : Fin T₁.source.length ⊕ Fin T₂.target.length}
    {st : StackChainStart T₁ T₂ h} (hx : outerEnd T₁ T₂ x = (st.1, false)) :
    outerChain T₁ T₂ h x = (st, false) := by
  have he : ¬ (outerEnd T₁ T₂ x).2 = true := by rw [hx]; simp
  unfold outerChain
  rw [dif_neg he]
  exact Prod.ext (Subtype.ext (by simp only [hx])) rfl

/-- An outer end `t = 1` is sent to the chain it ends. -/
theorem outerChain_of_end {x : Fin T₁.source.length ⊕ Fin T₂.target.length}
    {st : StackChainStart T₁ T₂ h} {p : StackPiece T₁ T₂} {i : ℕ}
    (hx : outerEnd T₁ T₂ x = (p, true)) (hi : walk (stackNext T₁ T₂ h) st.1 i = some p) :
    outerChain T₁ T₂ h x = (st, true) := by
  have he : (outerEnd T₁ T₂ x).2 = true := by rw [hx]
  unfold outerChain
  rw [dif_pos he]
  refine Prod.ext (chainOf_eq (i := i) ?_ _) rfl
  rw [hi, hx]

/-- Every end of a composite band lies at an outer slot. -/
theorem outerChain_surjective : Function.Surjective (outerChain T₁ T₂ h) := by
  rintro ⟨st, e⟩
  cases e with
  | false =>
    rcases hst : st.1 with b | b
    · obtain ⟨k, hk⟩ := (isStart_inl_iff b).1 (hst ▸ st.2)
      exact ⟨.inl k, outerChain_of_start (by rw [outerEnd_inl hk, hst])⟩
    · obtain ⟨k, hk⟩ := (isStart_inr_iff b).1 (hst ▸ st.2)
      exact ⟨.inr k, outerChain_of_start (by rw [outerEnd_inr hk, hst])⟩
  | true =>
    have hlast := last_piece_next st
    have hpos := chainLen_pos partialInj_stackNext st.2
    have hw := walk_eq_piece partialInj_stackNext st.2
      (i := chainLen (stackNext T₁ T₂ h) st.1 - 1) (by omega)
    set p := piece (stackNext T₁ T₂ h) st.1 (chainLen (stackNext T₁ T₂ h) st.1 - 1) with hp
    rcases hpb : p with b | b
    · rw [hpb] at hlast hw
      obtain ⟨k, hk⟩ := (stackNext_inl_eq_none_iff b).1 hlast
      exact ⟨.inl k, outerChain_of_end (outerEnd_inl hk) hw⟩
    · rw [hpb] at hlast hw
      obtain ⟨k, hk⟩ := (stackNext_inr_eq_none_iff b).1 hlast
      exact ⟨.inr k, outerChain_of_end (outerEnd_inr hk) hw⟩

variable (T₁ T₂ h) in
/-- The slot map of the composite: its band ends correspond to the bottom slots of `T₁` and the
top slots of `T₂`. -/
def stackSlot : Fin (stackBands T₁ T₂ h) × Bool ≃ Fin T₁.source.length ⊕ Fin T₂.target.length :=
  ((stackBandEquiv T₁ T₂ h).prodCongr (Equiv.refl Bool)).trans
    (Equiv.ofBijective (outerChain T₁ T₂ h) ⟨outerChain_injective, outerChain_surjective⟩).symm

/-- The slot of an end of a composite band is the outer slot sent to that end. -/
theorem outerChain_stackSlot (i : Fin (stackBands T₁ T₂ h)) (e : Bool) :
    outerChain T₁ T₂ h (stackSlot T₁ T₂ h (i, e)) = (stackBandEquiv T₁ T₂ h i, e) :=
  (Equiv.ofBijective (outerChain T₁ T₂ h)
    ⟨outerChain_injective, outerChain_surjective⟩).apply_symm_apply _

end TangleStacking
