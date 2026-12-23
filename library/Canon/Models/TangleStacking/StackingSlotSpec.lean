import Canon.Models.TangleStacking.StackingSlots

open Set
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle ChainWalk

variable {Lab : Type w} {T₁ T₂ : RibbonTangle Lab} {h : T₁.target = T₂.source}

variable (T₁ T₂) in
/-- The label of a piece. -/
def pieceLabel : StackPiece T₁ T₂ → Lab
  | .inl b => T₁.label (.inl b)
  | .inr b => T₂.label (.inl b)

/-- The seam joins pieces of one label. -/
theorem pieceLabel_next {p q : StackPiece T₁ T₂} (hpq : stackNext T₁ T₂ h p = some q) :
    pieceLabel T₁ T₂ q = pieceLabel T₁ T₂ p := by
  rcases p with b | b <;> rcases q with c | c
  · exact absurd hpq (stackNext_inl_ne_inl b c)
  · obtain ⟨-, -, -, hl⟩ := slot_of_stackNext_inl hpq
    exact hl
  · obtain ⟨-, -, -, hl⟩ := slot_of_stackNext_inr hpq
    exact hl
  · exact absurd hpq (stackNext_inr_ne_inr b c)

variable (T₁ T₂ h) in
/-- The label of a composite band: that of its first piece. -/
def stackLabel (i : Fin (stackBands T₁ T₂ h)) : Lab := pieceLabel T₁ T₂ (bandChain T₁ T₂ h i 0)

/-- The label is constant along a chain. -/
theorem bandLabel_const (i : Fin (stackBands T₁ T₂ h)) :
    ∀ j, j < bandLen T₁ T₂ h i → pieceLabel T₁ T₂ (bandChain T₁ T₂ h i j) = stackLabel T₁ T₂ h i
  | 0, _ => rfl
  | j + 1, hj => by
    rw [pieceLabel_next (bandChain_next h i j hj)]
    exact bandLabel_const i j (by omega)

/-- An outer slot sent to the end `t = 0` of a chain holds the first piece, at its end `t = 0`. -/
theorem outerEnd_of_outerChain_false {x : Fin T₁.source.length ⊕ Fin T₂.target.length}
    {st : StackChainStart T₁ T₂ h} (hx : outerChain T₁ T₂ h x = (st, false)) :
    outerEnd T₁ T₂ x = (st.1, false) := by
  unfold outerChain at hx
  split_ifs at hx with he
  · simp only [Prod.mk.injEq, Bool.true_eq_false, and_false] at hx
  · simp only [Prod.mk.injEq, and_true] at hx
    exact Prod.ext (by rw [← hx]) (Bool.eq_false_iff.2 he)

/-- An outer slot sent to the end `t = 1` of a chain holds the last piece, at its end `t = 1`. -/
theorem outerEnd_of_outerChain_true {x : Fin T₁.source.length ⊕ Fin T₂.target.length}
    {st : StackChainStart T₁ T₂ h} (hx : outerChain T₁ T₂ h x = (st, true)) :
    outerEnd T₁ T₂ x =
      (piece (stackNext T₁ T₂ h) st.1 (chainLen (stackNext T₁ T₂ h) st.1 - 1), true) := by
  unfold outerChain at hx
  split_ifs at hx with he
  · simp only [Prod.mk.injEq, and_true] at hx
    have hn := stackNext_outerEnd (h := h) he
    have hp := onPath_of_next_eq_none hn
    obtain ⟨j, hj⟩ := chainOf_spec hp
    rw [hx] at hj
    exact Prod.ext (piece_last_of_walk hj hn).symm he
  · simp only [Prod.mk.injEq, Bool.false_eq_true, and_false] at hx

/-- The band end of a factor at a bottom slot of `T₁`. -/
theorem outerEnd_inl_spec {k : Fin T₁.source.length} {p : StackPiece T₁ T₂} {e : Bool}
    (hx : outerEnd T₁ T₂ (.inl k) = (p, e)) : ∃ b, p = .inl b ∧ T₁.slot (b, e) = .inl k := by
  simp only [outerEnd, Prod.mk.injEq] at hx
  refine ⟨(T₁.slot.symm (.inl k)).1, hx.1.symm, ?_⟩
  rw [← hx.2]
  exact T₁.slot.apply_symm_apply _

/-- The band end of a factor at a top slot of `T₂`. -/
theorem outerEnd_inr_spec {k : Fin T₂.target.length} {p : StackPiece T₁ T₂} {e : Bool}
    (hx : outerEnd T₁ T₂ (.inr k) = (p, e)) : ∃ b, p = .inr b ∧ T₂.slot (b, e) = .inr k := by
  simp only [outerEnd, Prod.mk.injEq] at hx
  refine ⟨(T₂.slot.symm (.inr k)).1, hx.1.symm, ?_⟩
  rw [← hx.2]
  exact T₂.slot.apply_symm_apply _

/-- The first piece of a composite band is its start. -/
theorem bandChain_zero (i : Fin (stackBands T₁ T₂ h)) :
    bandChain T₁ T₂ h i 0 = (stackBandEquiv T₁ T₂ h i).1 := rfl

/-- `slot_spec` at the end `t = 0`, at a bottom slot of `T₁`. -/
theorem stackBand_slot_false_inl (i : Fin (stackBands T₁ T₂ h)) {k : Fin T₁.source.length}
    (hk : stackSlot T₁ T₂ h (i, false) = .inl k) :
    T₁.source[k] = (stackLabel T₁ T₂ h i, true) ∧
      ∀ s : I, stackBandMap T₁ T₂ h i (0, (s : ℝ)) = ribbonEnd k true 0 s := by
  have hx := outerChain_stackSlot (h := h) i false
  rw [hk] at hx
  obtain ⟨b, hb, hbk⟩ := outerEnd_inl_spec (outerEnd_of_outerChain_false hx)
  have hb0 : bandChain T₁ T₂ h i 0 = .inl b := by rw [bandChain_zero]; exact hb
  refine ⟨?_, fun s => ?_⟩
  · rw [source_getElem_of_slot hbk, stackLabel, hb0]
    rfl
  · unfold stackBandMap
    rw [chainMap_start_inl (bandLen_pos h i) (bandChain_next h i) stackWidth_pos stackWidth_le
      stackWidth_le_eps' hb0 hbk (by have := stackWidth_pos (T₁ := T₁) (T₂ := T₂); simp; linarith)
      (by have := stackWidth_pos (T₁ := T₁) (T₂ := T₂); simp; linarith)
      (by simp [normalEps_pos])]
    rfl

/-- `slot_spec` at the end `t = 0`, at a top slot of `T₂`. -/
theorem stackBand_slot_false_inr (i : Fin (stackBands T₁ T₂ h)) {k : Fin T₂.target.length}
    (hk : stackSlot T₁ T₂ h (i, false) = .inr k) :
    T₂.target[k] = (stackLabel T₁ T₂ h i, false) ∧
      ∀ s : I, stackBandMap T₁ T₂ h i (0, (s : ℝ)) = ribbonEnd k false 1 s := by
  have hx := outerChain_stackSlot (h := h) i false
  rw [hk] at hx
  obtain ⟨b, hb, hbk⟩ := outerEnd_inr_spec (outerEnd_of_outerChain_false hx)
  have hb0 : bandChain T₁ T₂ h i 0 = .inr b := by rw [bandChain_zero]; exact hb
  refine ⟨?_, fun s => ?_⟩
  · rw [target_getElem_of_slot hbk, stackLabel, hb0]
    rfl
  · unfold stackBandMap
    rw [chainMap_start_inr (bandLen_pos h i) (bandChain_next h i) stackWidth_pos stackWidth_le
      stackWidth_le_eps' hb0 hbk (by have := stackWidth_pos (T₁ := T₁) (T₂ := T₂); simp; linarith)
      (by have := stackWidth_pos (T₁ := T₁) (T₂ := T₂); simp; linarith)
      (by simp [normalEps_pos]), sub_zero]
    rfl

/-- `slot_spec` at the end `t = 1`, at a bottom slot of `T₁`. -/
theorem stackBand_slot_true_inl (i : Fin (stackBands T₁ T₂ h)) {k : Fin T₁.source.length}
    (hk : stackSlot T₁ T₂ h (i, true) = .inl k) :
    T₁.source[k] = (stackLabel T₁ T₂ h i, false) ∧
      ∀ s : I, stackBandMap T₁ T₂ h i (1, (s : ℝ)) = ribbonEnd k false 0 s := by
  have hx := outerChain_stackSlot (h := h) i true
  rw [hk] at hx
  obtain ⟨b, hb, hbk⟩ := outerEnd_inl_spec (outerEnd_of_outerChain_true hx)
  have hbL : bandChain T₁ T₂ h i (bandLen T₁ T₂ h i - 1) = .inl b := hb
  have hpos := bandLen_pos h i
  refine ⟨?_, fun s => ?_⟩
  · rw [source_getElem_of_slot hbk, ← bandLabel_const i (bandLen T₁ T₂ h i - 1) (by omega), hbL]
    rfl
  · have hw := stackWidth_pos (T₁ := T₁) (T₂ := T₂)
    unfold stackBandMap
    rw [chainMap_end_inl (bandLen_pos h i) (bandChain_next h i) stackWidth_pos stackWidth_le
      stackWidth_le_eps' hbL hbk (by linarith) (by linarith)
      (by simp [normalEps_pos]), sub_self]
    rfl

/-- `slot_spec` at the end `t = 1`, at a top slot of `T₂`. -/
theorem stackBand_slot_true_inr (i : Fin (stackBands T₁ T₂ h)) {k : Fin T₂.target.length}
    (hk : stackSlot T₁ T₂ h (i, true) = .inr k) :
    T₂.target[k] = (stackLabel T₁ T₂ h i, true) ∧
      ∀ s : I, stackBandMap T₁ T₂ h i (1, (s : ℝ)) = ribbonEnd k true 1 s := by
  have hx := outerChain_stackSlot (h := h) i true
  rw [hk] at hx
  obtain ⟨b, hb, hbk⟩ := outerEnd_inr_spec (outerEnd_of_outerChain_true hx)
  have hbL : bandChain T₁ T₂ h i (bandLen T₁ T₂ h i - 1) = .inr b := hb
  have hpos := bandLen_pos h i
  refine ⟨?_, fun s => ?_⟩
  · rw [target_getElem_of_slot hbk, ← bandLabel_const i (bandLen T₁ T₂ h i - 1) (by omega), hbL]
    rfl
  · have hw := stackWidth_pos (T₁ := T₁) (T₂ := T₂)
    unfold stackBandMap
    rw [chainMap_end_inr (bandLen_pos h i) (bandChain_next h i) stackWidth_pos stackWidth_le
      stackWidth_le_eps' hbL hbk (by linarith) (by linarith)
      (by simp [normalEps_pos])]
    rfl

end TangleStacking
