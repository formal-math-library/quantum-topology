import Canon.Models.TangleStacking.StackingSlotSpec

open Set
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle ChainWalk

variable {Lab : Type w}

/-- A band of a ribbon tangle reaches the plane `h = 0` only at an end over a bottom slot. -/
theorem end_of_height_zero (T : RibbonTangle Lab) (b : Fin T.bands) (u s : I)
    (h0 : (T.toFun (.inl (b, u, s))).2.2 = 0) :
    ∃ e k, u = (if e then 1 else 0) ∧ T.slot (b, e) = .inl k := by
  rcases T.mem_Ioo (.inl (b, u, s)) with hI | ⟨b', e, s', he⟩
  · rw [h0] at hI
    exact absurd hI.1 (lt_irrefl 0)
  · simp only [Sum.inl.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, hu, rfl⟩ := he
    refine ⟨e, ?_⟩
    rcases hs : T.slot (b, e) with k | k
    · exact ⟨k, hu, rfl⟩
    · exfalso
      have hv := T.slot_spec b e
      rw [hs] at hv
      have := hv.2 s
      rw [← hu] at this
      rw [this] at h0
      exact one_ne_zero h0

/-- A band of a ribbon tangle reaches the plane `h = 1` only at an end over a top slot. -/
theorem end_of_height_one (T : RibbonTangle Lab) (b : Fin T.bands) (u s : I)
    (h1 : (T.toFun (.inl (b, u, s))).2.2 = 1) :
    ∃ e k, u = (if e then 1 else 0) ∧ T.slot (b, e) = .inr k := by
  rcases T.mem_Ioo (.inl (b, u, s)) with hI | ⟨b', e, s', he⟩
  · rw [h1] at hI
    exact absurd hI.2 (lt_irrefl 1)
  · simp only [Sum.inl.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, hu, rfl⟩ := he
    refine ⟨e, ?_⟩
    rcases hs : T.slot (b, e) with k | k
    · exfalso
      have hv := T.slot_spec b e
      rw [hs] at hv
      have := hv.2 s
      rw [← hu] at this
      rw [this] at h1
      exact zero_ne_one h1
    · exact ⟨k, hu, rfl⟩

variable {T₁ T₂ : RibbonTangle Lab} {h : T₁.target = T₂.source}

/-- Only the first piece of a chain is a start. -/
theorem eq_zero_of_isStart (i : Fin (stackBands T₁ T₂ h)) {j : ℕ} (hj : j < bandLen T₁ T₂ h i)
    (hs : IsStart (stackNext T₁ T₂ h) (bandChain T₁ T₂ h i j)) : j = 0 := by
  rcases j with - | j
  · rfl
  · exact absurd (bandChain_next h i j hj) (hs _)

/-- Only the last piece of a chain has no successor. -/
theorem eq_last_of_next_none (i : Fin (stackBands T₁ T₂ h)) {j : ℕ}
    (hj : j < bandLen T₁ T₂ h i)
    (hn : stackNext T₁ T₂ h (bandChain T₁ T₂ h i j) = none) : j + 1 = bandLen T₁ T₂ h i := by
  by_contra hne
  have := bandChain_next h i j (by omega)
  rw [hn] at this
  cases this

/-- A ramp of a chain fixes only `0` at `0` and `1` at `1`. -/
theorem ramp_eq_iff {α β w x : ℝ} (hp : RampParams α β w) :
    (ramp α β w x = 0 ↔ x = 0) ∧ (ramp α β w x = 1 ↔ x = 1) :=
  ⟨⟨fun h0 => (strictMono_ramp hp).injective (h0.trans (ramp_zero hp).symm),
    fun h0 => h0 ▸ ramp_zero hp⟩,
   ⟨fun h1 => (strictMono_ramp hp).injective (h1.trans (ramp_one hp).symm),
    fun h1 => h1 ▸ ramp_one hp⟩⟩

/-- The clause `mem_Ioo` for the composite bands: off its two ends a composite band lies strictly
between the planes. -/
theorem stackBandMap_mem_Ioo (i : Fin (stackBands T₁ T₂ h)) (t s : I) :
    (stackBandMap T₁ T₂ h i ((t : ℝ), (s : ℝ))).2.2 ∈ Ioo (0 : ℝ) 1 ∨
      (t : ℝ) = 0 ∨ (t : ℝ) = 1 := by
  have hpos := bandLen_pos h i
  set L := bandLen T₁ T₂ h i with hLdef
  have hL' : (0 : ℝ) < L := by exact_mod_cast hpos
  obtain ⟨j, hj, h1, h2⟩ := exists_segment hpos t.2
  have hp := rampParams_chain hpos j stackWidth_pos (stackWidth_le (T₁ := T₁) (T₂ := T₂))
  unfold stackBandMap
  rw [chainMap_coe hpos (bandChain_next h i) stackWidth_pos stackWidth_le stackWidth_le_eps' hj
    h1 h2 s]
  set u : I := ⟨ramp (slopeIn L j) (slopeOut L j) (stackWidth T₁ T₂) (L * t - j),
    ramp_mem_I hp ⟨by linarith, by linarith⟩⟩ with hu
  have hend : ∀ e : Bool, (u : ℝ) = (if e then 1 else 0) →
      (e = false → IsStart (stackNext T₁ T₂ h) (bandChain T₁ T₂ h i j)) →
      (e = true → stackNext T₁ T₂ h (bandChain T₁ T₂ h i j) = none) →
      (t : ℝ) = 0 ∨ (t : ℝ) = 1 := by
    intro e he hs hn
    cases e
    · have hj0 := eq_zero_of_isStart i hj (hs rfl)
      subst hj0
      have : (L : ℝ) * t - ((0 : ℕ) : ℝ) = 0 := ((ramp_eq_iff hp).1.1 (by simpa [hu] using he))
      left
      have : (L : ℝ) * t = 0 := by simpa using this
      rcases mul_eq_zero.1 this with h' | h'
      · exact absurd h' hL'.ne'
      · exact h'
    · have hjl := eq_last_of_next_none i hj (hn rfl)
      have : (L : ℝ) * t - (j : ℝ) = 1 := ((ramp_eq_iff hp).2.1 (by simpa [hu] using he))
      right
      have hjL : (j : ℝ) + 1 = L := by rw [hLdef]; exact_mod_cast hjl
      have : (L : ℝ) * t = L * 1 := by linarith
      exact mul_left_cancel₀ hL'.ne' this
  rcases hc : bandChain T₁ T₂ h i j with b | b
  · have hm := T₁.mem_Icc (.inl (b, u, s))
    by_cases h0 : (T₁.toFun (.inl (b, u, s))).2.2 = 0
    · right
      obtain ⟨e, k, heu, hk⟩ := end_of_height_zero T₁ b u s h0
      refine hend e (by rw [heu]; split_ifs <;> rfl) (fun hf => ?_) (fun ht => ?_)
      · subst hf
        rw [hc]
        exact (isStart_inl_iff b).2 ⟨k, hk⟩
      · subst ht
        rw [hc]
        exact (stackNext_inl_eq_none_iff b).2 ⟨k, hk⟩
    · left
      simp only [pieceVal, lowerSqueeze]
      have : 0 < (T₁.toFun (.inl (b, u, s))).2.2 := lt_of_le_of_ne hm.1 (Ne.symm h0)
      exact ⟨by linarith, by linarith [hm.2]⟩
  · have hm := T₂.mem_Icc (.inl (b, u, s))
    by_cases h1' : (T₂.toFun (.inl (b, u, s))).2.2 = 1
    · right
      obtain ⟨e, k, heu, hk⟩ := end_of_height_one T₂ b u s h1'
      refine hend e (by rw [heu]; split_ifs <;> rfl) (fun hf => ?_) (fun ht => ?_)
      · subst hf
        rw [hc]
        exact (isStart_inr_iff b).2 ⟨k, hk⟩
      · subst ht
        rw [hc]
        exact (stackNext_inr_eq_none_iff b).2 ⟨k, hk⟩
    · left
      simp only [pieceVal, upperSqueeze]
      have : (T₂.toFun (.inl (b, u, s))).2.2 < 1 := lt_of_le_of_ne hm.2 h1'
      exact ⟨by linarith [hm.1], by linarith⟩

end TangleStacking
