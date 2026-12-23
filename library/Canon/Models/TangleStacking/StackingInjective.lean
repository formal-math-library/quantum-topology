import Canon.Models.TangleStacking.StackingBandIoo

open Set
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle ChainWalk

variable {Lab : Type w} {T₁ T₂ : RibbonTangle Lab}

/-- The lower squeeze is injective. -/
theorem lowerSqueeze_injective : Function.Injective lowerSqueeze := fun p q hpq => by
  simp only [lowerSqueeze, Prod.mk.injEq] at hpq
  exact Prod.ext hpq.1 (Prod.ext hpq.2.1 (by linarith [hpq.2.2]))

/-- The upper squeeze is injective. -/
theorem upperSqueeze_injective : Function.Injective upperSqueeze := fun p q hpq => by
  simp only [upperSqueeze, Prod.mk.injEq] at hpq
  exact Prod.ext hpq.1 (Prod.ext hpq.2.1 (by linarith [hpq.2.2]))

/-- The value of a band at an end, from `slot_spec`. -/
theorem toFun_end_eq {T : RibbonTangle Lab} {b : Fin T.bands} {e : Bool} {u s : I}
    (hu : u = (if e then 1 else 0)) :
    (∀ k, T.slot (b, e) = .inl k → T.toFun (.inl (b, u, s)) = ribbonEnd k (!e) 0 s) ∧
      (∀ k, T.slot (b, e) = .inr k → T.toFun (.inl (b, u, s)) = ribbonEnd k e 1 s) := by
  subst hu
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · have hv := T.slot_spec b e
    rw [hk] at hv
    exact hv.2 s
  · have hv := T.slot_spec b e
    rw [hk] at hv
    exact hv.2 s

/-- The coordinate `1` of an end `e` of the unit interval. -/
theorem coe_end (e : Bool) : (((if e then 1 else 0 : I)) : ℝ) = if e then 1 else 0 := by
  cases e <;> simp

variable (h : T₁.target = T₂.source)

/-- A squeezed band of `T₁` meets a squeezed band of `T₂` only across the seam, at the ends that
`stackNext` joins, with one side parameter. -/
theorem pieceVal_inl_inr {b : Fin T₁.bands} {b' : Fin T₂.bands} {u s u' s' : I}
    (he : pieceVal T₁ T₂ (.inl b) u s = pieceVal T₁ T₂ (.inr b') u' s') :
    (stackNext T₁ T₂ h (.inl b) = some (.inr b') ∧ (u : ℝ) = 1 ∧ (u' : ℝ) = 0 ∧ s = s') ∨
      (stackNext T₁ T₂ h (.inr b') = some (.inl b) ∧ (u' : ℝ) = 1 ∧ (u : ℝ) = 0 ∧ s = s') := by
  simp only [pieceVal, lowerSqueeze, upperSqueeze, Prod.mk.injEq] at he
  obtain ⟨hx, -, hh⟩ := he
  have hP := T₁.mem_Icc (.inl (b, u, s))
  have hQ := T₂.mem_Icc (.inl (b', u', s'))
  have hP1 : (T₁.toFun (.inl (b, u, s))).2.2 = 1 := by linarith [hP.2, hQ.1]
  have hQ0 : (T₂.toFun (.inl (b', u', s'))).2.2 = 0 := by linarith [hP.2, hQ.1]
  obtain ⟨e, k, heu, hk⟩ := end_of_height_one T₁ b u s hP1
  obtain ⟨e', k', heu', hk'⟩ := end_of_height_zero T₂ b' u' s' hQ0
  have hPv := (toFun_end_eq (s := s) heu).2 k hk
  have hQv := (toFun_end_eq (s := s') heu').1 k' hk'
  rw [hPv, hQv] at hx
  have hb1 := ribbonEnd_fst_mem k e 1 s
  have hb2 := ribbonEnd_fst_mem k' (!e') 0 s'
  rw [hx] at hb1
  have a : (k : ℝ) < k' + 1 := by linarith [hb1.1, hb2.2]
  have a' : (k' : ℝ) < k + 1 := by linarith [hb1.2, hb2.1]
  have hkk : (k : ℕ) = k' := by
    have c1 : (k : ℕ) < k' + 1 := by exact_mod_cast a
    have c2 : (k' : ℕ) < k + 1 := by exact_mod_cast a'
    omega
  have hkc : k' = Fin.cast (seam_length_eq T₁ T₂ h) k := Fin.ext hkk.symm
  have hup : upperAt T₁ T₂ h k = (b', e') := by
    unfold upperAt
    rw [Equiv.symm_apply_eq, hk', hkc]
  obtain ⟨-, hdir, -⟩ := upperAt_spec (h := h) hk
  rw [hup] at hdir
  simp only at hdir
  subst hdir
  have hs : s = s' := by
    apply Subtype.ext
    simp only [ribbonEnd, Bool.not_not, hkk] at hx
    cases e <;> simp at hx <;> linarith
  cases e with
  | true =>
    left
    refine ⟨?_, by rw [heu]; simp, by rw [heu']; simp, hs⟩
    rw [stackNext_inl_of_slot hk, hup]
  | false =>
    right
    have hk'' : T₂.slot (b', true) = .inl k' := hk'
    refine ⟨?_, by rw [heu']; simp, by rw [heu]; simp, hs⟩
    rw [stackNext_inr_of_slot hk'']
    have hlow : lowerAt T₁ T₂ h k' = (b, false) := by
      unfold lowerAt
      rw [Equiv.symm_apply_eq, hk]
      congr 1
      exact Fin.ext hkk.symm
    rw [hlow]

/-- Two squeezed pieces agree only at one point of one piece, or across the seam. -/
theorem pieceVal_eq {p p' : StackPiece T₁ T₂} {u s u' s' : I}
    (he : pieceVal T₁ T₂ p u s = pieceVal T₁ T₂ p' u' s') :
    (p = p' ∧ u = u' ∧ s = s') ∨
      (stackNext T₁ T₂ h p = some p' ∧ (u : ℝ) = 1 ∧ (u' : ℝ) = 0 ∧ s = s') ∨
      (stackNext T₁ T₂ h p' = some p ∧ (u' : ℝ) = 1 ∧ (u : ℝ) = 0 ∧ s = s') := by
  rcases p with b | b <;> rcases p' with b' | b'
  · left
    have := T₁.isEmbedding.injective (lowerSqueeze_injective he)
    simp only [Sum.inl.injEq, Prod.mk.injEq] at this
    exact ⟨congrArg Sum.inl this.1, this.2.1, this.2.2⟩
  · right
    exact pieceVal_inl_inr h he
  · right
    rcases pieceVal_inl_inr h he.symm with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · exact Or.inr ⟨h1, h2, h3, h4.symm⟩
    · exact Or.inl ⟨h1, h2, h3, h4.symm⟩
  · left
    have := T₂.isEmbedding.injective (upperSqueeze_injective he)
    simp only [Sum.inl.injEq, Prod.mk.injEq] at this
    exact ⟨congrArg Sum.inr this.1, this.2.1, this.2.2⟩

variable {h}

/-- A piece lies on one composite band, at one place. -/
theorem bandChain_eq {i i' : Fin (stackBands T₁ T₂ h)} {j j' : ℕ} (hj : j < bandLen T₁ T₂ h i)
    (hj' : j' < bandLen T₁ T₂ h i') (he : bandChain T₁ T₂ h i j = bandChain T₁ T₂ h i' j') :
    i = i' ∧ j = j' := by
  have h1 := walk_eq_piece partialInj_stackNext (stackBandEquiv T₁ T₂ h i).2 hj
  have h2 := walk_eq_piece partialInj_stackNext (stackBandEquiv T₁ T₂ h i').2 hj'
  have h2' : walk (stackNext T₁ T₂ h) (stackBandEquiv T₁ T₂ h i').1 j' =
      some (bandChain T₁ T₂ h i j) := by rw [he]; exact h2
  obtain ⟨hs, hjj⟩ := eq_of_walk_eq partialInj_stackNext (stackBandEquiv T₁ T₂ h i).2
    (stackBandEquiv T₁ T₂ h i').2 h1 h2'
  exact ⟨(stackBandEquiv T₁ T₂ h).injective (Subtype.ext hs), hjj⟩

/-- A piece after a piece lies on the same composite band, one place further. -/
theorem bandChain_next_eq {i i' : Fin (stackBands T₁ T₂ h)} {j j' : ℕ}
    (hj : j < bandLen T₁ T₂ h i) (hj' : j' < bandLen T₁ T₂ h i')
    (hn : stackNext T₁ T₂ h (bandChain T₁ T₂ h i j) = some (bandChain T₁ T₂ h i' j')) :
    i = i' ∧ j + 1 = j' := by
  have h1 : walk (stackNext T₁ T₂ h) (stackBandEquiv T₁ T₂ h i).1 (j + 1) =
      some (bandChain T₁ T₂ h i' j') := by
    rw [walk_succ, walk_eq_piece partialInj_stackNext (stackBandEquiv T₁ T₂ h i).2 hj]
    exact hn
  have h2 := walk_eq_piece partialInj_stackNext (stackBandEquiv T₁ T₂ h i').2 hj'
  obtain ⟨hs, hjj⟩ := eq_of_walk_eq partialInj_stackNext (stackBandEquiv T₁ T₂ h i).2
    (stackBandEquiv T₁ T₂ h i').2 h1 h2
  exact ⟨(stackBandEquiv T₁ T₂ h).injective (Subtype.ext hs), hjj⟩

/-- The composite bands are disjoint, and each is injective on the square. -/
theorem stackBandMap_inj {i i' : Fin (stackBands T₁ T₂ h)} {t s t' s' : I}
    (he : stackBandMap T₁ T₂ h i ((t : ℝ), (s : ℝ)) =
      stackBandMap T₁ T₂ h i' ((t' : ℝ), (s' : ℝ))) :
    i = i' ∧ t = t' ∧ s = s' := by
  obtain ⟨j, hj, h1, h2⟩ := exists_segment (bandLen_pos h i) t.2
  obtain ⟨j', hj', h1', h2'⟩ := exists_segment (bandLen_pos h i') t'.2
  unfold stackBandMap at he
  rw [chainMap_coe (bandLen_pos h i) (bandChain_next h i) stackWidth_pos stackWidth_le
      stackWidth_le_eps' hj h1 h2 s,
    chainMap_coe (bandLen_pos h i') (bandChain_next h i') stackWidth_pos stackWidth_le
      stackWidth_le_eps' hj' h1' h2' s'] at he
  have hw := stackWidth_pos (T₁ := T₁) (T₂ := T₂)
  have hw' := stackWidth_le (T₁ := T₁) (T₂ := T₂)
  rcases pieceVal_eq h he with ⟨hp, hu, hs⟩ | ⟨hn, hu, hu', hs⟩ | ⟨hn, hu', hu, hs⟩
  · obtain ⟨rfl, rfl⟩ := bandChain_eq hj hj' hp
    have hL : (0 : ℝ) < bandLen T₁ T₂ h i := by exact_mod_cast bandLen_pos h i
    have hp' := rampParams_chain (bandLen_pos h i) j hw hw'
    have := (strictMono_ramp hp').injective (congrArg Subtype.val hu)
    refine ⟨rfl, Subtype.ext ?_, hs⟩
    have : (bandLen T₁ T₂ h i : ℝ) * t = bandLen T₁ T₂ h i * t' := by linarith
    exact mul_left_cancel₀ hL.ne' this
  · obtain ⟨rfl, rfl⟩ := bandChain_next_eq hj hj' hn
    have hL : (0 : ℝ) < bandLen T₁ T₂ h i := by exact_mod_cast bandLen_pos h i
    have e1 := (ramp_eq_iff (rampParams_chain (bandLen_pos h i) j hw hw')).2.1 hu
    have e2 := (ramp_eq_iff (rampParams_chain (bandLen_pos h i) (j + 1) hw hw')).1.1 hu'
    push_cast at e2
    refine ⟨rfl, Subtype.ext ?_, hs⟩
    have : (bandLen T₁ T₂ h i : ℝ) * t = bandLen T₁ T₂ h i * t' := by linarith
    exact mul_left_cancel₀ hL.ne' this
  · obtain ⟨rfl, rfl⟩ := bandChain_next_eq hj' hj hn
    have hL : (0 : ℝ) < bandLen T₁ T₂ h i' := by exact_mod_cast bandLen_pos h i'
    have e1 := (ramp_eq_iff (rampParams_chain (bandLen_pos h i') j' hw hw')).2.1 hu'
    have e2 := (ramp_eq_iff (rampParams_chain (bandLen_pos h i') (j' + 1) hw hw')).1.1 hu
    push_cast at e2
    refine ⟨rfl, Subtype.ext ?_, hs⟩
    have : (bandLen T₁ T₂ h i' : ℝ) * t = bandLen T₁ T₂ h i' * t' := by linarith
    exact mul_left_cancel₀ hL.ne' this

end TangleStacking
