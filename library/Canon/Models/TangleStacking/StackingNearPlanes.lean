import Canon.Models.TangleStacking.StackingEmbedding
import Canon.Models.TangleStacking.StackingStraight

open Set Topology Real
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle ChainWalk

variable {Lab : Type w}

/-- A ribbon tangle stands straight at some width at most `¼`. -/
theorem exists_straightAt_le (T : RibbonTangle Lab) : ∃ δ, StraightAt T δ ∧ δ ≤ 1 / 4 := by
  obtain ⟨δ, hδ⟩ := exists_straightAt T
  exact ⟨min δ (1 / 4), hδ.mono (lt_min hδ.1 (by norm_num)) (min_le_left _ _),
    min_le_right _ _⟩

/-- A band point of height `< δ` lies near an end over a bottom slot, at height its distance. -/
theorem near_bottom {T : RibbonTangle Lab} {δ : ℝ} (hT : StraightAt T δ) (hδ : δ ≤ 1 / 4)
    (b : Fin T.bands) (u s : I) (hlt : (T.toFun (.inl (b, u, s))).2.2 < δ) :
    ∃ e k, T.slot (b, e) = .inl k ∧
      (T.toFun (.inl (b, u, s))).2.2 = |(u : ℝ) - (if e then 1 else 0)| := by
  obtain ⟨b', e, t, s', hte, hx⟩ := hT.2.2 _ (Or.inl hlt)
  simp only [Sum.inl.injEq, Prod.mk.injEq] at hx
  have hte' : |(u : ℝ) - (if e then 1 else 0)| < δ := by rw [hx.2.1]; exact hte
  have hb := hT.2.1 b e u s hte'
  rcases hs : T.slot (b, e) with k | k
  · simp only [hs] at hb
    exact ⟨e, k, hs, by rw [hb]; rfl⟩
  · simp only [hs] at hb
    rw [hb] at hlt
    simp only [ribbonEnd] at hlt
    linarith

/-- A band point of height `> 1 - δ` lies near an end over a top slot, at height one less its
distance. -/
theorem near_top {T : RibbonTangle Lab} {δ : ℝ} (hT : StraightAt T δ) (hδ : δ ≤ 1 / 4)
    (b : Fin T.bands) (u s : I) (hlt : 1 - δ < (T.toFun (.inl (b, u, s))).2.2) :
    ∃ e k, T.slot (b, e) = .inr k ∧
      (T.toFun (.inl (b, u, s))).2.2 = 1 - |(u : ℝ) - (if e then 1 else 0)| := by
  obtain ⟨b', e, t, s', hte, hx⟩ := hT.2.2 _ (Or.inr hlt)
  simp only [Sum.inl.injEq, Prod.mk.injEq] at hx
  have hte' : |(u : ℝ) - (if e then 1 else 0)| < δ := by rw [hx.2.1]; exact hte
  have hb := hT.2.1 b e u s hte'
  rcases hs : T.slot (b, e) with k | k
  · simp only [hs] at hb
    rw [hb] at hlt
    simp only [ribbonEnd] at hlt
    linarith
  · simp only [hs] at hb
    exact ⟨e, k, hs, by rw [hb]; rfl⟩

variable {T₁ T₂ : RibbonTangle Lab} {h : T₁.target = T₂.source} {δ₁ δ₂ : ℝ}

/-- A squeezed band off the paths keeps away from the two planes. -/
theorem pieceVal_far_of_not_onPath (hδ₁ : StraightAt T₁ δ₁) (hδ₁' : δ₁ ≤ 1 / 4)
    (hδ₂ : StraightAt T₂ δ₂) (hδ₂' : δ₂ ≤ 1 / 4) {p : StackPiece T₁ T₂}
    (hp : ¬ OnPath (stackNext T₁ T₂ h) p) (u s : I) :
    δ₁ / 2 ≤ (pieceVal T₁ T₂ p u s).2.2 ∧ (pieceVal T₁ T₂ p u s).2.2 ≤ 1 - δ₂ / 2 := by
  have h1 := hδ₁.1
  have h2 := hδ₂.1
  rcases p with b | b
  · have hm := T₁.mem_Icc (.inl (b, u, s))
    simp only [pieceVal, lowerSqueeze]
    refine ⟨?_, by linarith [hm.2]⟩
    by_contra hlt
    push Not at hlt
    obtain ⟨e, k, hk, -⟩ := near_bottom hδ₁ hδ₁' b u s (by linarith)
    cases e
    · exact hp ⟨_, (isStart_inl_iff b).2 ⟨k, hk⟩, 0, rfl⟩
    · exact hp (onPath_of_next_eq_none ((stackNext_inl_eq_none_iff b).2 ⟨k, hk⟩))
  · have hm := T₂.mem_Icc (.inl (b, u, s))
    simp only [pieceVal, upperSqueeze]
    refine ⟨by linarith [hm.1], ?_⟩
    by_contra hlt
    push Not at hlt
    obtain ⟨e, k, hk, -⟩ := near_top hδ₂ hδ₂' b u s (by linarith)
    cases e
    · exact hp ⟨_, (isStart_inr_iff b).2 ⟨k, hk⟩, 0, rfl⟩
    · exact hp (onPath_of_next_eq_none ((stackNext_inr_eq_none_iff b).2 ⟨k, hk⟩))

/-- The annulus of a cycle keeps away from the two planes. -/
theorem cycleGlue_far (hδ₁ : StraightAt T₁ δ₁) (hδ₁' : δ₁ ≤ 1 / 4)
    (hδ₂ : StraightAt T₂ δ₂) (hδ₂' : δ₂ ≤ 1 / 4) (q : CyclePoint (stackNext T₁ T₂ h)) (x : ℝ)
    (s : I) : δ₁ / 2 ≤ (cycleGlue T₁ T₂ h q (x, (s : ℝ))).2.2 ∧
      (cycleGlue T₁ T₂ h q (x, (s : ℝ))).2.2 ≤ 1 - δ₂ / 2 := by
  have hmem : x - ⌊x⌋ ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [Int.floor_le x], by linarith [Int.lt_floor_add_one x]⟩
  have hval : cycleGlue T₁ T₂ h q (x, (s : ℝ)) =
      pieceVal T₁ T₂ (cyclePiece h q ⌊x⌋) ⟨x - ⌊x⌋, hmem⟩ s :=
    pieceMap_coe _ ⟨x - ⌊x⌋, hmem⟩ s
  rw [hval]
  exact pieceVal_far_of_not_onPath hδ₁ hδ₁' hδ₂ hδ₂' ((stackCycle T₁ T₂ h ^ ⌊x⌋) q).2 _ _

/-- Every annulus of the composite keeps away from the two planes. -/
theorem annVal_far (hδ₁ : StraightAt T₁ δ₁) (hδ₁' : δ₁ ≤ 1 / 4)
    (hδ₂ : StraightAt T₂ δ₂) (hδ₂' : δ₂ ≤ 1 / 4) (k : AnnKind T₁ T₂ h) (p : Circle × I) :
    δ₁ / 2 ≤ (annVal T₁ T₂ h k p).2.2 ∧ (annVal T₁ T₂ h k p).2.2 ≤ 1 - δ₂ / 2 := by
  have h1 := hδ₁.1
  have h2 := hδ₂.1
  rcases k with (a | a) | c
  · have hm := annulus_mem_Ioo T₁ a p
    simp only [annVal, lowerSqueeze]
    refine ⟨?_, by linarith [hm.2]⟩
    by_contra hlt
    push Not at hlt
    obtain ⟨b, e, t, s, -, hx⟩ := hδ₁.2.2 (.inr (a, p)) (Or.inl (by linarith))
    cases hx
  · have hm := annulus_mem_Ioo T₂ a p
    simp only [annVal, upperSqueeze]
    refine ⟨by linarith [hm.1], ?_⟩
    by_contra hlt
    push Not at hlt
    obtain ⟨b, e, t, s, -, hx⟩ := hδ₂.2.2 (.inr (a, p)) (Or.inr (by linarith))
    cases hx
  · rw [annVal_inr]
    exact cycleGlue_far hδ₁ hδ₁' hδ₂ hδ₂' _ _ p.2

/-- Near its start a chain is read at parameter twice the composite parameter. -/
theorem lt_of_ramp_start {L : ℕ} (hL : 0 < L) {β w ε t : ℝ} (hp : RampParams (slopeIn L 0) β w)
    (hLε : L * ε < w) (hu : ramp (slopeIn L 0) β w (L * t - ((0 : ℕ) : ℝ)) < 2 * ε) :
    t < ε := by
  by_contra hlt
  push Not at hlt
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have h1 : ramp (slopeIn L 0) β w (L * ε) ≤ ramp (slopeIn L 0) β w (L * t - ((0 : ℕ) : ℝ)) :=
    (strictMono_ramp hp).monotone (by push_cast; nlinarith)
  rw [ramp_of_le hp hLε.le] at h1
  have : slopeIn L 0 * (L * ε) = 2 * ε := by
    simp only [slopeIn, if_true]
    field_simp
  linarith

/-- Near its end a chain is read at parameter one less twice the distance to the end. -/
theorem lt_of_ramp_end {L : ℕ} (hL : 0 < L) {α w ε t : ℝ}
    (hp : RampParams α (slopeOut L (L - 1)) w) (hLε : L * ε < w)
    (hu : 1 - ramp α (slopeOut L (L - 1)) w (L * t - ((L - 1 : ℕ) : ℝ)) < 2 * ε) :
    1 - t < ε := by
  by_contra hlt
  push Not at hlt
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hcast : ((L - 1 : ℕ) : ℝ) = L - 1 := by
    rw [Nat.cast_sub hL]
    simp
  have h1 : ramp α (slopeOut L (L - 1)) w (L * t - ((L - 1 : ℕ) : ℝ)) ≤
      ramp α (slopeOut L (L - 1)) w (1 - L * ε) :=
    (strictMono_ramp hp).monotone (by rw [hcast]; nlinarith)
  rw [ramp_of_ge hp (x := 1 - L * ε) (by linarith)] at h1
  have hout : slopeOut L (L - 1) = 2 / L := by
    simp only [slopeOut]
    rw [if_pos (by omega)]
  rw [hout] at h1 hu
  have : 2 / (L : ℝ) * (1 - L * ε) = 2 / L - 2 * ε := by
    field_simp
  linarith

/-- A value of a composite band is the squeezed `j`-th piece of its chain at the ramped
parameter. -/
theorem stackBandMap_eq_piece (i : Fin (stackBands T₁ T₂ h)) (t s : I) :
    ∃ j < bandLen T₁ T₂ h i, ∃ u : I, (u : ℝ) = ramp (slopeIn (bandLen T₁ T₂ h i) j)
      (slopeOut (bandLen T₁ T₂ h i) j) (stackWidth T₁ T₂) (bandLen T₁ T₂ h i * t - j) ∧
      stackBandMap T₁ T₂ h i ((t : ℝ), (s : ℝ)) = pieceVal T₁ T₂ (bandChain T₁ T₂ h i j) u s := by
  obtain ⟨j, hj, h1, h2⟩ := exists_segment (bandLen_pos h i) t.2
  unfold stackBandMap
  exact ⟨j, hj, _, rfl, chainMap_coe (bandLen_pos h i) (bandChain_next h i) stackWidth_pos
    stackWidth_le stackWidth_le_eps' hj h1 h2 s⟩

/-- A point of a composite band near the planes is near an end of the band. -/
theorem stackBand_near_end (hδ₁ : StraightAt T₁ δ₁) (hδ₁' : δ₁ ≤ 1 / 4)
    (hδ₂ : StraightAt T₂ δ₂) (hδ₂' : δ₂ ≤ 1 / 4) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ δ₁ / 2)
    (hε₂ : ε ≤ δ₂ / 2) (hεs : ε < stackEps T₁ T₂ h) (i : Fin (stackBands T₁ T₂ h)) (t s : I)
    (hx : (stackBandMap T₁ T₂ h i ((t : ℝ), (s : ℝ))).2.2 < ε ∨
      1 - ε < (stackBandMap T₁ T₂ h i ((t : ℝ), (s : ℝ))).2.2) :
    (t : ℝ) < ε ∨ 1 - (t : ℝ) < ε := by
  have hpos := bandLen_pos h i
  have hLε := bandLen_mul_lt i hε.le hεs
  obtain ⟨j, hj, u, hu, hval⟩ := stackBandMap_eq_piece i t s
  have hp := rampParams_chain hpos j stackWidth_pos (stackWidth_le (T₁ := T₁) (T₂ := T₂))
  rw [hval] at hx
  have u0 := u.2.1
  have u1 := u.2.2
  have key : ∀ e : Bool, |(u : ℝ) - (if e then 1 else 0)| < 2 * ε →
      (e = false → IsStart (stackNext T₁ T₂ h) (bandChain T₁ T₂ h i j)) →
      (e = true → stackNext T₁ T₂ h (bandChain T₁ T₂ h i j) = none) →
      (t : ℝ) < ε ∨ 1 - (t : ℝ) < ε := by
    intro e he hs hn
    cases e
    · have hj0 := eq_zero_of_isStart i hj (hs rfl)
      subst hj0
      left
      refine lt_of_ramp_start hpos hp hLε ?_
      rw [← hu]
      simp only [Bool.false_eq_true, if_false, sub_zero, abs_of_nonneg u0] at he
      exact he
    · have hjl := eq_last_of_next_none i hj (hn rfl)
      have hj' : j = bandLen T₁ T₂ h i - 1 := by omega
      subst hj'
      right
      refine lt_of_ramp_end hpos hp hLε ?_
      rw [← hu]
      simp only [if_true] at he
      rw [abs_of_nonpos (by linarith)] at he
      linarith
  rcases hc : bandChain T₁ T₂ h i j with b | b
  · rw [hc] at hx
    simp only [pieceVal, lowerSqueeze] at hx
    have hm := T₁.mem_Icc (.inl (b, u, s))
    rcases hx with hx | hx
    · obtain ⟨e, k, hk, hH⟩ := near_bottom hδ₁ hδ₁' b u s (by linarith)
      refine key e (by rw [← hH]; linarith) (fun hf => ?_) (fun ht => ?_)
      · subst hf
        rw [hc]
        exact (isStart_inl_iff b).2 ⟨k, hk⟩
      · subst ht
        rw [hc]
        exact (stackNext_inl_eq_none_iff b).2 ⟨k, hk⟩
    · exfalso
      linarith [hm.2]
  · rw [hc] at hx
    simp only [pieceVal, upperSqueeze] at hx
    have hm := T₂.mem_Icc (.inl (b, u, s))
    rcases hx with hx | hx
    · exfalso
      linarith [hm.1]
    · obtain ⟨e, k, hk, hH⟩ := near_top hδ₂ hδ₂' b u s (by linarith)
      refine key e (by linarith) (fun hf => ?_) (fun ht => ?_)
      · subst hf
        rw [hc]
        exact (isStart_inr_iff b).2 ⟨k, hk⟩
      · subst ht
        rw [hc]
        exact (stackNext_inr_eq_none_iff b).2 ⟨k, hk⟩

variable (T₁ T₂ h) in
/-- The second half of `straight` for the composite, at a width within the straight width of
the composite bands. -/
theorem stackFun_near_planes : ∃ ε : ℝ, 0 < ε ∧ ε ≤ stackEps T₁ T₂ h ∧
    ∀ x, ((stackFun T₁ T₂ h x).2.2 < ε ∨ 1 - ε < (stackFun T₁ T₂ h x).2.2) →
      ∃ (b : Fin (stackBands T₁ T₂ h)) (e : Bool) (t s : I),
        |(t : ℝ) - (if e then 1 else 0)| < ε ∧ x = .inl (b, t, s) := by
  obtain ⟨δ₁, hδ₁, hδ₁'⟩ := exists_straightAt_le T₁
  obtain ⟨δ₂, hδ₂, hδ₂'⟩ := exists_straightAt_le T₂
  have hs := stackEps_pos (T₁ := T₁) (T₂ := T₂) (h := h)
  have h1 := hδ₁.1
  have h2 := hδ₂.1
  set ε := min (stackEps T₁ T₂ h / 2) (min (δ₁ / 2) (δ₂ / 2)) with hεdef
  have hε : 0 < ε := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hεs : ε ≤ stackEps T₁ T₂ h / 2 := min_le_left _ _
  have hε₁ : ε ≤ δ₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hε₂ : ε ≤ δ₂ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε, hε, by linarith, fun x hx => ?_⟩
  rcases x with ⟨i, t, s⟩ | ⟨j, p⟩
  · rcases stackBand_near_end hδ₁ hδ₁' hδ₂ hδ₂' hε hε₁ hε₂ (by linarith) i t s hx with ht | ht
    · refine ⟨i, false, t, s, ?_, rfl⟩
      simp only [Bool.false_eq_true, if_false, sub_zero, abs_of_nonneg t.2.1]
      exact ht
    · refine ⟨i, true, t, s, ?_, rfl⟩
      simp only [if_true]
      rw [abs_of_nonpos (by linarith [t.2.2])]
      linarith
  · exfalso
    have hf := annVal_far hδ₁ hδ₁' hδ₂ hδ₂' (annEquiv T₁ T₂ h j) p
    have hx' : (annVal T₁ T₂ h (annEquiv T₁ T₂ h j) p).2.2 < ε ∨
        1 - ε < (annVal T₁ T₂ h (annEquiv T₁ T₂ h j) p).2.2 := hx
    rcases hx' with hx' | hx' <;> linarith [hf.1, hf.2]

end TangleStacking
