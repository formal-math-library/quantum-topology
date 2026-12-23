import Canon.Models.TangleStacking.StackingCycle
import Canon.Models.TangleStacking.StackingInjective

open Set
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle ChainWalk

variable {Lab : Type w} {T₁ T₂ : RibbonTangle Lab} {h : T₁.target = T₂.source}

/-- A squeezed band off the paths lies strictly between the planes. -/
theorem pieceVal_mem_Ioo_of_not_onPath {p : StackPiece T₁ T₂}
    (hp : ¬ OnPath (stackNext T₁ T₂ h) p) (u s : I) :
    (pieceVal T₁ T₂ p u s).2.2 ∈ Ioo (0 : ℝ) 1 := by
  rcases p with b | b
  · have hm := T₁.mem_Icc (.inl (b, u, s))
    simp only [pieceVal, lowerSqueeze]
    by_cases h0 : (T₁.toFun (.inl (b, u, s))).2.2 = 0
    · exfalso
      obtain ⟨e, k, -, hk⟩ := end_of_height_zero T₁ b u s h0
      cases e
      · exact hp ⟨_, (isStart_inl_iff b).2 ⟨k, hk⟩, 0, rfl⟩
      · exact hp (onPath_of_next_eq_none ((stackNext_inl_eq_none_iff b).2 ⟨k, hk⟩))
    · have : 0 < (T₁.toFun (.inl (b, u, s))).2.2 := lt_of_le_of_ne hm.1 (Ne.symm h0)
      exact ⟨by linarith, by linarith [hm.2]⟩
  · have hm := T₂.mem_Icc (.inl (b, u, s))
    simp only [pieceVal, upperSqueeze]
    by_cases h1 : (T₂.toFun (.inl (b, u, s))).2.2 = 1
    · exfalso
      obtain ⟨e, k, -, hk⟩ := end_of_height_one T₂ b u s h1
      cases e
      · exact hp ⟨_, (isStart_inr_iff b).2 ⟨k, hk⟩, 0, rfl⟩
      · exact hp (onPath_of_next_eq_none ((stackNext_inr_eq_none_iff b).2 ⟨k, hk⟩))
    · have : (T₂.toFun (.inl (b, u, s))).2.2 < 1 := lt_of_le_of_ne hm.2 h1
      exact ⟨by linarith [hm.1], by linarith⟩

/-- The annulus of a cycle lies strictly between the planes. -/
theorem cycleGlue_mem_Ioo (q : CyclePoint (stackNext T₁ T₂ h)) (x : ℝ) (s : I) :
    (cycleGlue T₁ T₂ h q (x, (s : ℝ))).2.2 ∈ Ioo (0 : ℝ) 1 := by
  have hmem : x - ⌊x⌋ ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [Int.floor_le x], by linarith [Int.lt_floor_add_one x]⟩
  have hval : cycleGlue T₁ T₂ h q (x, (s : ℝ)) =
      pieceVal T₁ T₂ (cyclePiece h q ⌊x⌋) ⟨x - ⌊x⌋, hmem⟩ s :=
    pieceMap_coe _ ⟨x - ⌊x⌋, hmem⟩ s
  rw [hval]
  exact pieceVal_mem_Ioo_of_not_onPath ((stackCycle T₁ T₂ h ^ ⌊x⌋) q).2 _ _

/-- The pieces of a composite band lie on a path. -/
theorem onPath_bandChain (i : Fin (stackBands T₁ T₂ h)) {j : ℕ} (hj : j < bandLen T₁ T₂ h i) :
    OnPath (stackNext T₁ T₂ h) (bandChain T₁ T₂ h i j) :=
  ⟨_, (stackBandEquiv T₁ T₂ h i).2, j,
    walk_eq_piece partialInj_stackNext (stackBandEquiv T₁ T₂ h i).2 hj⟩

/-- A composite band and the annulus of a cycle are disjoint. -/
theorem stackBandMap_ne_cycleGlue (i : Fin (stackBands T₁ T₂ h))
    (q : CyclePoint (stackNext T₁ T₂ h)) (t s s' : I) (x : ℝ) :
    stackBandMap T₁ T₂ h i ((t : ℝ), (s : ℝ)) ≠ cycleGlue T₁ T₂ h q (x, (s' : ℝ)) := by
  intro he
  obtain ⟨j, hj, h1, h2⟩ := exists_segment (bandLen_pos h i) t.2
  have hmem : x - ⌊x⌋ ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [Int.floor_le x], by linarith [Int.lt_floor_add_one x]⟩
  have hval : cycleGlue T₁ T₂ h q (x, (s' : ℝ)) =
      pieceVal T₁ T₂ (cyclePiece h q ⌊x⌋) ⟨x - ⌊x⌋, hmem⟩ s' :=
    pieceMap_coe _ ⟨x - ⌊x⌋, hmem⟩ s'
  unfold stackBandMap at he
  rw [chainMap_coe (bandLen_pos h i) (bandChain_next h i) stackWidth_pos stackWidth_le
    stackWidth_le_eps' hj h1 h2 s, hval] at he
  set c := (stackCycle T₁ T₂ h ^ ⌊x⌋) q
  have hon := onPath_bandChain i hj
  rcases pieceVal_eq h he with ⟨hp, -, -⟩ | ⟨hn, -, -, -⟩ | ⟨hn, -, -, -⟩
  ·
    exact c.2 (by rw [show c.1 = cyclePiece h q ⌊x⌋ from rfl, ← hp]; exact hon)
  ·
    obtain ⟨st, hst, k, hk⟩ := hon
    refine c.2 ⟨st, hst, k + 1, ?_⟩
    rw [walk_succ, hk]
    exact hn
  ·
    have hc := next_cyclePerm partialInj_stackNext c
    rw [show cyclePiece h q ⌊x⌋ = c.1 from rfl, hc] at hn
    have := Option.some.inj hn
    exact (cyclePerm partialInj_stackNext c).2 (this ▸ hon)

/-- The annuli of two cycles meet only where they are one annulus at one angle. -/
theorem cycleGlue_inj {q q' : CyclePoint (stackNext T₁ T₂ h)} {x x' : ℝ} {s s' : I}
    (he : cycleGlue T₁ T₂ h q (x, (s : ℝ)) = cycleGlue T₁ T₂ h q' (x', (s' : ℝ))) :
    s = s' ∧ ∃ n : ℤ, ((stackCycle T₁ T₂ h ^ n) q' = q ∧ x' = x + n) := by
  have hm : x - ⌊x⌋ ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [Int.floor_le x], by linarith [Int.lt_floor_add_one x]⟩
  have hm' : x' - ⌊x'⌋ ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [Int.floor_le x'], by linarith [Int.lt_floor_add_one x']⟩
  have hv : cycleGlue T₁ T₂ h q (x, (s : ℝ)) =
      pieceVal T₁ T₂ (cyclePiece h q ⌊x⌋) ⟨x - ⌊x⌋, hm⟩ s := pieceMap_coe _ ⟨x - ⌊x⌋, hm⟩ s
  have hv' : cycleGlue T₁ T₂ h q' (x', (s' : ℝ)) =
      pieceVal T₁ T₂ (cyclePiece h q' ⌊x'⌋) ⟨x' - ⌊x'⌋, hm'⟩ s' :=
    pieceMap_coe _ ⟨x' - ⌊x'⌋, hm'⟩ s'
  rw [hv, hv'] at he
  rcases pieceVal_eq h he with ⟨hp, hu, hs⟩ | ⟨-, hu, -, -⟩ | ⟨-, hu, -, -⟩
  · refine ⟨hs, -⌊x⌋ + ⌊x'⌋, ?_, ?_⟩
    · have hq : (stackCycle T₁ T₂ h ^ ⌊x⌋) q = (stackCycle T₁ T₂ h ^ ⌊x'⌋) q' := Subtype.ext hp
      have : q = ((stackCycle T₁ T₂ h ^ ⌊x⌋)⁻¹ * stackCycle T₁ T₂ h ^ ⌊x'⌋) q' := by
        rw [Equiv.Perm.mul_apply, ← hq]
        simp
      rw [← zpow_neg, ← zpow_add] at this
      exact this.symm
    · have := congrArg Subtype.val hu
      simp only at this
      push_cast
      linarith
  · exfalso
    simp only at hu
    linarith [Int.lt_floor_add_one x]
  · exfalso
    simp only at hu
    linarith [Int.lt_floor_add_one x']

end TangleStacking
