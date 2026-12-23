/-
The movie of a second Reidemeister move of two strands.
-/
import Canon.Lemmas.Tangle.SmallCodes
import Canon.Models.FurtherTheorems.TangleMovie.PushedStrand
import Canon.Models.FurtherTheorems.TangleMovie.SaddleMovie

/-!
# A second Reidemeister move

Of two upward strands the left one is pushed over the right one.  In the first frame
`apartFrame` the diagram has no crossings, in the second one `bigonFrame` it has two.
-/

open Set Filter KhovanovRozansky
open scoped Topology

namespace FurtherTheorems.TangleMovie

section Points

/-- At the end the two strands cross at the heights `7/16` and `9/16`. -/
theorem mem_crossings_pushedTangle_one {c : ℝ × ℝ} : c ∈ (pushedTangle 1).crossings ↔
    c.1 = 19 / 16 ∧ (c.2 = 7 / 16 ∨ c.2 = 9 / 16) := by
  rw [mem_crossings_pushedTangle, reach_of_ge (by norm_num)]
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h => by rcases h with h | h <;> norm_num [h]⟩
  have h2 : (c.2 - 7 / 16) * (c.2 - 9 / 16) = 0 := by linarith
  exact (mul_eq_zero.1 h2).imp sub_eq_zero.1 sub_eq_zero.1

/-- The points of the first strand over the crossings. -/
theorem pushedTangle_arc_zero_of_eq {s : ℝ} (h : s = 7 / 16 ∨ s = 9 / 16) :
    (pushedTangle 1).arc 0 s = (19 / 16, -1 / 2, s) := by
  have h1 : push 1 s = 3 / 8 := push_eq_iff.2 (by
    rw [reach_of_ge (by norm_num)]
    rcases h with rfl | rfl <;> norm_num)
  have h2 : bulge s = 1 := bulge_of_mem (by rcases h with rfl | rfl <;> constructor <;> norm_num)
  show ((13 / 16 + push 1 s, -(bulge s / 2), s) : ℝ × ℝ × ℝ) = _
  rw [h1, h2]
  norm_num

theorem pushedTangle_arc_one (t s : ℝ) : (pushedTangle t).arc 1 s = (19 / 16, 0, s) := rfl

/-- At the end the diagram has two crossings of opposite signs. -/
theorem exists_crossings_pushedTangle_one : ∃ c c', (pushedTangle 1).crossings = {c, c'} ∧
    (pushedTangle 1).IsPositiveCrossing c ∧ ¬ (pushedTangle 1).IsPositiveCrossing c' := by
  have hg := isGraphOf_pushedTangle 1
  have h0 : ∀ s, deriv (pushedX 1 1) s = 0 := fun s => deriv_const s _
  refine ⟨(19 / 16, 7 / 16), (19 / 16, 9 / 16), ext fun c => ?_, ?_, ?_⟩
  · rw [mem_crossings_pushedTangle_one, mem_insert_iff, mem_singleton_iff, Prod.ext_iff,
      Prod.ext_iff, and_or_left]
  · have h := pushedTangle_arc_zero_of_eq (Or.inl rfl)
    rw [hg 0] at h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    have h3 : pushedY 0 (7 / 16) = -1 / 2 := (Prod.ext_iff.1 h2).1
    refine hg.isPositiveCrossing_iff.2 ⟨0, 1, by norm_num, h1, rfl, ?_, ?_⟩
    · show pushedY 0 (7 / 16) < 0
      rw [h3]
      norm_num
    · rw [h0, deriv_pushedX_zero _ (by norm_num)]
      norm_num
  · have h := pushedTangle_arc_zero_of_eq (Or.inr rfl)
    rw [hg 0] at h
    have h1 : pushedY 0 (9 / 16) = -1 / 2 := (Prod.ext_iff.1 (Prod.ext_iff.1 h).2).1
    have h2 : pushedY 1 (9 / 16) = 0 := rfl
    rw [hg.isPositiveCrossing_iff]
    rintro ⟨i, j, -, -, -, hy, hd⟩
    fin_cases i <;> fin_cases j
    · exact lt_irrefl _ hy
    · change deriv (pushedX 1 1) (9 / 16) < deriv (pushedX 1 0) (9 / 16) at hd
      rw [h0, deriv_pushedX_zero _ (by norm_num)] at hd
      norm_num at hd
    · change pushedY 1 (9 / 16) < pushedY 0 (9 / 16) at hy
      rw [h1, h2] at hy
      norm_num at hy
    · exact lt_irrefl _ hy

/-- Between the heights `1/4` and `3/4` the strands are in a round disc. -/
theorem sq_add_sq_lt (t : ℝ) (i : Fin 2) {s : ℝ} (h : s ∈ Ioo (1 / 4 : ℝ) (3 / 4)) :
    (((pushedTangle t).arc i s).1 - 1) ^ 2 + (s - 1 / 2) ^ 2 < (5 / 16) ^ 2 := by
  have hs : (s - 1 / 2) ^ 2 < 1 / 16 := by nlinarith [h.1, h.2]
  fin_cases i
  · show (13 / 16 + push t s - 1) ^ 2 + (s - 1 / 2) ^ 2 < (5 / 16) ^ 2
    have hr := (reach_mem t).2
    obtain ⟨h0, h1⟩ := push_nonneg_le t s
    rcases le_or_gt (push t s) (3 / 8) with h2 | h2
    · nlinarith
    · have h3 := h1.resolve_left (by linarith)
      nlinarith [push_le t s]
  · show ((19 / 16 : ℝ) - 1) ^ 2 + (s - 1 / 2) ^ 2 < (5 / 16) ^ 2
    linarith

/-- The strands are in the disc exactly between the heights `1/4` and `3/4`. -/
theorem proj_mem_disc_iff {t : ℝ} {i : Fin 2} {s : ℝ} :
    (TangleB.proj ((pushedTangle t).arc i s) ∈ disc (1, 1 / 2) (5 / 16) ↔
      s ∈ Icc (1 / 4 : ℝ) (3 / 4)) ∧
    (TangleB.proj ((pushedTangle t).arc i s) ∈ openDisc (1, 1 / 2) (5 / 16) ↔
      s ∈ Ioo (1 / 4 : ℝ) (3 / 4)) := by
  show ((((pushedTangle t).arc i s).1 - 1) ^ 2 + (s - 1 / 2) ^ 2 ≤ (5 / 16) ^ 2 ↔ _) ∧
    ((((pushedTangle t).arc i s).1 - 1) ^ 2 + (s - 1 / 2) ^ 2 < (5 / 16) ^ 2 ↔ _)
  by_cases h : s ∈ Ioo (1 / 4 : ℝ) (3 / 4)
  · have h1 := sq_add_sq_lt t i h
    exact ⟨iff_of_true h1.le (Ioo_subset_Icc_self h), iff_of_true h1 h⟩
  · have h1 : s ≤ 1 / 4 ∨ 3 / 4 ≤ s := by
      by_contra hcon
      rw [not_or, not_le, not_le] at hcon
      exact h hcon
    have h2 : ((![13 / 16, 19 / 16] : Fin 2 → ℝ) i - 1) ^ 2 = 9 / 256 := by
      fin_cases i <;> norm_num
    rw [pushedTangle_arc_of_notMem t i (h1.imp (by intro; linarith) (by intro; linarith)), h2]
    refine ⟨⟨fun h3 => ⟨by nlinarith, by nlinarith⟩, fun h3 => by nlinarith [h3.1, h3.2]⟩,
      iff_of_false (fun h3 => ?_) h⟩
    rcases h1 with h1 | h1 <;> nlinarith

end Points

section Frames

/-- Two strands run upwards. -/
abbrev upSigns : Fin 2 ⊕ Fin 2 → Bool := Sum.isLeft

/-- The end points of two upward strands. -/
abbrev upEnds : Fin 2 ⊕ Fin 2 ≃ Fin 2 × Bool :=
  (Equiv.boolProdEquivSum (Fin 2)).symm.trans (Equiv.prodComm _ _)

theorem pushedTangle_endPoint (t : ℝ) (i : Fin 2) (b : Bool) :
    (pushedTangle t).endPoint (i, b) = (![13 / 16, 19 / 16] i, 0, if b then 1 else 0) := by
  cases b
  · exact pushedTangle_arc_of_notMem t i (Or.inl (by norm_num))
  · exact pushedTangle_arc_of_notMem t i (Or.inr (by norm_num))

theorem isNumbering_pushedTangle (t : ℝ) : IsNumbering (pushedTangle t) upSigns upEnds where
  sign := by decide
  bottom i := by
    show ((pushedTangle t).endPoint (i, false)).2.2 = 0
    rw [pushedTangle_endPoint]
    rfl
  top i := by
    show ((pushedTangle t).endPoint (i, true)).2.2 = 1
    rw [pushedTangle_endPoint]
    rfl
  bottom_mono := strictMono_fin_two (by
    show ((pushedTangle t).endPoint (0, false)).1 < ((pushedTangle t).endPoint (1, false)).1
    rw [pushedTangle_endPoint, pushedTangle_endPoint]
    norm_num)
  top_mono := strictMono_fin_two (by
    show ((pushedTangle t).endPoint (0, true)).1 < ((pushedTangle t).endPoint (1, true)).1
    rw [pushedTangle_endPoint, pushedTangle_endPoint]
    norm_num)

theorem crossings_pushedTangle_zero : (pushedTangle 0).crossings = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun c hc => ?_
  have h := (mem_crossings_pushedTangle.1 hc).2
  rw [reach_of_le (by norm_num)] at h
  nlinarith [sq_nonneg (c.2 - 1 / 2)]

/-- The frame of the two strands without crossings, with two marks on each. -/
noncomputable def apartFrame : Frame upSigns :=
  plainFrame (by decide) (hasStraightEnds_pushedTangle 0) crossings_pushedTangle_zero
    (hasGenericProjection_pushedTangle_iff.2 (by norm_num)) (isNumbering_pushedTangle 0)
    strictMono_pairPar pairPar_mem

/-- The diagram of two upward strands of which the left one is pushed over the right one, with one
mark on every segment. -/
abbrev bigonCode : MarkedCode upSigns where
  code := TangleB.PD.Example.bigon
  orientation := TangleB.PD.Example.bigonUp
  marking := ⟨fun _ => 1, fun _ => rfl, fun _ _ _ => one_pos, fun j => j.elim0⟩
  out_eq := by decide

/-- The number of a dart on its strand, from the bottom to the top. -/
def bigonLevel : bigonCode.code.Dart → Fin 4 :=
  Sum.elim (fun x => if x.1 = 0 then 1 else 2) (Sum.elim (fun _ => 0) fun _ => 3)

/-- The strand of a dart. -/
def bigonStrand : bigonCode.code.Dart → Fin 2 :=
  Sum.elim (fun x => if (x.1 = 0 ↔ x.2 = 1 ∨ x.2 = 3) then 0 else 1) (Sum.elim id id)

/-- The heights of the darts. -/
noncomputable def bigonHeight : Fin 4 → ℝ := ![0, 7 / 16, 9 / 16, 1]

/-- The heights of the marks between the darts. -/
noncomputable def bigonMark : Fin 4 → ℝ := ![1 / 4, 1 / 2, 3 / 4, 1]

/-- A segment runs from a dart to the next one on its strand. -/
theorem bigonLevel_edge : ∀ d : bigonCode.code.Dart, bigonCode.orientation.out d = true →
    bigonStrand (bigonCode.code.edge d) = bigonStrand d ∧
      ∃ j : Fin 3, bigonLevel d = j.castSucc ∧ bigonLevel (bigonCode.code.edge d) = j.succ := by
  decide

/-- Between the heights of two darts that follow each other lies a mark and no crossing. -/
theorem bigonMark_mem (j : Fin 3) :
    bigonMark j.castSucc ∈ Ioo (bigonHeight j.castSucc) (bigonHeight j.succ) ∧
      ∀ s ∈ Ioo (bigonHeight j.castSucc) (bigonHeight j.succ), s ∈ Ioo (0 : ℝ) 1 ∧
        ¬ (s = 7 / 16 ∨ s = 9 / 16) := by
  fin_cases j
  · show (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) (7 / 16) ∧ ∀ s ∈ Ioo (0 : ℝ) (7 / 16), _
    refine ⟨by norm_num, fun s hs => ⟨⟨hs.1, by linarith [hs.2]⟩, ?_⟩⟩
    rintro (rfl | rfl)
    · exact lt_irrefl _ hs.2
    · norm_num at hs
  · show (1 / 2 : ℝ) ∈ Ioo (7 / 16 : ℝ) (9 / 16) ∧ ∀ s ∈ Ioo (7 / 16 : ℝ) (9 / 16), _
    refine ⟨by norm_num, fun s hs => ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩⟩
    rintro (rfl | rfl)
    · exact lt_irrefl _ hs.1
    · exact lt_irrefl _ hs.2
  · show (3 / 4 : ℝ) ∈ Ioo (9 / 16 : ℝ) 1 ∧ ∀ s ∈ Ioo (9 / 16 : ℝ) 1, _
    refine ⟨by norm_num, fun s hs => ⟨⟨by linarith [hs.1], hs.2⟩, ?_⟩⟩
    rintro (rfl | rfl)
    · norm_num at hs
    · exact lt_irrefl _ hs.1

theorem bigonHeight_mem (j : Fin 4) : bigonHeight j ∈ Icc (0 : ℝ) 1 := by
  fin_cases j <;> norm_num [bigonHeight]

/-- Between two darts that follow each other on a strand there is no crossing. -/
theorem proj_notMem_crossings {j : Fin 3} {s : ℝ} (i : Fin 2)
    (hs : s ∈ Ioo (bigonHeight j.castSucc) (bigonHeight j.succ)) :
    TangleB.proj ((pushedTangle 1).arc i s) ∉ (pushedTangle 1).crossings :=
  fun h => ((bigonMark_mem j).2 s hs).2 (mem_crossings_pushedTangle_one.1 h).2

/-- The code with two crossings is the code of the tangle at the end. -/
theorem isMarking_bigonCode : bigonCode.code.IsMarking bigonCode.orientation (pushedTangle 1)
    (fun d => Sum.inl (bigonStrand d)) fun d => bigonHeight (bigonLevel d) := by
  have ha := pushedTangle_arc_zero_of_eq (Or.inl rfl)
  have hb := pushedTangle_arc_zero_of_eq (Or.inr rfl)
  have ha' := pushedTangle_arc_one 1 (7 / 16)
  have hb' := pushedTangle_arc_one 1 (9 / 16)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h : ∀ x, bigonStrand (Sum.inl (bigonCode.code.opp x)) = bigonStrand (Sum.inl x) := by
      decide
    exact fun x => ⟨congrArg Sum.inl (h x), rfl⟩
  · exact fun d => bigonHeight_mem _
  · intro c
    fin_cases c
    · show (pushedTangle 1).arc 1 (7 / 16) ≠ (pushedTangle 1).arc 0 (7 / 16) ∧
        TangleB.proj ((pushedTangle 1).arc 1 (7 / 16)) =
          TangleB.proj ((pushedTangle 1).arc 0 (7 / 16))
      rw [ha, ha']
      norm_num [TangleB.proj]
    · show (pushedTangle 1).arc 0 (9 / 16) ≠ (pushedTangle 1).arc 1 (9 / 16) ∧
        TangleB.proj ((pushedTangle 1).arc 0 (9 / 16)) =
          TangleB.proj ((pushedTangle 1).arc 1 (9 / 16))
      rw [hb, hb']
      norm_num [TangleB.proj]
  · intro c
    fin_cases c
    · show true = true ↔
        TangleB.InFront ((pushedTangle 1).arc 0 (7 / 16)) ((pushedTangle 1).arc 1 (7 / 16))
      rw [ha, ha']
      norm_num [TangleB.InFront, TangleB.proj]
    · show false = true ↔
        TangleB.InFront ((pushedTangle 1).arc 1 (9 / 16)) ((pushedTangle 1).arc 0 (9 / 16))
      rw [hb, hb']
      norm_num [TangleB.InFront, TangleB.proj]
  · have hd := (isGraphOf_pushedTangle 1).deriv_arc
    have h1 : ∀ s, deriv (pushedX 1 1) s = 0 := fun s => deriv_const s _
    intro c
    fin_cases c
    · show false = true ↔ 0 < TangleB.det2
        (TangleB.proj (deriv ((pushedTangle 1).arc 1) (7 / 16)))
        (TangleB.proj (deriv ((pushedTangle 1).arc 0) (7 / 16)))
      rw [hd, hd, h1, deriv_pushedX_zero _ (by norm_num)]
      norm_num [TangleB.det2, TangleB.proj]
    · show false = true ↔ 0 < TangleB.det2
        (TangleB.proj (deriv ((pushedTangle 1).arc 0) (9 / 16)))
        (TangleB.proj (deriv ((pushedTangle 1).arc 1) (9 / 16)))
      rw [hd, hd, h1, deriv_pushedX_zero _ (by norm_num)]
      norm_num [TangleB.det2, TangleB.proj]
  · have hc : ∀ c : Fin 2, TangleB.proj ((pushedTangle 1).arc (bigonStrand (Sum.inl (c, 0)))
        (bigonHeight (bigonLevel (Sum.inl (c, 0))))) = (19 / 16, ![7 / 16, 9 / 16] c) := by
      intro c
      fin_cases c
      · exact congrArg TangleB.proj ha'
      · exact congrArg TangleB.proj hb
    refine BijOn.congr (f₁ := fun c : Fin 2 => ((19 / 16 : ℝ), (![7 / 16, 9 / 16] : Fin 2 → ℝ) c))
      ⟨fun c _ => mem_crossings_pushedTangle_one.2 ⟨rfl, ?_⟩, fun c _ c' _ h => ?_, fun q hq => ?_⟩
      fun c _ => (hc c).symm
    · fin_cases c
      · exact Or.inl rfl
      · exact Or.inr rfl
    · have h' := congrArg Prod.snd h
      fin_cases c <;> fin_cases c' <;> first | rfl | norm_num at h'
    · obtain ⟨h1, h2 | h2⟩ := mem_crossings_pushedTangle_one.1 hq
      · exact ⟨0, mem_univ _, Prod.ext h1.symm h2.symm⟩
      · exact ⟨1, mem_univ _, Prod.ext h1.symm h2.symm⟩
  · exact fun i => ⟨(i, false), rfl, rfl, rfl, by rw [pushedTangle_endPoint]; rfl⟩
  · exact (isNumbering_pushedTangle 1).bottom_mono
  · rintro ⟨i, b⟩ he
    rw [pushedTangle_endPoint] at he
    cases b
    · exact ⟨i, rfl⟩
    · exact absurd he one_ne_zero
  · exact fun i => ⟨(i, true), rfl, rfl, rfl, by rw [pushedTangle_endPoint]; rfl⟩
  · exact (isNumbering_pushedTangle 1).top_mono
  · rintro ⟨i, b⟩ he
    rw [pushedTangle_endPoint] at he
    cases b
    · exact absurd he zero_ne_one
    · exact ⟨i, rfl⟩
  · intro d hd
    obtain ⟨h1, j, h2, h3⟩ := bigonLevel_edge d hd
    have h4 := (bigonMark_mem j).1
    refine ⟨bigonHeight j.succ - bigonHeight j.castSucc, by linarith [h4.1, h4.2],
      congrArg Sum.inl h1, ?_, fun θ hθ => ?_⟩
    · show bigonHeight _ = bigonHeight _ + _
      rw [h2, h3]
      ring
    · show TangleB.proj ((pushedTangle 1).arc _ (bigonHeight (bigonLevel d) + θ)) ∉ _
      rw [h2]
      exact proj_notMem_crossings _ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  · exact (Nat.card_of_isEmpty).symm

/-- The points of the marks: the end points and the points at the heights of the marks. -/
noncomputable def bigonPlace : bigonCode.Mark → ℝ × ℝ × ℝ :=
  Sum.elim (fun p => (pushedTangle 1).endPoint (upEnds p))
    (Sum.elim (fun x => (pushedTangle 1).arc (bigonStrand x.1.1) (bigonMark (bigonLevel x.1.1)))
      fun x => x.1.elim0)

/-- The frame of the two strands with two crossings, with one mark on every segment. -/
noncomputable def bigonFrame : Frame upSigns where
  numArcs := 2
  numCircles := 0
  tangle := pushedTangle 1
  diagram := bigonCode
  place := bigonPlace
  isPlaced := by
    refine ⟨hasStraightEnds_pushedTangle 1, hasGenericProjection_pushedTangle_iff.2 (by norm_num),
      fun j => j.elim0, _, _, ⟨fun j => j.elim0, fun j => j.1.elim0, fun j => j.elim0,
        fun j => j.1.elim0⟩, isMarking_bigonCode, ?_, ?_, fun j => j.elim0⟩
    · rintro (i | i) <;> rfl
    · rintro ⟨d, hd⟩
      obtain ⟨-, j, h2, h3⟩ := bigonLevel_edge d hd
      have h4 := (bigonMark_mem j).1
      have h5 : bigonHeight (bigonLevel d) + (bigonMark (bigonLevel d) -
        bigonHeight (bigonLevel d)) = bigonMark (bigonLevel d) := by ring
      refine ⟨fun _ => bigonMark (bigonLevel d) - bigonHeight (bigonLevel d),
        Subsingleton.strictMono (α := Fin 1) _, fun r => ⟨?_, ?_, ?_, fun s hs => ?_⟩⟩
      · rw [h2]
        linarith [h4.1]
      · rw [h5]
        rfl
      · rw [h5, h2]
        exact (pushedTangle 1).arc_mem_openBox _ _ ((bigonMark_mem j).2 _ h4).1
      · rw [h2] at hs ⊢
        exact proj_notMem_crossings _ ⟨by linarith [hs.1], by linarith [hs.2, h4.2]⟩
  loopDir_iff j := j.elim0

end Frames

section Step

/-- The parts of the two strands in the disc. -/
noncomputable def bigonArcs (j : Fin 2) : SubArc 2 0 := (Sum.inl j, 1 / 4, 3 / 4)

theorem meetsDisc_pushedTangle (t : ℝ) :
    MeetsDisc (pushedTangle t) (1, 1 / 2) (5 / 16) bigonArcs := by
  rintro (i | i) s
  · refine ⟨proj_mem_disc_iff.1.trans ⟨fun h => ⟨i, rfl, s, h, rfl⟩, ?_⟩,
      proj_mem_disc_iff.2.trans ⟨fun h => ⟨i, rfl, s, h, rfl⟩, ?_⟩⟩ <;>
    · rintro ⟨_, -, u, hu, hs⟩
      exact (show s = u from hs) ▸ hu
  · exact i.elim0

/-- The double points of the two strands are the crossings. -/
theorem mem_doublePoints_pushedTangle {t : ℝ} {i j : Fin 2} {p : ℝ × ℝ}
    (h : p ∈ doublePoints (pushedTangle t) bigonArcs i j) :
    i ≠ j ∧ p.1 = p.2 ∧ TangleB.proj ((pushedTangle t).arc i p.1) ∈ (pushedTangle t).crossings := by
  obtain ⟨h1, -, h3, h4⟩ := h
  change p.1 ∈ Icc (1 / 4 : ℝ) (3 / 4) at h1
  have h5 : p.1 = p.2 := congrArg Prod.snd h4
  have h6 : i ≠ j := fun h => (h3 h).ne h5
  refine ⟨h6, h5, (isGraphOf_pushedTangle t).mem_crossings.2 ⟨i, j, h6, ?_, rfl, ?_⟩⟩
  · show p.1 ∈ Icc (0 : ℝ) 1
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  · show pushedX t j p.1 = pushedX t i p.1
    exact h5 ▸ (congrArg Prod.fst h4).symm

/-- In the disc one strand is pushed over the other one. -/
theorem addsBigon_pushedTangle :
    AddsBigon (pushedTangle 0) (pushedTangle 1) (1, 1 / 2) (5 / 16) := by
  refine ⟨bigonArcs, meetsDisc_pushedTangle 0, meetsDisc_pushedTangle 1, fun i j => ?_, fun i => ?_,
    (7 / 16, 7 / 16), (9 / 16, 9 / 16), ?_, by norm_num, ?_, ?_⟩
  · refine eq_empty_iff_forall_notMem.2 fun p hp => ?_
    have h := (mem_doublePoints_pushedTangle hp).2.2
    rw [crossings_pushedTangle_zero] at h
    exact h
  · exact eq_empty_iff_forall_notMem.2 fun p hp => (mem_doublePoints_pushedTangle hp).1 rfl
  · ext p
    constructor
    · intro hp
      obtain ⟨-, h1, h2⟩ := mem_doublePoints_pushedTangle hp
      rcases (mem_crossings_pushedTangle_one.1 h2).2 with h | h
      · exact Or.inl (Prod.ext h (h1.symm.trans h))
      · exact Or.inr (Prod.ext h (h1.symm.trans h))
    · have key : ∀ s : ℝ, s = 7 / 16 ∨ s = 9 / 16 →
          (s, s) ∈ doublePoints (pushedTangle 1) bigonArcs 0 1 := fun s hs => by
        have h : s ∈ Icc (1 / 4 : ℝ) (3 / 4) := by rcases hs with rfl | rfl <;> norm_num
        refine ⟨h, h, fun h => absurd h zero_ne_one, ?_⟩
        show TangleB.proj ((pushedTangle 1).arc 0 s) = TangleB.proj ((pushedTangle 1).arc 1 s)
        rw [pushedTangle_arc_zero_of_eq hs, pushedTangle_arc_one]
        rfl
      rintro (rfl | rfl)
      · exact key _ (Or.inl rfl)
      · exact key _ (Or.inr rfl)
  · show TangleB.InFront ((pushedTangle 1).arc 0 (7 / 16)) ((pushedTangle 1).arc 1 (7 / 16))
    rw [pushedTangle_arc_zero_of_eq (Or.inl rfl), pushedTangle_arc_one]
    norm_num [TangleB.InFront, TangleB.proj]
  · show TangleB.InFront ((pushedTangle 1).arc 0 (9 / 16)) ((pushedTangle 1).arc 1 (9 / 16))
    rw [pushedTangle_arc_zero_of_eq (Or.inr rfl), pushedTangle_arc_one]
    norm_num [TangleB.InFront, TangleB.proj]

/-- The points of both frames that carry marks: two on every strand and the end points. -/
def upMarks : Set (ℝ × ℝ × ℝ) :=
  {p | ∃ i : Fin 2, ∃ s, (s = 0 ∨ s = 1 ∨ s ∈ range pairPar) ∧ (![13 / 16, 19 / 16] i, 0, s) = p}

theorem arc_eq_of_mem (t : ℝ) (i : Fin 2) {s : ℝ} (hs : s = 0 ∨ s = 1 ∨ s ∈ range pairPar) :
    (pushedTangle t).arc i s = (![13 / 16, 19 / 16] i, 0, s) := by
  refine pushedTangle_arc_of_notMem t i ?_
  rcases hs with rfl | rfl | ⟨r, rfl⟩
  · norm_num
  · norm_num
  · fin_cases r <;> norm_num [pairPar]

theorem range_apartFrame : range apartFrame.place = upMarks := by
  refine (range_place_plainFrame _ _ _ _ _ _ _).trans (ext fun p => ?_)
  exact exists_congr fun i => exists_congr fun s => and_congr_right fun hs => by
    rw [arc_eq_of_mem 0 i hs]

/-- Whether a mark of the second frame is not one of the two marks between the crossings. -/
def isOuter : bigonCode.Mark → Bool :=
  Sum.elim (fun _ => true) (Sum.elim (fun x => decide (bigonLevel x.1.1 ≠ 1)) fun x => x.1.elim0)

/-- The outer marks of the second frame are those of the first one. -/
theorem bigonPlace_of_isOuter {y : bigonCode.Mark} (h : isOuter y = true) :
    bigonPlace y ∈ upMarks := by
  have key : ∀ (i : Fin 2) {s : ℝ}, (s = 0 ∨ s = 1 ∨ s ∈ range pairPar) →
      (pushedTangle 1).arc i s ∈ upMarks := fun i s hs => ⟨i, s, hs, (arc_eq_of_mem 1 i hs).symm⟩
  rcases y with (i | i) | ⟨⟨d, hd⟩, r⟩ | ⟨j, -⟩
  · exact key i (Or.inl rfl)
  · exact key i (Or.inr (Or.inl rfl))
  · have h1 : bigonLevel d ≠ 1 := of_decide_eq_true h
    obtain ⟨-, j, hj, -⟩ := bigonLevel_edge d hd
    refine key _ (Or.inr (Or.inr ?_))
    show bigonMark (bigonLevel d) ∈ range pairPar
    rw [hj] at h1 ⊢
    fin_cases j
    · exact ⟨0, rfl⟩
    · exact absurd rfl h1
    · exact ⟨1, rfl⟩
  · exact j.elim0

/-- The two other marks lie in the disc. -/
theorem proj_bigonPlace_mem {y : bigonCode.Mark} (h : isOuter y = false) :
    TangleB.proj (bigonPlace y) ∈ openDisc (1, 1 / 2) (5 / 16) := by
  rcases y with i | ⟨⟨d, hd⟩, r⟩ | ⟨j, -⟩
  · exact absurd (show true = false from h) (by decide)
  · have h1 : bigonLevel d = 1 := by simpa [isOuter] using h
    refine proj_mem_disc_iff.2.2 ?_
    show bigonMark (bigonLevel d) ∈ Ioo (1 / 4 : ℝ) (3 / 4)
    rw [h1]
    show (1 / 2 : ℝ) ∈ Ioo (1 / 4 : ℝ) (3 / 4)
    norm_num
  · exact j.elim0

/-- The arcs between consecutive marks have outer marks as their ends. -/
theorem isOuter_of_mem_arcs :
    ∀ e ∈ bigonCode.arcs, isOuter e.1 = true ∧ isOuter e.2 = true := by
  decide

theorem upMarks_subset : upMarks ⊆ range bigonFrame.place := by
  rintro _ ⟨i, s, hs, rfl⟩
  rw [← arc_eq_of_mem 1 i hs]
  rcases hs with rfl | rfl | ⟨r, rfl⟩
  · exact ⟨Sum.inl (Sum.inl i), rfl⟩
  · exact ⟨Sum.inl (Sum.inr i), rfl⟩
  · fin_cases r
    · exact ⟨(Sum.inr (Sum.inl ⟨⟨Sum.inr (Sum.inl i), rfl⟩, 0⟩) : bigonCode.Mark), rfl⟩
    · fin_cases i
      · exact ⟨(Sum.inr (Sum.inl ⟨⟨Sum.inl (1, 2), rfl⟩, 0⟩) : bigonCode.Mark), rfl⟩
      · exact ⟨(Sum.inr (Sum.inl ⟨⟨Sum.inl (1, 1), rfl⟩, 0⟩) : bigonCode.Mark), rfl⟩

theorem proj_notMem_of_mem_upMarks {p : ℝ × ℝ × ℝ} (hp : p ∈ upMarks) :
    TangleB.proj p ∉ openDisc (1, 1 / 2) (5 / 16) := by
  obtain ⟨i, s, hs, rfl⟩ := hp
  rw [← arc_eq_of_mem 0 i hs, proj_mem_disc_iff.2]
  rcases hs with rfl | rfl | ⟨r, rfl⟩
  · norm_num
  · norm_num
  · fin_cases r <;> norm_num [pairPar]

/-- The marks of the two frames agree outside the disc. -/
theorem agreeOff_bigon : AgreeOff apartFrame bigonFrame
    (fun x y => apartFrame.place x = bigonFrame.place y) (disc (1, 1 / 2) (5 / 16))
    (openDisc (1, 1 / 2) (5 / 16)) := by
  have h1 : ∀ x, apartFrame.place x ∈ upMarks := fun x => range_apartFrame ▸ mem_range_self x
  refine ⟨fun x y => ⟨fun h => ⟨h, proj_notMem_of_mem_upMarks (h1 x)⟩, And.left⟩, fun x _ => ?_,
    fun y hy => ?_, fun p hp hU => ?_⟩
  · exact (upMarks_subset (h1 x)).imp fun _ => Eq.symm
  · have h2 : isOuter y = true := by
      by_contra hcon
      exact hy (proj_bigonPlace_mem (Bool.eq_false_iff.2 hcon))
    exact show bigonFrame.place y ∈ range apartFrame.place from
      range_apartFrame ▸ bigonPlace_of_isOuter h2
  · obtain ⟨i, s, -, rfl⟩ := (isGraphOf_pushedTangle 0).mem_carrier.1 hp
    have h2 := (isGraphOf_pushedTangle 0 i s)
    rw [← h2] at hU ⊢
    have h3 := proj_mem_disc_iff.1.1 hU.1
    have h4 := mt proj_mem_disc_iff.2.2 hU.2
    have h5 : s = 1 / 4 ∨ s = 3 / 4 := by
      by_contra hcon
      rw [not_or] at hcon
      exact h4 ⟨lt_of_le_of_ne h3.1 (Ne.symm hcon.1), lt_of_le_of_ne h3.2 hcon.2⟩
    have h6 : s = 0 ∨ s = 1 ∨ s ∈ range pairPar := Or.inr (Or.inr (by
      rcases h5 with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩))
    exact show _ ∈ range apartFrame.place from
      range_apartFrame ▸ ⟨i, s, h6, (arc_eq_of_mem 0 i h6).symm⟩

/-- Two marks of the second frame lie in the disc, each alone on a segment between the crossings. -/
theorem exists_marks_bigonFrame : bigonFrame.HasFewMarks (openDisc (1, 1 / 2) (5 / 16)) ∧
    ∃ x y, x ≠ y ∧ TangleB.proj (bigonFrame.place x) ∈ openDisc (1, 1 / 2) (5 / 16) ∧
      TangleB.proj (bigonFrame.place y) ∈ openDisc (1, 1 / 2) (5 / 16) := by
  let x : bigonCode.Mark := Sum.inr (Sum.inl ⟨⟨Sum.inl (0, 1), rfl⟩, 0⟩)
  let y : bigonCode.Mark := Sum.inr (Sum.inl ⟨⟨Sum.inl (0, 2), rfl⟩, 0⟩)
  refine ⟨fun e he => (isOuter_of_mem_arcs e he).imp
      (fun h => proj_notMem_of_mem_upMarks (bigonPlace_of_isOuter h))
      fun h => proj_notMem_of_mem_upMarks (bigonPlace_of_isOuter h),
    x, y, fun h => ?_, proj_bigonPlace_mem rfl, proj_bigonPlace_mem rfl⟩
  have h1 : (Sum.inl (0, 1) : bigonCode.code.Dart) = Sum.inl (0, 2) :=
    congrArg (fun m => m.1.1) (Sum.inl.inj (Sum.inr.inj h))
  exact absurd h1 (by decide)

/-- The cobordism swept out by the strand that is pushed over the other one. -/
noncomputable def bigonCobordism : TangleCobordism (pushedTangle 0) (pushedTangle 1) :=
  .ofMotion isMotion_pushedTangle

/-- One strand is pushed over the other one by one Reidemeister move. -/
theorem isReidemeisterStep_bigon : IsReidemeisterStep bigonCobordism.carrier apartFrame bigonFrame
    0 1 fun x y => apartFrame.place x = bigonFrame.place y := by
  refine ⟨pushedTangle, (1, 1 / 2), 5 / 16, 1 / 2, ⟨isMotion_pushedTangle.2, rfl,
    ⟨Equiv.refl _, fun i => rfl⟩, fun τ _ => ⟨isMotion_pushedTangle.straight τ, fun x => Iff.rfl⟩⟩,
    by norm_num, fun x hx => ?_, fun τ _ => hasGenericProjection_pushedTangle_iff,
    fun τ _ i s => ?_, Or.inr (Or.inr (Or.inl addsBigon_pushedTangle)), agreeOff_bigon,
    fun e _ => ?_, exists_marks_bigonFrame.1⟩
  · have h : (x.1 - 1) ^ 2 + (x.2 - 1 / 2) ^ 2 ≤ (5 / 16 : ℝ) ^ 2 := hx
    exact ⟨⟨by nlinarith, show _ < (2 : ℝ) by nlinarith⟩, by nlinarith,
      show _ < (1 : ℝ) by nlinarith⟩
  · rcases i with i | i
    · refine ⟨fun h => ?_, fun h => proj_mem_disc_iff.1.2 (proj_mem_disc_iff.1.1 h)⟩
      have h1 : s ≤ 7 / 24 ∨ 17 / 24 ≤ s := by
        by_contra hcon
        rw [not_or, not_le, not_le] at hcon
        exact h (proj_mem_disc_iff.1.2 ⟨by linarith, by linarith⟩)
      exact (pushedTangle_arc_of_notMem τ i h1).trans (pushedTangle_arc_of_notMem 0 i h1).symm
    · exact i.elim0
  · exact ⟨proj_notMem_of_mem_upMarks (range_apartFrame ▸ mem_range_self _),
      proj_notMem_of_mem_upMarks (range_apartFrame ▸ mem_range_self _)⟩

/-- Between the times `0` and `1` the cobordism shows that one strand is pushed over the other
one. -/
theorem shows_bigon : bigonCobordism.Shows apartFrame bigonFrame (some .reidemeister)
    (fun x y => apartFrame.place x = bigonFrame.place y) 0 1 := by
  have h {T : TangleB 2 0} {τ : ℝ} (hT : pushedTangle τ = T) : bigonCobordism.HasLevel T τ :=
    hT ▸ TangleCobordism.hasLevel_ofMotion isMotion_pushedTangle τ
  refine ⟨one_pos, ?_, ?_, isReidemeisterStep_bigon⟩
  · filter_upwards [isOpen_Iio.mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num)] with τ hτ
    exact h (isMotion_pushedTangle.before τ hτ)
  · filter_upwards [isOpen_Ioi.mem_nhds (show (1 - 1 / 4 : ℝ) < 1 by norm_num)] with τ hτ
    exact h (isMotion_pushedTangle.after τ hτ)

end Step

end FurtherTheorems.TangleMovie
