/-
The movie of a saddle between two strands.
-/
import Canon.Models.FurtherTheorems.TangleMovie.Isotopy
import Canon.Models.FurtherTheorems.TangleMovie.PairTangle
import Canon.Models.FurtherTheorems.TangleMovie.PlainFrame

/-!
# A saddle

The cobordism `saddleCobordism` from two vertical strands of opposite directions to two arches, and
its movie, a saddle.
-/

open Set Filter
open scoped ContDiff Topology

namespace FurtherTheorems.TangleMovie

/-- Outside a square the saddle does not depend on the time. -/
theorem mem_band_iff {x : ℝ × ℝ × ℝ}
    (h : x.1 ∈ Icc (1 / 4 : ℝ) (7 / 4) → x.2.2 ∉ Icc (1 / 4 : ℝ) (7 / 4)) (t : ℝ) :
    (x, t) ∈ flatSurface bandFun ↔ x ∈ longCarrier throughTangle := by
  refine Iff.trans ?_ ((isLevel_through (t := 0) (by norm_num)).2.2.2.1 x)
  refine and_congr_right fun _ => ?_
  show bandSq x.2.2 t - (x.1 - 1) ^ 2 = 0 ↔ bandSq x.2.2 0 - (x.1 - 1) ^ 2 = 0
  by_cases hx : x.1 ∈ Icc (1 / 4 : ℝ) (7 / 4)
  · have hz : 1 / 2 ≤ (x.2.2 - 1) ^ 2 := by
      by_contra hcon
      refine h hx ⟨?_, ?_⟩ <;> nlinarith
    rw [bandSq_of_le_sq hz, bandSq_of_le_sq hz]
  · have hx' : 1 / 4 < (x.1 - 1) ^ 2 := by
      by_contra hcon
      refine hx ⟨?_, ?_⟩ <;> nlinarith
    have h1 := bandSq_le x.2.2 t
    have h2 := bandSq_le x.2.2 0
    exact ⟨fun h => by linarith, fun h => by linarith⟩

/-- The points of the two vertical lines. -/
theorem mem_longCarrier_through {p : ℝ × ℝ × ℝ} :
    p ∈ longCarrier throughTangle ↔ p.2.1 = 0 ∧ (p.1 = 1 / 2 ∨ p.1 = 3 / 2) := by
  refine ((isLevel_through (t := 0) (by norm_num)).2.2.2.1 p).symm.trans
    (and_congr_right fun _ => ?_)
  show bandSq p.2.2 0 - (p.1 - 1) ^ 2 = 0 ↔ _
  rw [bandSq_of_le _ (by norm_num), show (1 / 4 : ℝ) - (p.1 - 1) ^ 2 =
    (p.1 - 1 / 2) * (3 / 2 - p.1) - 0 by ring, sub_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero,
    eq_comm (a := (3 / 2 : ℝ))]

/-- One arch lies above the height `1` and one below it. -/
theorem snd_ne_one_of_mem_turn {p : ℝ × ℝ × ℝ} (h : p ∈ longCarrier turnTangle) : p.2.2 ≠ 1 := by
  obtain ⟨i, s, rfl⟩ := (mem_longCarrier_pairTangle _).1 h
  have h1 := archDrop_nonneg (s - 1 / 2)
  fin_cases i <;> norm_num [pairArc, halfTurn] <;> intro h <;> linarith

/-- The tops of the arches. -/
theorem mem_longCarrier_turn :
    (1, 0, 1 / 2) ∈ longCarrier turnTangle ∧ (1, 0, 3 / 2) ∈ longCarrier turnTangle := by
  constructor
  · refine (mem_longCarrier_pairTangle _).2 ⟨0, 1 / 2, ?_⟩
    norm_num [pairArc, halfTurn, archX_zero, archDrop_zero]
  · refine (mem_longCarrier_pairTangle _).2 ⟨1, 1 / 2, ?_⟩
    norm_num [pairArc, halfTurn, archX_zero, archDrop_zero]

/-- The saddle that turns two vertical strands into two arches. -/
noncomputable def saddleCobordism : TangleCobordism throughTangle turnTangle where
  carrier := flatSurface bandFun
  coframe := flatCoframe bandFun
  isClosed' := isClosed_flatSurface contDiff_bandFun.continuous
  exists_chart' _ hp := exists_isPositiveChart_flatSurface contDiff_bandFun hp
    (fderiv_bandFun_ne_zero hp.2)
  side' := by
    refine ⟨Icc (1 / 4) (7 / 4) ×ˢ Icc (-1 / 2) (1 / 2) ×ˢ Icc (1 / 4) (7 / 4), ?_,
      isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc), fun x hx t => ?_⟩
    · rintro x ⟨hx, hy, hz⟩
      show 0 < x.1 ∧ x.1 < 2 ∧ -1 < x.2.1 ∧ x.2.1 < 1 ∧ 0 < x.2.2 ∧ x.2.2 < 2
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith [hx.1, hx.2, hy.1, hy.2, hz.1, hz.2]
    · by_cases hy : x.2.1 = 0
      · exact mem_band_iff (fun h1 h2 => hx ⟨h1, by rw [hy]; norm_num, h2⟩) t
      · refine iff_of_false (fun h => hy h.1) fun h => ?_
        obtain ⟨i, s, rfl⟩ := (mem_longCarrier_pairTangle _).1 h
        exact hy rfl
  bottom' := ⟨1 / 4, by norm_num, fun _ ht => isLevel_through (le_of_lt ht)⟩
  top' := ⟨1 / 4, by norm_num, fun _ ht => isLevel_turn (by linarith)⟩

section Frames

/-- One strand runs upwards, from the left bottom end point, and one runs downwards. -/
abbrev pairSigns : Fin 2 ⊕ Fin 2 → Bool := Sum.elim ![true, false] ![false, true]

/-- The end points of two vertical strands of opposite directions. -/
def throughEnds : Fin 2 ⊕ Fin 2 ≃ Fin 2 × Bool where
  toFun := Sum.elim ![(0, false), (1, true)] ![(0, true), (1, false)]
  invFun e := if e.2 = decide (e.1 = 1) then Sum.inl e.1 else Sum.inr e.1
  left_inv := by decide
  right_inv := by decide

/-- The end points of two arches. -/
def turnEnds : Fin 2 ⊕ Fin 2 ≃ Fin 2 × Bool where
  toFun := Sum.elim ![(0, false), (0, true)] ![(1, true), (1, false)]
  invFun e := if e.1 = 0 then Sum.inl (if e.2 then 1 else 0) else Sum.inr (if e.2 then 0 else 1)
  left_inv := by decide
  right_inv := by decide

/-- The starting points of a pair of strands. -/
theorem endPoint_false {x z : ℝ → ℝ} (h : IsHalf x z) (i : Fin 2) :
    (pairTangle h).endPoint (i, false) = (1 - halfTurn i / 2, 0, 1 - halfTurn i) := by
  obtain ⟨h1, h2⟩ := h.start 0 (by norm_num)
  show (1 + halfTurn i * (x 0 - 1), (0 : ℝ), 1 + halfTurn i * (z 0 - 1)) = _
  rw [h1, h2]
  ring_nf

theorem throughTangle_endPoint_true (i : Fin 2) :
    throughTangle.endPoint (i, true) = (1 - halfTurn i / 2, 0, 1 + halfTurn i) := by
  show (1 + halfTurn i * (1 / 2 - 1), (0 : ℝ), 1 + halfTurn i * (tallHeight 1 - 1)) = _
  rw [tallHeight_of_ge (by norm_num)]
  ring_nf

theorem turnTangle_endPoint_true (i : Fin 2) :
    turnTangle.endPoint (i, true) = (1 + halfTurn i / 2, 0, 1 - halfTurn i) := by
  show (1 + halfTurn i * (1 + archX (1 - 1 / 2) - 1), (0 : ℝ),
    1 + halfTurn i * (1 / 2 - archDrop (1 - 1 / 2) - 1)) = _
  rw [archX_of_ge (by norm_num), archDrop_of_ge (by norm_num), abs_of_pos (by norm_num)]
  ring_nf

theorem isNumbering_through : IsNumbering throughTangle pairSigns throughEnds where
  sign := by decide
  bottom i := by
    fin_cases i <;> simp [throughEnds, endPoint_false, throughTangle_endPoint_true, halfTurn]
  top i := by
    show _ = (2 : ℝ)
    fin_cases i <;> norm_num [throughEnds, endPoint_false, throughTangle_endPoint_true, halfTurn]
  bottom_mono := strictMono_fin_two (by
    norm_num [throughEnds, endPoint_false, throughTangle_endPoint_true, halfTurn])
  top_mono := strictMono_fin_two (by
    norm_num [throughEnds, endPoint_false, throughTangle_endPoint_true, halfTurn])

theorem isNumbering_turn : IsNumbering turnTangle pairSigns turnEnds where
  sign := by decide
  bottom i := by
    fin_cases i <;> simp [turnEnds, endPoint_false, turnTangle_endPoint_true, halfTurn]
  top i := by
    show _ = (2 : ℝ)
    fin_cases i <;> norm_num [turnEnds, endPoint_false, turnTangle_endPoint_true, halfTurn]
  bottom_mono := strictMono_fin_two (by
    norm_num [turnEnds, endPoint_false, turnTangle_endPoint_true, halfTurn])
  top_mono := strictMono_fin_two (by
    norm_num [turnEnds, endPoint_false, turnTangle_endPoint_true, halfTurn])

/-- The parameters of the marks on every strand. -/
noncomputable def pairPar : Fin 2 → ℝ := ![1 / 4, 3 / 4]

theorem strictMono_pairPar : StrictMono pairPar := strictMono_fin_two (by norm_num [pairPar])

theorem pairPar_mem (r : Fin 2) : pairPar r ∈ Ioo (0 : ℝ) 1 := by
  fin_cases r <;> norm_num [pairPar]

/-- The frame of two vertical strands of opposite directions, with two marks on each. -/
noncomputable def throughFrame : Frame pairSigns :=
  plainFrame (by decide) (hasStraightEnds_pairTangle isHalf_through)
    (crossings_eq_empty (pairTangle_flat _)) (hasGenericProjection_of_flat (pairTangle_flat _))
    isNumbering_through strictMono_pairPar pairPar_mem

/-- The frame of two arches, with two marks on each. -/
noncomputable def turnFrame : Frame pairSigns :=
  plainFrame (by decide) (hasStraightEnds_pairTangle isHalf_turn)
    (crossings_eq_empty (pairTangle_flat _)) (hasGenericProjection_of_flat (pairTangle_flat _))
    isNumbering_turn strictMono_pairPar pairPar_mem

/-- The points of both frames that carry marks: two on every vertical line and the end points. -/
def pairMarks : Set (ℝ × ℝ × ℝ) :=
  {p | (p.1 = 1 / 2 ∨ p.1 = 3 / 2) ∧ p.2.1 = 0 ∧
    (p.2.2 = 0 ∨ p.2.2 = 1 / 4 ∨ p.2.2 = 7 / 4 ∨ p.2.2 = 2)}

theorem setOf_pairArc_eq {x z : ℝ → ℝ} (h : IsHalf x z) :
    {p | ∃ i s, (s = 0 ∨ s = 1 ∨ s ∈ range pairPar) ∧ (pairTangle h).arc i s = p} = pairMarks := by
  have hr : ∀ s, s ∈ range pairPar ↔ s = 3 / 4 ∨ s = 1 / 4 := fun s => by simp [pairPar]
  obtain ⟨a1, a2⟩ := h.start 0 (by norm_num)
  obtain ⟨b1, b2⟩ := h.start (1 / 4) (by norm_num)
  have key : ∀ i s p, (s = 0 ∨ s = 1 ∨ s = 3 / 4 ∨ s = 1 / 4) → pairArc x z i s = p →
      p ∈ {p | ∃ i s, (s = 0 ∨ s = 1 ∨ s ∈ range pairPar) ∧ (pairTangle h).arc i s = p} :=
    fun i s p hs hp => ⟨i, s, by rwa [hr], hp⟩
  ext p
  constructor
  · rintro ⟨i, s, hs, rfl⟩
    rw [hr] at hs
    show pairArc x z i s ∈ pairMarks
    rcases h.stop with h' | h' <;> obtain ⟨c1, c2⟩ := h' (3 / 4) (by norm_num) <;>
      obtain ⟨d1, d2⟩ := h' 1 (by norm_num) <;> rcases hs with rfl | rfl | rfl | rfl <;>
      fin_cases i <;> norm_num [pairMarks, pairArc, halfTurn, a1, a2, b1, b2, c1, c2, d1, d2]
  · obtain ⟨u, v, w⟩ := p
    rintro ⟨hu, hv, hw⟩
    simp only at hu hv hw
    subst hv
    rcases h.stop with h' | h' <;> obtain ⟨c1, c2⟩ := h' (3 / 4) (by norm_num) <;>
      obtain ⟨d1, d2⟩ := h' 1 (by norm_num) <;> rcases hu with rfl | rfl <;>
      rcases hw with rfl | rfl | rfl | rfl
    · exact key 0 0 _ (by simp) (by norm_num [pairArc, halfTurn, a1, a2])
    · exact key 0 (1 / 4) _ (by simp) (by norm_num [pairArc, halfTurn, b1, b2])
    · exact key 0 (3 / 4) _ (by simp) (by norm_num [pairArc, halfTurn, c1, c2])
    · exact key 0 1 _ (by simp) (by norm_num [pairArc, halfTurn, d1, d2])
    · exact key 1 1 _ (by simp) (by norm_num [pairArc, halfTurn, d1, d2])
    · exact key 1 (3 / 4) _ (by simp) (by norm_num [pairArc, halfTurn, c1, c2])
    · exact key 1 (1 / 4) _ (by simp) (by norm_num [pairArc, halfTurn, b1, b2])
    · exact key 1 0 _ (by simp) (by norm_num [pairArc, halfTurn, a1, a2])
    · exact key 0 0 _ (by simp) (by norm_num [pairArc, halfTurn, a1, a2])
    · exact key 0 (1 / 4) _ (by simp) (by norm_num [pairArc, halfTurn, b1, b2])
    · exact key 1 (3 / 4) _ (by simp) (by norm_num [pairArc, halfTurn, c1, c2])
    · exact key 1 1 _ (by simp) (by norm_num [pairArc, halfTurn, d1, d2])
    · exact key 0 1 _ (by simp) (by norm_num [pairArc, halfTurn, d1, d2])
    · exact key 0 (3 / 4) _ (by simp) (by norm_num [pairArc, halfTurn, c1, c2])
    · exact key 1 (1 / 4) _ (by simp) (by norm_num [pairArc, halfTurn, b1, b2])
    · exact key 1 0 _ (by simp) (by norm_num [pairArc, halfTurn, a1, a2])

theorem range_throughFrame : range throughFrame.place = pairMarks :=
  (range_place_plainFrame _ _ _ _ _ _ _).trans (setOf_pairArc_eq isHalf_through)

theorem range_turnFrame : range turnFrame.place = pairMarks :=
  (range_place_plainFrame _ _ _ _ _ _ _).trans (setOf_pairArc_eq isHalf_turn)

end Frames

section Step

/-- The map of the square `[-1, 1]²` onto the square of the saddle. -/
noncomputable def squareMap : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ) :=
  (LinearEquiv.smulOfNeZero ℝ (ℝ × ℝ) (3 / 4) (by norm_num)).toAffineEquiv.trans
    (AffineEquiv.constVAdd ℝ (ℝ × ℝ) (1, 1))

theorem squareMap_apply (p : ℝ × ℝ) : squareMap p = (1 + 3 / 4 * p.1, 1 + 3 / 4 * p.2) := rfl

theorem mem_image_squareMap {s t : Set ℝ} {x : ℝ × ℝ} :
    x ∈ squareMap '' (s ×ˢ t) ↔ 4 / 3 * (x.1 - 1) ∈ s ∧ 4 / 3 * (x.2 - 1) ∈ t := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [squareMap_apply]
    have h : ∀ r : ℝ, 4 / 3 * (1 + 3 / 4 * r - 1) = r := fun r => by ring
    exact ⟨(h p.1).symm ▸ hp.1, (h p.2).symm ▸ hp.2⟩
  · exact fun h => ⟨(4 / 3 * (x.1 - 1), 4 / 3 * (x.2 - 1)), h, by
      rw [squareMap_apply]
      ext <;> ring⟩

theorem mem_image_Icc {x : ℝ × ℝ} : x ∈ squareMap '' Icc (-1, -1) (1, 1) ↔
    x.1 ∈ Icc (1 / 4 : ℝ) (7 / 4) ∧ x.2 ∈ Icc (1 / 4 : ℝ) (7 / 4) := by
  have h : ∀ r : ℝ, 4 / 3 * (r - 1) ∈ Icc (-1 : ℝ) 1 ↔ r ∈ Icc (1 / 4 : ℝ) (7 / 4) := fun r =>
    ⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩,
      fun h => ⟨by linarith [h.1], by linarith [h.2]⟩⟩
  rw [← Icc_prod_Icc, mem_image_squareMap, h, h]

/-- The saddle between the two frames. -/
theorem isSaddleStep : IsSaddleStep (flatSurface bandFun) throughFrame turnFrame 0 1
    fun x y => throughFrame.place x = turnFrame.place y := by
  have hV : ∀ p ∈ pairMarks, TangleB.proj p ∉ squareMap '' (Ioo (-1) 1 ×ˢ Ioo (-1) 1) := by
    rintro p ⟨-, -, hz⟩ hp
    have h := (mem_image_squareMap.1 hp).2
    change 4 / 3 * (p.2.2 - 1) ∈ Ioo (-1 : ℝ) 1 at h
    rcases hz with hz | hz | hz | hz <;> rw [hz] at h <;> norm_num at h
  have h1 : ∀ x, throughFrame.place x ∈ pairMarks := fun x =>
    range_throughFrame ▸ mem_range_self x
  have h2 : ∀ y, turnFrame.place y ∈ pairMarks := fun y => range_turnFrame ▸ mem_range_self y
  refine ⟨squareMap, 0, 1 / 2, fun q τ => bandSq (1 + 3 / 4 * q) τ / (9 / 16), by norm_num,
    ⟨?_, fun τ _ x hx => ?_⟩, fun τ _ p _ x hx => ?_, fun τ _ q _ => ?_, Or.inl fun τ _ =>
      ⟨fun h q _ => ?_, fun h => ?_⟩, ⟨fun x y => ⟨fun h => ⟨h, hV _ (h1 x)⟩, And.left⟩,
      fun x _ => ?_, fun y _ => ?_, fun p hp hpU => ?_⟩, fun e _ => ⟨hV _ (h1 _), hV _ (h1 _)⟩,
      fun e _ => ⟨hV _ (h2 _), hV _ (h2 _)⟩⟩
  · intro x hx
    obtain ⟨h3, h4⟩ := mem_image_Icc.1 hx
    exact ⟨⟨by linarith [h3.1], show _ < (2 : ℝ) by linarith [h3.2]⟩, by linarith [h4.1],
      show _ < (2 : ℝ) by linarith [h4.2]⟩
  · exact mem_band_iff (fun h3 h4 => hx (mem_image_Icc.2 ⟨h3, h4⟩)) τ
  · rw [squareMap_apply] at hx
    have h3 : x.1 = 1 + 3 / 4 * p.1 := congrArg Prod.fst hx
    have h4 : x.2.2 = 1 + 3 / 4 * p.2 := congrArg Prod.snd hx
    refine and_congr_right fun _ => ?_
    show bandSq x.2.2 τ - (x.1 - 1) ^ 2 = 0 ↔ _
    rw [h3, h4, eq_div_iff (by norm_num)]
    constructor <;> intro h <;> linarith
  · have := bandSq_le (1 + 3 / 4 * q) τ
    show bandSq (1 + 3 / 4 * q) τ / (9 / 16) < 1
    linarith
  · exact div_pos (bandSq_pos h _) (by norm_num)
  · have hz0 := Knot.saddleZeroSq_pos h
    have hz1 := Knot.saddleZeroSq_le h
    have hr : 0 < 8 / 3 * √(Knot.saddleZeroSq τ) := mul_pos (by norm_num) (Real.sqrt_pos.2 hz0)
    have hr2 : (8 / 3 * √(Knot.saddleZeroSq τ)) ^ 2 = 64 / 9 * Knot.saddleZeroSq τ := by
      rw [mul_pow, Real.sq_sqrt hz0.le]
      norm_num
    generalize 8 / 3 * √(Knot.saddleZeroSq τ) = r at hr hr2
    refine ⟨-r, r, by nlinarith, by linarith, by nlinarith, fun q _ => ?_⟩
    obtain ⟨h3, h4⟩ := bandSq_sign h (1 + 3 / 4 * q)
    rw [div_lt_iff₀ (by norm_num), zero_mul, h3, div_eq_zero_iff, or_iff_left (by norm_num), h4]
    refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
    · exact abs_lt.1 (abs_lt_of_sq_lt_sq (by linarith) hr.le)
    · have := sq_lt_sq' h.1 h.2
      linarith
    · exact (sq_eq_sq_iff_eq_or_eq_neg.1 (show q ^ 2 = r ^ 2 by linarith)).symm
    · rcases h with rfl | rfl <;> linarith
  · have h3 : throughFrame.place x ∈ range turnFrame.place := range_turnFrame ▸ h1 x
    exact h3.imp fun _ => Eq.symm
  · exact show turnFrame.place y ∈ range throughFrame.place from range_throughFrame ▸ h2 y
  · have hp' : p ∈ longCarrier throughTangle := by
      rcases hp with hp | hp
      · obtain ⟨i, s, -, rfl⟩ := mem_iUnion.1 hp
        exact mem_iUnion.2 ⟨Sum.inl i, s, rfl⟩
      · obtain ⟨j, -⟩ := mem_iUnion.1 hp
        exact j.elim0
    obtain ⟨hy, hx⟩ := mem_longCarrier_through.1 hp'
    obtain ⟨-, h3, h4⟩ := mem_image_Icc.1 hpU.1
    have h5 : ¬ (p.2.2 ∈ Ioo (1 / 4 : ℝ) (7 / 4)) := fun h5 => hpU.2 (mem_image_squareMap.2 (by
      show 4 / 3 * (p.1 - 1) ∈ Ioo (-1 : ℝ) 1 ∧ 4 / 3 * (p.2.2 - 1) ∈ Ioo (-1 : ℝ) 1
      refine ⟨?_, by linarith [h5.1], by linarith [h5.2]⟩
      rcases hx with hx | hx <;> rw [hx] <;> norm_num))
    have h6 : p ∈ range throughFrame.place := by
      rw [range_throughFrame]
      refine ⟨hx, hy, ?_⟩
      by_contra hcon
      rw [not_or, not_or, not_or] at hcon
      exact h5 ⟨lt_of_le_of_ne h3 (Ne.symm hcon.2.1), lt_of_le_of_ne h4 hcon.2.2.1⟩
    exact h6

/-- Between the times `0` and `1` the cobordism shows a saddle, and the marks stay. -/
theorem shows_saddle : saddleCobordism.Shows throughFrame turnFrame (some .saddle)
    (fun x y => throughFrame.place x = turnFrame.place y) 0 1 := by
  refine ⟨one_pos, ?_, ?_, isSaddleStep⟩
  · filter_upwards [isOpen_Iio.mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num)] with τ hτ
    exact isLevel_through (le_of_lt hτ)
  · filter_upwards [isOpen_Ioi.mem_nhds (show (5 / 8 : ℝ) < 1 by norm_num)] with τ hτ
    exact isLevel_turn (le_of_lt hτ)

end Step

end FurtherTheorems.TangleMovie
