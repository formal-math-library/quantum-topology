/-
The stages that pull two stacked resolved drawings apart.
-/
import Canon.Lemmas.Skein.SLnCounit.MovedFamily

/-!
# Pulling a stack apart

Let the upper of two resolved drawings have the larger first coordinate wherever the two have
the same second coordinate and level.  Both are carried to common slots through three stages: they
are squeezed into the two halves in the first coordinate, then also in the second coordinate, and
then the first squeeze is undone.  In the last stage the two drawings stand side by side in the
lower half of the cube, and in the upper half their end points run along lanes into the common
slots, those of the upper drawing in front.  The stages do not change the value.

## Main definitions

* `Skein.SLnCounit.stagePlacement`: placements with collars deflected to given slots.
* `Skein.SLnCounit.stage₀`, `Skein.SLnCounit.stage₁`, `Skein.SLnCounit.stage₂`,
  `Skein.SLnCounit.stage₃`: the stages.
* `Skein.SLnCounit.IsStacked`: one drawing lies over another, with slots for all ends.

## Main results

* `Skein.SLnCounit.IsStacked.presentedVal_stage`: the first and the last stage have one value.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped ContDiff

noncomputable section

universe u

namespace Skein.SLnCounit

open SLnSkein

variable {n : ℕ} {N N' : Net n}

/-- The position of a continuation over the level `t` before it is turned to its slot. -/
def collarBase (D : Drawing N) (η : ℝ) (i : Fin N.ends) (t : ℝ) : ℝ × ℝ :=
  ((D.reading.pos (N.freeEnd i)).1 -
      η * collarDrift (-((t - 1 / 2) / (D.away (N.freeEnd i)).2.2) / η) *
        (D.away (N.freeEnd i)).1,
    (D.reading.pos (N.freeEnd i)).2.1 -
      η * collarDrift (-((t - 1 / 2) / (D.away (N.freeEnd i)).2.2) / η) *
        (D.away (N.freeEnd i)).2.1)

/-- The last change of levels: half the level, up to just before the top. -/
def finalHeight (t : ℝ) : ℝ :=
  t / 2 + smoothStep (92 / 100) (98 / 100) t / 2

/-- The time of the lanes over a level. -/
def laneTime (t : ℝ) : ℝ :=
  2 * finalHeight t - 1

/-- The side of a part: `1 / 2` for the upper and `0` for the lower. -/
def sideShift (upper : Bool) : ℝ :=
  if upper then 1 / 2 else 0

/-- The direction of a part from the middle. -/
def sideSign (upper : Bool) : ℝ :=
  if upper then 1 else -1

/-- A placement that deflects the collars: the first coordinate goes to the middle plus an
offset, the second to a mixture of the moved slot and the target. -/
def stagePlacement (D : Drawing N) (η : ℝ) (w : Fin N.ends → ℝ) (m : Block) (h off mix : ℝ → ℝ) :
    Placement N where
  block := m
  height := h
  track i t :=
    ((1 - smoothStep (8 / 10) (9 / 10) t) * (m.1.1 + m.2.1.1 * (collarBase D η i t).1) +
        smoothStep (8 / 10) (9 / 10) t * (1 / 2 + off t),
      (1 - smoothStep (6 / 10) (7 / 10) t) * (m.1.2 + m.2.2.2 * (collarBase D η i t).2) +
        smoothStep (6 / 10) (7 / 10) t *
          ((1 - mix t) * (m.1.2 + m.2.2.2 * slot N.ends i) + mix t * w i))

/-- At first nothing is moved. -/
def stage₀ (D : Drawing N) (η : ℝ) (w : Fin N.ends → ℝ) : Placement N :=
  stagePlacement D η w ((0, 0), (1, 0), 0, 1) id (fun _ => 0) fun _ => 1

/-- The squeeze in the first coordinate. -/
def stage₁ (D : Drawing N) (η : ℝ) (w : Fin N.ends → ℝ) (upper : Bool) : Placement N :=
  stagePlacement D η w ((sideShift upper, 0), (1 / 2, 0), 0, 1) id (fun _ => 0) fun _ => 1

/-- The squeeze in both coordinates. -/
def stage₂ (D : Drawing N) (η : ℝ) (w : Fin N.ends → ℝ) (upper : Bool) : Placement N :=
  stagePlacement D η w ((sideShift upper, sideShift upper), (1 / 2, 0), 0, 1 / 2) finalHeight
    (fun t => sideSign upper / 4 * (1 - smoothStep (7 / 9) (8 / 9) (laneTime t)))
    fun t => smoothStep (4 / 9) (5 / 9) (laneTime t)

/-- The squeeze in the second coordinate, with lanes above. -/
def stage₃ (D : Drawing N) (η : ℝ) (w : Fin N.ends → ℝ) (upper : Bool) : Placement N :=
  stagePlacement D η w ((0, sideShift upper), (1, 0), 0, 1 / 2) finalHeight
    (fun t => sideSign upper / 4 *
      (smoothStep (1 / 9) (2 / 9) (laneTime t) - smoothStep (7 / 9) (8 / 9) (laneTime t)))
    fun t => smoothStep (4 / 9) (5 / 9) (laneTime t)

/-- A smooth step lies between `0` and `1`. -/
theorem smoothStep_mem_Icc (a b t : ℝ) : smoothStep a b t ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothStep_nonneg _ _ _, smoothStep_le_one _ _ _⟩

/-- The last change of levels is smooth, with positive derivative. -/
theorem finalHeight_smooth : ContDiff ℝ ∞ finalHeight ∧ ∀ t, 0 < deriv finalHeight t := by
  have hs := contDiff_smoothStep (92 / 100) (98 / 100)
  refine ⟨(contDiff_id.div_const 2).add (hs.div_const 2), fun t => ?_⟩
  have hd : HasDerivAt finalHeight (1 / 2 + deriv (smoothStep (92 / 100) (98 / 100)) t / 2) t :=
    ((hasDerivAt_id t).div_const 2).add
      (((hs.differentiable (by simp) t).hasDerivAt).div_const 2)
  rw [hd.deriv]
  have := (monotone_smoothStep (show (92 / 100 : ℝ) < 98 / 100 by norm_num)).deriv_nonneg (x := t)
  linarith

/-- The lanes start after the collars are complete. -/
theorem lt_of_laneTime_pos {t : ℝ} (ht : 0 < laneTime t) : 92 / 100 < t := by
  by_contra h
  have h' := not_lt.1 h
  rw [laneTime, finalHeight, smoothStep_of_le (by norm_num) h'] at ht
  linarith

/-- Near the top the time of the lanes is the level. -/
theorem laneTime_eq {t : ℝ} (ht : 98 / 100 ≤ t) : laneTime t = t := by
  rw [laneTime, finalHeight, smoothStep_of_ge (by norm_num) ht]
  ring

/-- The collar in terms of its position before it turns. -/
theorem collarTrack_eq (D : Drawing N) (η : ℝ) (i : Fin N.ends) (t : ℝ)
    (hw : (D.away (N.freeEnd i)).2.2 ≠ 0) :
    collarTrack D η i t =
      ((1 - smoothStep (8 / 10) (9 / 10) t) * (collarBase D η i t).1 +
          smoothStep (8 / 10) (9 / 10) t * (1 / 2),
        (1 - smoothStep (6 / 10) (7 / 10) t) * (collarBase D η i t).2 +
          smoothStep (6 / 10) (7 / 10) t * slot N.ends i) := by
  simp only [collarTrack, collarPoint, collarBase, div_mul_cancel₀ _ hw, add_sub_cancel]

variable [NeZero n] {D : Drawing N} {C : Choice N} {η δ : ℝ} {r : Fin N.vertices → ℝ}
  {w : Fin N.ends → ℝ}

/-- Above the middle level the position before turning stays within the reach of the drift. -/
theorem Fits.collarBase_spec (h : Fits D C η δ r) (i : Fin N.ends) {t : ℝ} (ht : 1 / 2 ≤ t) :
    collarBase D η i t ∈ openSquare ∧
      |(collarBase D η i t).1 - (D.reading.pos (N.freeEnd i)).1| ≤
        η * |(D.away (N.freeEnd i)).1| ∧
      |(collarBase D η i t).2 - (D.reading.pos (N.freeEnd i)).2.1| ≤
        η * |(D.away (N.freeEnd i)).2.1| := by
  have hw := h.away_neg ((N.attach_eq_inl _ i).2 rfl)
  have hd : |collarDrift (-((t - 1 / 2) / (D.away (N.freeEnd i)).2.2) / η)| ≤ 1 :=
    abs_collarDrift_le (div_nonneg (neg_nonneg.2 (div_nonpos_of_nonneg_of_nonpos
      (by linarith) hw.le)) h.pos.le)
  have hb : ∀ p c : ℝ, |p - η * collarDrift (-((t - 1 / 2) / (D.away (N.freeEnd i)).2.2) / η) * c
      - p| ≤ η * |c| := fun p c => by
    rw [show ∀ z : ℝ, p - z - p = -z from fun z => by ring, abs_neg, abs_mul, abs_mul,
      abs_of_pos h.pos]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right h.pos.le hd) (abs_nonneg _)
  have h1 := abs_le.1 (hb (D.reading.pos (N.freeEnd i)).1 (D.away (N.freeEnd i)).1)
  have h2 := abs_le.1 (hb (D.reading.pos (N.freeEnd i)).2.1 (D.away (N.freeEnd i)).2.1)
  obtain ⟨f1, f2⟩ := lt_min_iff.1 (h.collar_fst i)
  obtain ⟨g1, g2⟩ := lt_min_iff.1 (h.collar_snd i)
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, hb _ _, hb _ _⟩ <;> simp only [collarBase] <;> linarith

/-- Two positions before turning have different first coordinates. -/
theorem Fits.collarBase_fst_injective (h : Fits D C η δ r) {i k : Fin N.ends} {t : ℝ}
    (ht : 1 / 2 ≤ t) (he : (collarBase D η i t).1 = (collarBase D η k t).1) : i = k := by
  by_contra hne
  have hg := h.collar_gap i k hne
  have hi := abs_le.1 (h.collarBase_spec i ht).2.1
  have hk := abs_le.1 (h.collarBase_spec k ht).2.1
  rcases abs_cases ((D.reading.pos (N.freeEnd i)).1 - (D.reading.pos (N.freeEnd k)).1) with
    ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at hg <;> nlinarith

/-- Stage placements with admissible parameters are admissible. -/
theorem isAdmissible_stagePlacement (h : Fits D C η δ r) (hw : StrictMono w)
    (hw' : ∀ i, w i ∈ Ioo (0 : ℝ) 1) {m : Block} (hm : m.IsRect) {ht : ℝ → ℝ}
    (hh : ContDiff ℝ ∞ ht) (hd : ∀ t, 0 < deriv ht t) (h0 : ht 0 = 0) (h1 : ht 1 = 1)
    {off mix : ℝ → ℝ} (ho : ContDiff ℝ ∞ off) (ho' : ∀ t, |off t| ≤ 1 / 4)
    (hx : ContDiff ℝ ∞ mix) (hx' : ∀ t, mix t ∈ Icc (0 : ℝ) 1)
    (hend : ∃ δ > 0, ∀ t, 1 - δ ≤ t → off t = off 1 ∧ mix t = 1) :
    (stagePlacement D η w m ht off mix).IsAdmissible D η where
  isRect := hm
  height_contDiff := hh
  height_deriv := hd
  height_zero := h0
  height_one := h1
  track_contDiff i := by
    have hs := contDiff_smoothStep (8 / 10) (9 / 10)
    have hs' := contDiff_smoothStep (6 / 10) (7 / 10)
    have hdr : ContDiff ℝ ∞ fun t : ℝ =>
        collarDrift (-((t - 1 / 2) / (D.away (N.freeEnd i)).2.2) / η) := by
      unfold collarDrift
      exact (((contDiff_id.sub contDiff_const).div_const _).neg.div_const _).mul
        (contDiff_const.sub (Real.smoothTransition.contDiff.comp
          (((contDiff_id.sub contDiff_const).div_const _).neg.div_const _)))
    unfold stagePlacement collarBase
    exact (((contDiff_const.sub hs).mul (contDiff_const.add (contDiff_const.mul
        (contDiff_const.sub ((contDiff_const.mul hdr).mul contDiff_const))))).add
        (hs.mul (contDiff_const.add ho))).prodMk
      (((contDiff_const.sub hs').mul (contDiff_const.add (contDiff_const.mul
        (contDiff_const.sub ((contDiff_const.mul hdr).mul contDiff_const))))).add
        (hs'.mul (((contDiff_const.sub hx).mul contDiff_const).add (hx.mul contDiff_const))))
  track_low i t ht := by
    rw [collarTrack_eq D η i t (h.away_neg ((N.attach_eq_inl _ i).2 rfl)).ne]
    simp [stagePlacement, smoothStep_of_le (show (6 / 10 : ℝ) < 7 / 10 by norm_num) ht,
      smoothStep_of_le (show (8 / 10 : ℝ) < 9 / 10 by norm_num) (by linarith : t ≤ 8 / 10)]
  track_mem i t ht := by
    obtain ⟨⟨⟨a0, a1⟩, b0, b1⟩, -⟩ := h.collarBase_spec i ht.1
    obtain ⟨-, -, hu, hv, x0, x1, y0, y1⟩ := hm
    obtain ⟨o0, o1⟩ := abs_le.1 (ho' t)
    obtain ⟨s0, s1⟩ := slot_mem N.ends i
    exact ⟨MovingPoints.combo_mem_Ioo ⟨by nlinarith, by nlinarith⟩
        ⟨by linarith, by linarith⟩ (smoothStep_nonneg _ _ _) (smoothStep_le_one _ _ _),
      MovingPoints.combo_mem_Ioo ⟨by nlinarith, by nlinarith⟩
        (MovingPoints.combo_mem_Ioo ⟨by nlinarith, by nlinarith⟩ (hw' i) (hx' t).1 (hx' t).2)
        (smoothStep_nonneg _ _ _) (smoothStep_le_one _ _ _)⟩
  track_injective i k t ht he := by
    simp only [stagePlacement, Prod.mk.injEq] at he
    rcases le_total t (8 / 10) with h8 | h8
    · rw [smoothStep_of_le (by norm_num) h8] at he
      refine h.collarBase_fst_injective ht.1 (mul_left_cancel₀ hm.2.2.1.ne' ?_)
      linarith [he.1]
    · by_contra hne
      wlog hik : i < k generalizing i k
      · exact this k i ⟨he.1.symm, he.2.symm⟩ (Ne.symm hne)
          (lt_of_le_of_ne (not_lt.1 hik) (Ne.symm hne))
      rw [smoothStep_of_ge (by norm_num) (by linarith : (7 / 10 : ℝ) ≤ t)] at he
      have hs := strictMono_slot N.ends hik
      rcases (hx' t).1.eq_or_lt with hm0 | hm0
      · rw [← hm0] at he
        nlinarith [he.2, mul_pos hm.2.2.2.1 (sub_pos.2 hs)]
      · nlinarith [he.2, mul_pos hm0 (sub_pos.2 (hw hik)),
          mul_nonneg (sub_nonneg.2 (hx' t).2) (mul_pos hm.2.2.2.1 (sub_pos.2 hs)).le]
  track_top := by
    obtain ⟨δ', hδ', hrest⟩ := hend
    refine ⟨min δ' (1 / 10), lt_min hδ' (by norm_num), fun i t ht => ?_⟩
    have h9 : (9 / 10 : ℝ) ≤ t := by linarith [min_le_right δ' (1 / 10 : ℝ)]
    obtain ⟨e1, e2⟩ := hrest t (by linarith [min_le_left δ' (1 / 10 : ℝ)])
    obtain ⟨-, e4⟩ := hrest 1 (by linarith)
    simp [stagePlacement, e1, e2, e4,
      smoothStep_of_ge (show (8 / 10 : ℝ) < 9 / 10 by norm_num) h9,
      smoothStep_of_ge (show (6 / 10 : ℝ) < 7 / 10 by norm_num) (by linarith : (7 / 10 : ℝ) ≤ t),
      smoothStep_of_ge (show (8 / 10 : ℝ) < 9 / 10 by norm_num) (by norm_num : (9 / 10 : ℝ) ≤ 1),
      smoothStep_of_ge (show (6 / 10 : ℝ) < 7 / 10 by norm_num) (by norm_num : (7 / 10 : ℝ) ≤ 1)]

/-- The four stages are admissible. -/
theorem isAdmissible_stage (h : Fits D C η δ r) (hw : StrictMono w)
    (hw' : ∀ i, w i ∈ Ioo (0 : ℝ) 1) (upper : Bool) :
    (stage₀ D η w).IsAdmissible D η ∧ (stage₁ D η w upper).IsAdmissible D η ∧
      (stage₂ D η w upper).IsAdmissible D η ∧ (stage₃ D η w upper).IsAdmissible D η := by
  obtain ⟨hF, hF'⟩ := finalHeight_smooth
  have hL : ContDiff ℝ ∞ laneTime := (contDiff_const.mul hF).sub contDiff_const
  have hc : ∀ a b, ContDiff ℝ ∞ fun t => smoothStep a b (laneTime t) := fun a b =>
    (contDiff_smoothStep a b).comp hL
  have hid : (∀ t : ℝ, 0 < deriv id t) := fun t => by simp
  have hF0 : finalHeight 0 = 0 := by
    simp [finalHeight, smoothStep_of_le (show (92 / 100 : ℝ) < 98 / 100 by norm_num)
      (by norm_num : (0 : ℝ) ≤ 92 / 100)]
  have hF1 : finalHeight 1 = 1 := by
    rw [finalHeight, smoothStep_of_ge (by norm_num) (by norm_num : (98 / 100 : ℝ) ≤ 1)]
    norm_num
  have hone : ∀ (a b : ℝ) {t : ℝ}, a < b → b ≤ 98 / 100 → 1 - 2 / 100 ≤ t →
      smoothStep a b (laneTime t) = 1 := fun a b t hab hb ht => by
    rw [laneTime_eq (by linarith)]
    exact smoothStep_of_ge hab (by linarith)
  have hbd : ∀ x : ℝ, x ∈ Icc (-1 : ℝ) 1 → |sideSign upper / 4 * x| ≤ 1 / 4 := fun x hx => by
    rw [abs_mul, show |sideSign upper / 4| = 1 / 4 by cases upper <;> norm_num [sideSign]]
    exact mul_le_of_le_one_right (by norm_num) (abs_le.2 hx)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact isAdmissible_stagePlacement h hw hw' (by simp [Block.IsRect]) contDiff_id hid rfl rfl
      contDiff_const (fun _ => by norm_num) contDiff_const (fun _ => by norm_num)
      ⟨1, one_pos, fun _ _ => ⟨rfl, rfl⟩⟩
  · exact isAdmissible_stagePlacement h hw hw'
      (by cases upper <;> norm_num [Block.IsRect, sideShift]) contDiff_id hid rfl rfl
      contDiff_const (fun _ => by norm_num) contDiff_const (fun _ => by norm_num)
      ⟨1, one_pos, fun _ _ => ⟨rfl, rfl⟩⟩
  · exact isAdmissible_stagePlacement h hw hw'
      (by cases upper <;> norm_num [Block.IsRect, sideShift]) hF hF' hF0 hF1
      (contDiff_const.mul (contDiff_const.sub (hc _ _)))
      (fun t => hbd _ (by have := smoothStep_mem_Icc (7 / 9) (8 / 9) (laneTime t)
                          constructor <;> linarith [this.1, this.2]))
      (hc _ _) (fun _ => smoothStep_mem_Icc _ _ _)
      ⟨2 / 100, by norm_num, fun t ht => ⟨by
        rw [hone (7 / 9) (8 / 9) (by norm_num) (by norm_num) ht,
          hone (7 / 9) (8 / 9) (by norm_num) (by norm_num) (by norm_num : (1 : ℝ) - 2 / 100 ≤ 1)],
        hone _ _ (by norm_num) (by norm_num) ht⟩⟩
  · exact isAdmissible_stagePlacement h hw hw'
      (by cases upper <;> norm_num [Block.IsRect, sideShift]) hF hF' hF0 hF1
      (contDiff_const.mul ((hc _ _).sub (hc _ _)))
      (fun t => hbd _ (by
        have h1 := smoothStep_mem_Icc (7 / 9) (8 / 9) (laneTime t)
        have h2 := smoothStep_mem_Icc (1 / 9) (2 / 9) (laneTime t)
        constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]))
      (hc _ _) (fun _ => smoothStep_mem_Icc _ _ _)
      ⟨2 / 100, by norm_num, fun t ht => ⟨by
        rw [hone (7 / 9) (8 / 9) (by norm_num) (by norm_num) ht,
          hone (1 / 9) (2 / 9) (by norm_num) (by norm_num) ht,
          hone (7 / 9) (8 / 9) (by norm_num) (by norm_num) (by norm_num : (1 : ℝ) - 2 / 100 ≤ 1),
          hone (1 / 9) (2 / 9) (by norm_num) (by norm_num) (by norm_num : (1 : ℝ) - 2 / 100 ≤ 1)],
        hone _ _ (by norm_num) (by norm_num) ht⟩⟩

/-- The points below the middle level lie in the open square. -/
theorem Fits.lowSet_mem (h : Fits D C η δ r) {R : Type u} [CommRing R] (v : Rˣ) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ lowSet D C η) : p ∈ openCube := by
  obtain ⟨T, hT⟩ := h.exists_diagram v
  set T₀ := T.ofShape _ hT
  rcases hp with (hp | ⟨j, s, hs, rfl, hz⟩) | hp
  · obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.1 hp
    have := T₀.strand_mem_openCube (Fin.castAdd N.edges i) s hs fun e he =>
      absurd he (not_isFree_loop C i e)
    simpa [T₀, Diagram.ofShape, resolvedShape, Shape.mk, Shape.strand] using this
  · have := T₀.strand_mem_openCube (Fin.natAdd N.loops j) s hs fun e he hse => by
      obtain ⟨top, a, ha, -, -, hv⟩ := T₀.free_end (Fin.natAdd N.loops j, e) he
      cases top
      · exact ha.elim
      · have e' := hv.1
        simp [T₀, Diagram.ofShape, resolvedShape, Shape.mk, Shape.strand, ← hse] at e'
        rw [e'] at hz
        norm_num [level] at hz
    simpa [T₀, Diagram.ofShape, resolvedShape, Shape.mk, Shape.strand] using this
  · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hp
    exact T₀.plaque_mem_openCube c q hq

/-- Combinations of the stages of one part keep its tracks disjoint. -/
theorem Fits.combo_injective (h : Fits D C η δ r) (hw : StrictMono w) {m m' : Block}
    (hm : m.IsRect) (hm' : m'.IsRect)
    {H H' off off' mix mix' : ℝ → ℝ} (hx : ∀ t, mix t ∈ Icc (0 : ℝ) 1)
    (hx' : ∀ t, mix' t ∈ Icc (0 : ℝ) 1) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (i k : Fin N.ends)
    (t : ℝ) (ht : t ∈ Icc (1 / 2 : ℝ) 1)
    (he : ((stagePlacement D η w m H off mix).combo (stagePlacement D η w m' H' off' mix') u).track
      i t = ((stagePlacement D η w m H off mix).combo
        (stagePlacement D η w m' H' off' mix') u).track k t) : i = k := by
  simp only [Placement.combo, stagePlacement, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk,
    Prod.mk.injEq] at he
  have hpos : ∀ a b : ℝ, 0 < a → 0 < b → 0 < (1 - u) * a + u * b := fun a b ha hb => by
    rcases hu.1.eq_or_lt with h0 | h0
    · rw [← h0]; linarith
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hu.2) ha.le) (mul_pos h0 hb)
  rcases le_total t (8 / 10) with h8 | h8
  · rw [smoothStep_of_le (by norm_num) h8] at he
    refine h.collarBase_fst_injective ht.1
      (mul_left_cancel₀ (hpos _ _ hm.2.2.1 hm'.2.2.1).ne' ?_)
    linarith [he.1]
  · by_contra hne
    wlog hik : i < k generalizing i k
    · exact this k i ⟨he.1.symm, he.2.symm⟩ (Ne.symm hne)
        (lt_of_le_of_ne (not_lt.1 hik) (Ne.symm hne))
    rw [smoothStep_of_ge (by norm_num) (by linarith : (7 / 10 : ℝ) ≤ t)] at he
    have hs := sub_pos.2 (strictMono_slot N.ends hik)
    have hv := sub_pos.2 (hw hik)
    have key : ∀ (l x : ℝ), 0 < l → x ∈ Icc (0 : ℝ) 1 →
        0 < (1 - x) * (l * (slot N.ends k - slot N.ends i)) + x * (w k - w i) := fun l x hl hx => by
      rcases hx.1.eq_or_lt with h0 | h0
      · rw [← h0]; nlinarith [mul_pos hl hs]
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hx.2) (mul_pos hl hs).le)
          (mul_pos h0 hv)
    have := hpos _ _ (key _ _ hm.2.2.2.1 (hx t)) (key _ _ hm'.2.2.2.1 (hx' t))
    nlinarith [he.2]

variable {D' : Drawing N'} {C' : Choice N'} {η' δ' : ℝ} {r' : Fin N'.vertices → ℝ}
  {w' : Fin N'.ends → ℝ}

/-- **The drawing `D` lies over the drawing `D'`**, with slots `w` and `w'` for all ends: where
they have equal second coordinate and level `D` has the larger first coordinate; of two ends one
of `D` is in front of one of `D'`, or they have their second coordinates in the order of their
slots. -/
structure IsStacked (D : Drawing N) (C : Choice N) (η : ℝ) (w : Fin N.ends → ℝ)
    (D' : Drawing N') (C' : Choice N') (η' : ℝ) (w' : Fin N'.ends → ℝ) : Prop where
  above : ∀ p ∈ lowSet D C η, ∀ p' ∈ lowSet D' C' η', p.2 = p'.2 → p'.1 < p.1
  collars : ∀ i k,
    (∀ t, 1 / 2 ≤ t → (collarBase D' η' k t).1 < (collarBase D η i t).1) ∨
    (∀ t, 1 / 2 ≤ t → (collarBase D η i t).2 < (collarBase D' η' k t).2 ∧ w i < w' k) ∨
    (∀ t, 1 / 2 ≤ t → (collarBase D' η' k t).2 < (collarBase D η i t).2 ∧ w' k < w i)
  strictMono : StrictMono w
  strictMono' : StrictMono w'
  slot_mem : ∀ i, w i ∈ Ioo (0 : ℝ) 1
  slot_mem' : ∀ k, w' k ∈ Ioo (0 : ℝ) 1
  slot_ne : ∀ i k, w i ≠ w' k

namespace IsStacked

variable (h : Fits D C η δ r) (h' : Fits D' C' η' δ' r')
  (hst : IsStacked D C η w D' C' η' w')
include h h' hst

open Placement

omit h h' in
/-- The stages `0` and `1` stay apart along straight combinations. -/
theorem apart₀₁ {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ((stage₀ D η w).combo (stage₁ D η w true) u).Apart
      ((stage₀ D' η' w').combo (stage₁ D' η' w' false) u) D C η D' C' η' := by
  refine ⟨rfl, fun p hp p' hp' hz he => ?_, fun i k t ht he => ?_⟩
  · simp [Placement.space, stage₀, stage₁, stagePlacement, Placement.combo, sideShift] at he
    have hy : p.2.1 = p'.2.1 := by linarith [he.2.1]
    have hlt := hst.above p hp p' hp' (Prod.ext hy hz)
    nlinarith [he.1, hu.1, hu.2]
  · simp only [Placement.combo, stage₀, stage₁, stagePlacement, sideShift, if_true,
      Bool.false_eq_true, if_false, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk,
      Prod.mk.injEq] at he
    obtain ⟨hx, hy⟩ := he
    have hne := hst.slot_ne i k
    rcases hst.collars i k with hc | hc | hc
    · rcases le_total t (7 / 10) with h7 | h7
      · rw [smoothStep_of_le (by norm_num) (by linarith : t ≤ 8 / 10)] at hx
        nlinarith [hc t ht.1, hu.1, hu.2]
      · rw [smoothStep_of_ge (by norm_num) h7] at hy
        exact hne (by linarith)
    all_goals
      obtain ⟨h1, h2⟩ := hc t ht.1
      rcases (smoothStep_nonneg (6 / 10) (7 / 10) t).eq_or_lt with h0 | h0
      · rw [← h0] at hy
        linarith
      · nlinarith [smoothStep_le_one (6 / 10) (7 / 10) t, mul_pos h0 (sub_pos.2 h2),
          mul_nonneg (sub_nonneg.2 (smoothStep_le_one (6 / 10) (7 / 10) t))
            (sub_pos.2 h1).le]

/-- The stages `1` and `2` stay apart along straight combinations. -/
theorem apart₁₂ {R : Type u} [CommRing R] (v : Rˣ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ((stage₁ D η w true).combo (stage₂ D η w true) u).Apart
      ((stage₁ D' η' w' false).combo (stage₂ D' η' w' false) u) D C η D' C' η' := by
  refine ⟨rfl, fun p hp p' hp' _ he => ?_, fun i k t ht he => ?_⟩
  · simp [Placement.space, stage₁, stage₂, stagePlacement, Placement.combo, sideShift] at he
    nlinarith [he.1, (h.lowSet_mem v hp).1.1.1, (h'.lowSet_mem v hp').1.1.2]
  · simp only [Placement.combo, stage₁, stage₂, stagePlacement, sideShift, sideSign, if_true,
      Bool.false_eq_true, if_false, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk,
      Prod.mk.injEq] at he
    obtain ⟨hx, hy⟩ := he
    have hb := (h.collarBase_spec i ht.1).1.1
    have hb' := (h'.collarBase_spec k ht.1).1.1
    obtain ⟨hb0, -⟩ := hb
    obtain ⟨-, hb'1⟩ := hb'
    have hk := smoothStep_mem_Icc (7 / 9) (8 / 9) (laneTime t)
    have hs := smoothStep_mem_Icc (8 / 10) (9 / 10) t
    have hp : 0 ≤ u * (1 - smoothStep (7 / 9) (8 / 9) (laneTime t)) :=
      mul_nonneg hu.1 (sub_nonneg.2 hk.2)
    rcases hs.2.eq_or_lt with h1 | h1
    · have h8 : 8 / 10 < t := by
        by_contra h8
        rw [smoothStep_of_le (by norm_num) (not_lt.1 h8)] at h1
        norm_num at h1
      rw [h1] at hx
      rw [smoothStep_of_ge (by norm_num) (by linarith : (7 / 10 : ℝ) ≤ t)] at hy
      rcases le_or_gt (laneTime t) (7 / 9) with h7 | h7
      · rw [smoothStep_of_le (by norm_num) h7] at hx
        obtain rfl : u = 0 := by linarith
        exact hst.slot_ne i k (by linarith)
      · rw [smoothStep_of_ge (by norm_num) (by linarith : (5 / 9 : ℝ) ≤ laneTime t)] at hy
        exact hst.slot_ne i k (by linarith)
    · nlinarith [mul_pos (sub_pos.2 h1) (show 0 < 1 / 2 + (collarBase D η i t).1 / 2 -
        (collarBase D' η' k t).1 / 2 by linarith), mul_nonneg hs.1 hp]

/-- The stages `2` and `3` stay apart along straight combinations. -/
theorem apart₂₃ {R : Type u} [CommRing R] (v : Rˣ) (u : ℝ) :
    ((stage₂ D η w true).combo (stage₃ D η w true) u).Apart
      ((stage₂ D' η' w' false).combo (stage₃ D' η' w' false) u) D C η D' C' η' := by
  refine ⟨rfl, fun p hp p' hp' _ he => ?_, fun i k t ht he => ?_⟩
  · simp [Placement.space, stage₂, stage₃, stagePlacement, Placement.combo, sideShift] at he
    nlinarith [he.2.1, (h.lowSet_mem v hp).1.2.1, (h'.lowSet_mem v hp').1.2.2]
  · simp only [Placement.combo, stage₂, stage₃, stagePlacement, sideShift, sideSign, if_true,
      Bool.false_eq_true, if_false, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk,
      Prod.mk.injEq] at he
    obtain ⟨hx, hy⟩ := he
    have hb := (h.collarBase_spec i ht.1).1.2
    have hb' := (h'.collarBase_spec k ht.1).1.2
    have hq := (Skein.SLnCounit.slot_mem N.ends i).1
    have hq' := (Skein.SLnCounit.slot_mem N'.ends k).2
    have hs := smoothStep_mem_Icc (6 / 10) (7 / 10) t
    rcases le_or_gt (laneTime t) (4 / 9) with h4 | h4
    · rw [smoothStep_of_le (show (4 / 9 : ℝ) < 5 / 9 by norm_num) h4] at hy
      rcases hs.2.eq_or_lt with h1 | h1
      · rw [h1] at hy
        linarith
      · nlinarith [mul_pos (sub_pos.2 h1) (show 0 < 1 / 2 + (collarBase D η i t).2 / 2 -
          (collarBase D' η' k t).2 / 2 by linarith [hb.1, hb'.2]),
          mul_nonneg hs.1 (show (0 : ℝ) ≤ 1 / 2 + slot N.ends i / 2 - slot N'.ends k / 2 by
            linarith)]
    · have h9 := lt_of_laneTime_pos (by linarith : 0 < laneTime t)
      rw [smoothStep_of_ge (show (8 / 10 : ℝ) < 9 / 10 by norm_num) (by linarith),
        smoothStep_of_ge (show (1 / 9 : ℝ) < 2 / 9 by norm_num) (by linarith)] at hx
      rw [smoothStep_of_ge (show (6 / 10 : ℝ) < 7 / 10 by norm_num) (by linarith)] at hy
      rcases le_or_gt (laneTime t) (7 / 9) with h7 | h7
      · rw [smoothStep_of_le (by norm_num) h7] at hx
        linarith
      · rw [smoothStep_of_ge (by norm_num) (by linarith : (5 / 9 : ℝ) ≤ laneTime t)] at hy
        exact hst.slot_ne i k (by linarith)

/-- **The first and the last stage have the same value.** -/
theorem presentedVal_stage {R : Type u} [CommRing R] (v : Rˣ)
    {B : Boundary (VectorCat R n v)} (hB : B.IsCentred)
    (hpts : B.pts = (stage₀ D η w).targetPts v ∪ (stage₀ D' η' w').targetPts v)
    {T T' : Diagram (∅ : Boundary (VectorCat R n v)) B}
    (hT : T.shape = pairShape v (stage₀ D η w) (stage₀ D' η' w') D C η D' C' η')
    (hT' : T'.shape = pairShape v (stage₃ D η w true) (stage₃ D' η' w' false) D C η D' C' η') :
    T.presentedVal (VectorCat.isRibbon_twist v) Boundary.isCentred_empty hB =
      T'.presentedVal (VectorCat.isRibbon_twist v) Boundary.isCentred_empty hB := by
  obtain ⟨a0, a1, a2, a3⟩ := isAdmissible_stage h hst.strictMono hst.slot_mem true
  obtain ⟨-, b1, b2, b3⟩ := isAdmissible_stage h' hst.strictMono' hst.slot_mem' false
  obtain ⟨b0, -⟩ := isAdmissible_stage h' hst.strictMono' hst.slot_mem' false
  have hlt : ∀ a b : ℝ, a < b → b ≤ 1 → smoothStep a b (laneTime 1) = 1 := fun a b hab hb => by
    rw [laneTime_eq (by norm_num)]
    exact smoothStep_of_ge hab hb
  have htop : ∀ {M : Net n} (E : Drawing M) (e : ℝ) (x : Fin M.ends → ℝ) (s : Bool) (i),
      (stage₁ E e x s).track i 1 = (stage₀ E e x).track i 1 ∧
      (stage₂ E e x s).track i 1 = (stage₁ E e x s).track i 1 ∧
      (stage₃ E e x s).track i 1 = (stage₂ E e x s).track i 1 := fun E e x s i => by
    simp (disch := norm_num) [stage₀, stage₁, stage₂, stage₃, stagePlacement, hlt,
      smoothStep_of_ge]
  have hpts1 : B.pts = (stage₁ D η w true).targetPts v ∪ (stage₁ D' η' w' false).targetPts v := by
    simp only [hpts, Placement.targetPts, (htop _ _ _ _ _).1]
  have hpts2 : B.pts = (stage₂ D η w true).targetPts v ∪ (stage₂ D' η' w' false).targetPts v := by
    simp only [hpts1, Placement.targetPts, (htop _ _ _ _ _).2.1]
  have hx1 : ∀ t : ℝ, (1 : ℝ) ∈ Icc (0 : ℝ) 1 := fun _ => by norm_num
  have hxm : ∀ t, smoothStep (4 / 9) (5 / 9) (laneTime t) ∈ Icc (0 : ℝ) 1 := fun t =>
    smoothStep_mem_Icc _ _ _
  obtain ⟨S, hS⟩ := exists_pair_diagram v h h' a1 b1
    (by simpa using apart₀₁ hst (right_mem_Icc.2 (zero_le_one' ℝ))) hpts1
  obtain ⟨S', hS'⟩ := exists_pair_diagram v h h' a2 b2
    (by simpa using apart₁₂ h h' hst v (right_mem_Icc.2 (zero_le_one' ℝ))) hpts2
  rw [presentedVal_pair_eq v h h' a0 a1 b0 b1
    (fun u hu => ⟨h.combo_injective hst.strictMono a0.isRect a1.isRect hx1 hx1 hu,
      h'.combo_injective hst.strictMono' b0.isRect b1.isRect hx1 hx1 hu, apart₀₁ hst hu⟩)
    (fun i => (htop D η w true i).1) (fun i => (htop D' η' w' false i).1) hB hpts hT hS,
    presentedVal_pair_eq v h h' a1 a2 b1 b2
    (fun u hu => ⟨h.combo_injective hst.strictMono a1.isRect a2.isRect hx1 hxm hu,
      h'.combo_injective hst.strictMono' b1.isRect b2.isRect hx1 hxm hu, apart₁₂ h h' hst v hu⟩)
    (fun i => (htop D η w true i).2.1) (fun i => (htop D' η' w' false i).2.1) hB hpts1 hS hS',
    presentedVal_pair_eq v h h' a2 a3 b2 b3
    (fun u hu => ⟨h.combo_injective hst.strictMono a2.isRect a3.isRect hxm hxm hu,
      h'.combo_injective hst.strictMono' b2.isRect b3.isRect hxm hxm hu, apart₂₃ h h' hst v u⟩)
    (fun i => (htop D η w true i).2.2) (fun i => (htop D' η' w' false i).2.2) hB hpts2 hS' hT']

end IsStacked

end Skein.SLnCounit

end
