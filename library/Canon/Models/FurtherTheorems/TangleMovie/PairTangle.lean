/-
Two strands in a plane that change places under a half-turn.
-/
import Canon.Models.FurtherTheorems.TangleMovie.BandSurface
import Canon.Models.FurtherTheorems.TangleMovie.Strand
import Canon.Models.FurtherTheorems.TangleMovie.TallStrand

/-!
# Pairs of strands

An arc in the plane `y = 0` and its image under the half-turn about the centre of the box form the
tangle `pairTangle`, if they are disjoint.  The examples are two vertical strands of opposite
directions, and two arches, one above the other.

## Main results

* `FurtherTheorems.TangleMovie.isHalf_through`, `isHalf_turn`: the two examples.
* `FurtherTheorems.TangleMovie.isLevel_through`, `isLevel_turn`: they are levels of the saddle.
-/

open Set
open scoped ContDiff

namespace FurtherTheorems.TangleMovie

/-- The curve `(x, z)` is an arc of the square of side `2` that starts upwards at the point
`(1/2, 0)`, ends at `(1/2, 2)` or `(3/2, 0)`, and does not meet its image under the half-turn about
the centre. -/
structure IsHalf (x z : ℝ → ℝ) : Prop where
  contDiff_fst : ContDiff ℝ ∞ x
  contDiff_snd : ContDiff ℝ ∞ z
  regular : ∀ s, deriv x s = 0 → deriv z s ≠ 0
  injective : ∀ s t, x s = x t → z s = z t → s = t
  disjoint : ∀ s t, x s + x t = 2 → z s + z t ≠ 2
  mem_Ioo : ∀ s ∈ Ioo (0 : ℝ) 1, x s ∈ Ioo (0 : ℝ) 2 ∧ z s ∈ Ioo (0 : ℝ) 2
  start : ∀ s ≤ 1 / 4, x s = 1 / 2 ∧ z s = s
  stop : (∀ s ≥ 3 / 4, x s = 1 / 2 ∧ z s = 1 + s) ∨ ∀ s ≥ 3 / 4, x s = 3 / 2 ∧ z s = 1 - s

/-- The identity and the half-turn. -/
def halfTurn : Fin 2 → ℝ := ![1, -1]

/-- The curve `(x, z)` or its image under the half-turn about the centre. -/
def pairArc (x z : ℝ → ℝ) (i : Fin 2) (s : ℝ) : ℝ × ℝ × ℝ :=
  (1 + halfTurn i * (x s - 1), 0, 1 + halfTurn i * (z s - 1))

variable {x z : ℝ → ℝ} (h : IsHalf x z)

include h

theorem hasDerivAt_pairArc (i : Fin 2) (s : ℝ) :
    HasDerivAt (pairArc x z i) (halfTurn i * deriv x s, 0, halfTurn i * deriv z s) s := by
  have hx := (h.contDiff_fst.differentiable (by simp) s).hasDerivAt
  have hz := (h.contDiff_snd.differentiable (by simp) s).hasDerivAt
  exact (((hx.sub_const 1).const_mul _).const_add 1).prodMk ((hasDerivAt_const s 0).prodMk
    (((hz.sub_const 1).const_mul _).const_add 1))

/-- The tangle of an arc and its image under the half-turn, in the box of width `2` and height
`2`. -/
noncomputable def pairTangle : TangleB 2 0 :=
  TangleB.ofStrands 2 2 two_pos two_pos (pairArc x z)
    (fun i => (contDiff_const.add (contDiff_const.mul (h.contDiff_fst.sub contDiff_const))).prodMk
      (contDiff_const.prodMk (contDiff_const.add (contDiff_const.mul
        (h.contDiff_snd.sub contDiff_const)))))
    (fun i s _ h0 => by
      rw [(hasDerivAt_pairArc h i s).deriv] at h0
      have hi : halfTurn i ≠ 0 := by fin_cases i <;> norm_num [halfTurn]
      refine h.regular s ((mul_eq_zero.1 (congrArg Prod.fst h0)).resolve_left hi)
        ((mul_eq_zero.1 (congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h0)).resolve_left hi))
    (fun i j s _ t _ hst => by
      have h1 : 1 + halfTurn i * (x s - 1) = 1 + halfTurn j * (x t - 1) := congrArg Prod.fst hst
      have h2 : 1 + halfTurn i * (z s - 1) = 1 + halfTurn j * (z t - 1) :=
        congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hst
      fin_cases i <;> fin_cases j <;> simp [halfTurn] at h1 h2 ⊢
      · exact h.injective s t h1 h2
      · exact h.disjoint s t (by linarith) (by linarith)
      · exact h.disjoint s t (by linarith) (by linarith)
      · exact h.injective s t h1 h2)
    (fun i s hs => by
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h.mem_Ioo s hs
      fin_cases i <;> refine ⟨?_, ?_, by norm_num [pairArc], by norm_num [pairArc], ?_, ?_⟩ <;>
        simp [pairArc, halfTurn] <;> linarith)
    (fun i => by
      obtain ⟨h1, h2⟩ := h.start 0 (by norm_num)
      fin_cases i <;> norm_num [pairArc, halfTurn, h1, h2, TangleB.endLines])
    (fun i => by
      rcases h.stop with h' | h' <;> obtain ⟨h1, h2⟩ := h' 1 (by norm_num) <;>
        fin_cases i <;> norm_num [pairArc, halfTurn, h1, h2, TangleB.endLines])

theorem pairTangle_flat (i : Fin 2 ⊕ Fin 0) (s : ℝ) : ((pairTangle h).curve i s).2.1 = 0 := by
  rcases i with i | i
  · rfl
  · exact i.elim0

theorem hasStraightEnds_pairTangle : HasStraightEnds (pairTangle h) := by
  refine ⟨1 / 4, by norm_num, fun i s => ⟨fun hs => ?_, fun hs => ?_⟩⟩
  · obtain ⟨h1, h2⟩ := h.start s hs.le
    obtain ⟨h3, h4⟩ := h.start 0 (by norm_num)
    show pairArc x z i s = pairArc x z i 0 + s • inward (pairArc x z i 0)
    fin_cases i <;> norm_num [pairArc, halfTurn, h1, h2, h3, h4, inward]
    ring
  · show pairArc x z i s = pairArc x z i 1 + (1 - s) • inward (pairArc x z i 1)
    rcases h.stop with h' | h' <;> obtain ⟨h1, h2⟩ := h' s (by linarith) <;>
      obtain ⟨h3, h4⟩ := h' 1 (by norm_num) <;>
      fin_cases i <;> norm_num [pairArc, halfTurn, h1, h2, h3, h4, inward] <;> ring

theorem mem_longCarrier_pairTangle {p : ℝ × ℝ × ℝ} :
    p ∈ longCarrier (pairTangle h) ↔ ∃ i s, pairArc x z i s = p := by
  rw [longCarrier, mem_iUnion]
  constructor
  · rintro ⟨i | i, s, rfl⟩
    · exact ⟨i, s, rfl⟩
    · exact i.elim0
  · rintro ⟨i, s, rfl⟩
    exact ⟨Sum.inl i, s, rfl⟩

omit h in
/-- The saddle is symmetric under the half-turn. -/
theorem bandFun_pairArc (i : Fin 2) (s t : ℝ) :
    bandFun ((pairArc x z i s).1, (pairArc x z i s).2.2, t) = bandFun (x s, z s, t) := by
  fin_cases i <;> simp [pairArc, halfTurn, bandFun, bandSq]
  ring_nf

/-- A pair of strands is a level of the saddle if one of the strands lies on it, with the right
direction, and every point of the level lies on one of the strands. -/
theorem isLevel_pairTangle {t : ℝ} (h0 : ∀ s, bandFun (x s, z s, t) = 0)
    (h1 : ∀ x' z', bandFun (x', z', t) = 0 → ∃ i s, pairArc x z i s = (x', 0, z'))
    (h2 : ∀ s, (x s - 1) * deriv z s < 0 ∨ 5 / 8 ≤ t ∧ deriv z s = 0 ∧ (z s - 1) ^ 2 = 1 / 4 ∧
      0 < (1 - z s) * deriv x s) :
    IsLevel 2 2 (flatSurface bandFun) (flatCoframe bandFun) (pairTangle h) t := by
  refine ⟨rfl, rfl, hasStraightEnds_pairTangle h, fun p => ?_, fun i s => ?_⟩
  · rw [mem_longCarrier_pairTangle]
    constructor
    · rintro ⟨hy, hp⟩
      obtain ⟨i, s, his⟩ := h1 _ _ hp
      exact ⟨i, s, his.trans (Prod.ext rfl (Prod.ext hy.symm rfl))⟩
    · rintro ⟨i, s, rfl⟩
      exact ⟨rfl, (bandFun_pairArc i s t).trans (h0 s)⟩
  · rcases i with i | i
    · have hd := hasDerivAt_pairArc h i s
      rw [show deriv ((pairTangle h).curve (Sum.inl i)) s = _ from hd.deriv]
      refine wedge_bandFun_pos (c := pairArc x z i) hd
        (fun s => (bandFun_pairArc i s t).trans (h0 s)) ?_
      have hi : halfTurn i * halfTurn i = 1 := by fin_cases i <;> norm_num [halfTurn]
      rcases h2 s with h3 | ⟨ht, h3, h4, h5⟩
      · refine Or.inl (lt_of_eq_of_lt ?_ h3)
        show (1 + halfTurn i * (x s - 1) - 1) * (halfTurn i * deriv z s) = _
        linear_combination (x s - 1) * deriv z s * hi
      · refine Or.inr ⟨ht, ?_, ?_, h5.trans_eq ?_⟩
        · show halfTurn i * deriv z s = 0
          rw [h3, mul_zero]
        · show (1 + halfTurn i * (z s - 1) - 1) ^ 2 = 1 / 4
          linear_combination (z s - 1) ^ 2 * hi + h4
        · show _ = (1 - (1 + halfTurn i * (z s - 1))) * (halfTurn i * deriv x s)
          linear_combination -(1 - z s) * deriv x s * hi
    · exact i.elim0

omit h

section Through

/-- A vertical strand. -/
theorem isHalf_through : IsHalf (fun _ => 1 / 2) tallHeight where
  contDiff_fst := contDiff_const
  contDiff_snd := contDiff_tallHeight
  regular s _ := (deriv_tallHeight_pos s).ne'
  injective _ _ _ h := strictMono_tallHeight.injective h
  disjoint _ _ h := by norm_num at h
  mem_Ioo s hs := by
    have h0 := strictMono_tallHeight hs.1
    have h1 := strictMono_tallHeight hs.2
    rw [tallHeight_of_le (by norm_num)] at h0
    rw [tallHeight_of_ge (s := 1) (by norm_num)] at h1
    exact ⟨by norm_num, h0, by linarith⟩
  start s hs := ⟨rfl, tallHeight_of_le (by linarith)⟩
  stop := Or.inl fun s hs => ⟨rfl, (tallHeight_of_ge (by linarith)).trans (add_comm _ _)⟩

theorem exists_tallHeight_eq (z : ℝ) : ∃ s, tallHeight s = z := by
  have h0 := Real.smoothTransition.le_one (3 * (z - 1) - 1)
  have h1 := Real.smoothTransition.nonneg (3 * z - 1)
  obtain ⟨s, -, hs⟩ := intermediate_value_Icc (show z - 1 ≤ z by linarith)
    contDiff_tallHeight.continuous.continuousOn
    (show z ∈ Icc (tallHeight (z - 1)) (tallHeight z) by
      unfold tallHeight
      exact ⟨by linarith, by linarith⟩)
  exact ⟨s, hs⟩

/-- Two vertical strands of opposite directions, in a box of width `2` and height `2`. -/
noncomputable abbrev throughTangle : TangleB 2 0 := pairTangle isHalf_through

/-- Up to the time `1/4` the saddle shows two vertical strands. -/
theorem isLevel_through {t : ℝ} (ht : t ≤ 1 / 4) :
    IsLevel 2 2 (flatSurface bandFun) (flatCoframe bandFun) throughTangle t := by
  refine isLevel_pairTangle _ (fun s => ?_) (fun x' z' h => ?_) fun s => Or.inl ?_
  · norm_num [bandFun, bandSq_of_le _ ht]
  · have h1 : (x' - 1) ^ 2 = (1 / 2) ^ 2 := by
      rw [bandFun, bandSq_of_le _ ht] at h
      linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h1 | h1
    · obtain ⟨s, hs⟩ := exists_tallHeight_eq (2 - z')
      refine ⟨1, s, Prod.ext ?_ (Prod.ext rfl ?_)⟩
      · norm_num [pairArc, halfTurn]
        linarith
      · norm_num [pairArc, halfTurn, hs]
        ring
    · obtain ⟨s, hs⟩ := exists_tallHeight_eq z'
      refine ⟨0, s, Prod.ext ?_ (Prod.ext rfl ?_)⟩
      · norm_num [pairArc, halfTurn]
        linarith
      · norm_num [pairArc, halfTurn, hs]
  · have := deriv_tallHeight_pos s
    norm_num
    linarith

end Through

section Turn

/-- An arch. -/
theorem isHalf_turn :
    IsHalf (fun s => 1 + archX (s - 1 / 2)) (fun s => 1 / 2 - archDrop (s - 1 / 2)) where
  contDiff_fst := contDiff_const.add (contDiff_archX.comp (contDiff_id.sub contDiff_const))
  contDiff_snd := contDiff_const.sub (contDiff_archDrop.comp (contDiff_id.sub contDiff_const))
  regular s hs := by
    rw [deriv_const_add, deriv_comp_sub_const] at hs
    rw [deriv_const_sub, deriv_comp_sub_const]
    rcases lt_trichotomy (s - 1 / 2) 0 with h | h | h
    · have := deriv_archDrop_neg h
      linarith
    · rw [h] at hs
      exact absurd hs deriv_archX_zero_pos.ne'
    · have := deriv_archDrop_pos h
      linarith
  injective s t hx hz := by
    have h1 : |s - 1 / 2| = |t - 1 / 2| := abs_eq_abs_of_archDrop_eq (by linarith)
    rcases abs_eq_abs.1 h1 with h | h
    · linarith
    · rw [h, archX_neg] at hx
      have h2 : archX (t - 1 / 2) = 0 := by linarith
      have h3 : t - 1 / 2 = 0 := by
        rcases lt_trichotomy (t - 1 / 2) 0 with h' | h' | h'
        · have := archX_pos (neg_pos.2 h')
          rw [archX_neg] at this
          linarith
        · exact h'
        · exact absurd h2 (archX_pos h').ne'
      linarith
  disjoint s t _ hz := by
    have h1 := archDrop_nonneg (s - 1 / 2)
    have h2 := archDrop_nonneg (t - 1 / 2)
    linarith
  mem_Ioo s hs := by
    have h1 : |s - 1 / 2| < 1 / 2 := abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h2 := archDrop_lt h1
    have h3 := archDrop_nonneg (s - 1 / 2)
    have h4 : |archX (s - 1 / 2)| < 1 := by
      rw [← sq_lt_one_iff_abs_lt_one, archX_sq]
      exact (archSq_le _).trans_lt (by norm_num)
    rw [abs_lt] at h4
    exact ⟨⟨by linarith [h4.1], by linarith [h4.2]⟩, by linarith, by linarith⟩
  start s hs := by
    rw [archX_of_le_neg (by linarith), archDrop_of_ge (by nlinarith), abs_of_neg (by linarith)]
    constructor <;> ring
  stop := Or.inr fun s hs => by
    rw [archX_of_ge (by linarith), archDrop_of_ge (by nlinarith), abs_of_pos (by linarith)]
    constructor <;> ring

/-- Two arches, one above the other, in a box of width `2` and height `2`. -/
noncomputable abbrev turnTangle : TangleB 2 0 := pairTangle isHalf_turn

/-- After the time `5/8` the saddle shows two arches. -/
theorem isLevel_turn {t : ℝ} (ht : 5 / 8 ≤ t) :
    IsLevel 2 2 (flatSurface bandFun) (flatCoframe bandFun) turnTangle t := by
  refine isLevel_pairTangle _ (fun s => ?_) (fun x' z' h => ?_) fun s => ?_
  · rw [bandFun, bandSq_of_ge _ ht, add_sub_cancel_left, archX_sq, sub_eq_zero]
    congr 1
    ring
  · have key : ∀ x' z', (x' - 1) ^ 2 = archSq ((z' - 1) ^ 2 - 1 / 4) → z' ≤ 1 →
        ∃ s, 1 + archX (s - 1 / 2) = x' ∧ 1 / 2 - archDrop (s - 1 / 2) = z' := by
      intro x' z' h hz
      have h1 : 0 ≤ (z' - 1) ^ 2 - 1 / 4 := by
        by_contra hcon
        rw [archSq_of_le (by linarith)] at h
        nlinarith [sq_nonneg (x' - 1)]
      have h2 : z' ≤ 1 / 2 := by nlinarith
      obtain ⟨θ, hθ⟩ := exists_archDrop_eq (show 0 ≤ 1 / 2 - z' by linarith)
      have h3 : archX θ ^ 2 = (x' - 1) ^ 2 := by
        rw [archX_sq, h, hθ]
        congr 1
        ring
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h3 with h3 | h3
      · refine ⟨θ + 1 / 2, ?_, ?_⟩ <;> rw [add_sub_cancel_right] <;> linarith
      · refine ⟨-θ + 1 / 2, ?_, ?_⟩ <;> rw [add_sub_cancel_right]
        · rw [archX_neg]
          linarith
        · rw [archDrop_neg]
          linarith
    rw [bandFun, bandSq_of_ge _ ht, sub_eq_zero] at h
    rcases le_total z' 1 with hz | hz
    · obtain ⟨s, h1, h2⟩ := key x' z' h.symm hz
      exact ⟨0, s, by simp [pairArc, halfTurn, ← h1, ← h2]⟩
    · obtain ⟨s, h1, h2⟩ := key (2 - x') (2 - z') (by
        rw [show (2 - z' - 1) ^ 2 = (z' - 1) ^ 2 by ring, h]
        ring) (by linarith)
      refine ⟨1, s, Prod.ext ?_ (Prod.ext rfl ?_)⟩
      · norm_num [pairArc, halfTurn]
        linarith
      · norm_num [pairArc, halfTurn]
        linarith
  · rw [deriv_const_add, deriv_comp_sub_const, deriv_const_sub, deriv_comp_sub_const,
      add_sub_cancel_left]
    rcases lt_trichotomy (s - 1 / 2) 0 with h | h | h
    · have h1 := deriv_archDrop_neg h
      have h2 := archX_pos (neg_pos.2 h)
      rw [archX_neg] at h2
      left
      nlinarith
    · have h1 : deriv archDrop 0 = 0 := IsLocalMin.deriv_eq_zero
        (Filter.Eventually.of_forall fun θ => by rw [archDrop_zero]; exact archDrop_nonneg θ)
      have h2 := deriv_archX_zero_pos
      rw [h, h1, archDrop_zero]
      exact Or.inr ⟨ht, neg_zero, by norm_num, by linarith⟩
    · have h1 := deriv_archDrop_pos h
      have h2 := archX_pos h
      left
      nlinarith

end Turn

end FurtherTheorems.TangleMovie
