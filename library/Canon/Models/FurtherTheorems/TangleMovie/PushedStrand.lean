/-
A strand that is pushed over another one: a motion of two strands.
-/
import Canon.Lemmas.Tangle.GraphDiagram
import Canon.Lemmas.Tangle.MoveExamples
import Canon.Models.HalfTurnCurl
import Canon.Models.FurtherTheorems.TangleMovie.Trace

/-!
# A strand pushed over another one

Two upward strands in a box of width `2` and height `1`.  The second one is vertical.  The first one
has a bulge to the right, in front of the second one, which grows with the time: before the time
`1/2` it does not reach the second strand in the diagram, and after this time it covers a part
of it.

## Main definitions

* `FurtherTheorems.TangleMovie.pushedTangle`: the two strands at a time.

## Main results

* `FurtherTheorems.TangleMovie.hasGenericProjection_pushedTangle_iff`: the tangle is in general
  position except at the time `1/2`.
* `FurtherTheorems.TangleMovie.isMotion_pushedTangle`: the tangles sweep out a cobordism.
-/

open Set
open scoped ContDiff

namespace FurtherTheorems.TangleMovie

/-- The width of the bulge at the time `t`. -/
noncomputable def reach (t : ℝ) : ℝ := 23 / 64 + Real.smoothTransition (2 * t - 1 / 2) / 32

theorem contDiff_reach : ContDiff ℝ ∞ reach :=
  contDiff_const.add ((Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)).div_const _)

theorem reach_mem (t : ℝ) : reach t ∈ Icc (23 / 64 : ℝ) (25 / 64) := by
  have h0 := Real.smoothTransition.nonneg (2 * t - 1 / 2)
  have h1 := Real.smoothTransition.le_one (2 * t - 1 / 2)
  constructor <;> rw [reach] <;> linarith

theorem reach_of_le {t : ℝ} (ht : t ≤ 1 / 4) : reach t = 23 / 64 := by
  rw [reach, Real.smoothTransition.zero_of_nonpos (by linarith)]
  norm_num

theorem reach_of_ge {t : ℝ} (ht : 3 / 4 ≤ t) : reach t = 25 / 64 := by
  rw [reach, Real.smoothTransition.one_of_one_le (by linarith)]
  norm_num

theorem reach_eq_iff {t : ℝ} : reach t = 3 / 8 ↔ t = 1 / 2 := by
  constructor
  · intro h
    have h' : Real.smoothTransition (2 * t - 1 / 2) = 1 / 2 := by
      rw [reach] at h
      linarith
    linarith [HalfTurnCurl.smoothTransition_eq_half h']
  · rintro rfl
    have h : Real.smoothTransition (2 * (1 / 2) - 1 / 2) = 1 / 2 := by
      have h1 := expNegInvGlue.pos_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
      rw [Real.smoothTransition, show (2 * (1 / 2) - 1 / 2 : ℝ) = 1 / 2 by norm_num,
        show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
      field_simp
      norm_num
    rw [reach, h]
    norm_num

/-- The bulge at the height `z`, before its growth: `1` near the height `1/2`. -/
noncomputable def bulge (z : ℝ) : ℝ := TangleB.Curve.plateau (2 * z - 1 / 2)

theorem contDiff_bulge : ContDiff ℝ ∞ bulge :=
  TangleB.Curve.plateau_contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem bulge_of_le {z : ℝ} (h : z ≤ 7 / 24) : bulge z = 0 :=
  TangleB.Curve.plateau_of_le (by linarith)

theorem bulge_of_ge {z : ℝ} (h : 17 / 24 ≤ z) : bulge z = 0 :=
  TangleB.Curve.plateau_of_ge (by linarith)

theorem bulge_of_mem {z : ℝ} (h : z ∈ Icc (1 / 3 : ℝ) (2 / 3)) : bulge z = 1 :=
  TangleB.Curve.plateau_of_mem (by linarith [h.1]) (by linarith [h.2])

theorem bulge_mem (z : ℝ) : bulge z ∈ Icc (0 : ℝ) 1 :=
  ⟨TangleB.Curve.plateau_nonneg _, TangleB.Curve.plateau_le_one _⟩

/-- The distance by which the first strand is pushed at the time `t` and the height `z`. -/
noncomputable def push (t z : ℝ) : ℝ := bulge z * (reach t - 4 * (z - 1 / 2) ^ 2)

/-- The strand is pushed at most to the parabola. -/
theorem push_nonneg_le (t z : ℝ) :
    0 ≤ push t z ∧ (push t z = 0 ∨ push t z ≤ reach t - 4 * (z - 1 / 2) ^ 2) := by
  have hr := (reach_mem t).1
  have hb := bulge_mem z
  rcases le_or_gt z (7 / 24) with h | h
  · simp [push, bulge_of_le h]
  rcases le_or_gt (17 / 24) z with h' | h'
  · simp [push, bulge_of_ge h']
  have h1 : 0 ≤ reach t - 4 * (z - 1 / 2) ^ 2 := by nlinarith
  exact ⟨mul_nonneg hb.1 h1, Or.inr (mul_le_of_le_one_left h1 hb.2)⟩

theorem push_le (t z : ℝ) : push t z ≤ 25 / 64 := by
  have hr := (reach_mem t).2
  rcases (push_nonneg_le t z).2 with h | h
  · rw [h]
    norm_num
  · nlinarith [sq_nonneg (z - 1 / 2)]

/-- The first strand reaches the second one in the diagram at the heights where the parabola
does. -/
theorem push_eq_iff {t z : ℝ} : push t z = 3 / 8 ↔ 4 * (z - 1 / 2) ^ 2 = reach t - 3 / 8 := by
  have hr := (reach_mem t).2
  have key : 4 * (z - 1 / 2) ^ 2 ≤ 1 / 64 → bulge z = 1 := fun h =>
    bulge_of_mem ⟨by nlinarith, by nlinarith⟩
  constructor
  · intro h
    have h1 : push t z ≤ reach t - 4 * (z - 1 / 2) ^ 2 := by
      refine (push_nonneg_le t z).2.resolve_left fun h0 => ?_
      rw [h0] at h
      norm_num at h
    have h2 := key (by linarith)
    rw [push, h2, one_mul] at h
    linarith
  · intro h
    rw [push, key (by linarith), one_mul]
    linarith

/-- The first coordinates of the two strands at the time `t`. -/
noncomputable def pushedX (t : ℝ) : Fin 2 → ℝ → ℝ :=
  ![fun z => 13 / 16 + push t z, fun _ => 19 / 16]

/-- The depths of the two strands: the bulge of the first one lies in front. -/
noncomputable def pushedY : Fin 2 → ℝ → ℝ := ![fun z => -(bulge z / 2), fun _ => 0]

theorem contDiff_push : ContDiff ℝ ∞ fun p : ℝ × ℝ => push p.1 p.2 :=
  (contDiff_bulge.comp contDiff_snd).mul ((contDiff_reach.comp contDiff_fst).sub
    (contDiff_const.mul ((contDiff_snd.sub contDiff_const).pow 2)))

theorem contDiff_pushedX (i : Fin 2) : ContDiff ℝ ∞ fun p : ℝ × ℝ => pushedX p.1 i p.2 := by
  fin_cases i
  · exact contDiff_const.add contDiff_push
  · exact contDiff_const

theorem contDiff_pushedY (i : Fin 2) : ContDiff ℝ ∞ (pushedY i) := by
  fin_cases i
  · exact (contDiff_bulge.div_const 2).neg
  · exact contDiff_const

theorem pushedTangle_sep (t : ℝ) (i j : Fin 2) (z : ℝ) (_ : z ∈ Icc (0 : ℝ) 1)
    (hx : pushedX t i z = pushedX t j z) (hy : pushedY i z = pushedY j z) : i = j := by
  have key : pushedX t 0 z = pushedX t 1 z → pushedY 0 z = pushedY 1 z → False := fun hx hy => by
    have h1 : 13 / 16 + push t z = 19 / 16 := hx
    have h2 : -(bulge z / 2) = 0 := hy
    rw [push, show bulge z = 0 by linarith, zero_mul] at h1
    norm_num at h1
  fin_cases i <;> fin_cases j
  · rfl
  · exact (key hx hy).elim
  · exact (key hx.symm hy.symm).elim
  · rfl

theorem pushedTangle_box (t : ℝ) (i : Fin 2) (z : ℝ) (_ : z ∈ Icc (0 : ℝ) 1) :
    0 < pushedX t i z ∧ pushedX t i z < 2 ∧ -1 < pushedY i z ∧ pushedY i z < 1 := by
  have h0 := (push_nonneg_le t z).1
  have h1 := push_le t z
  have h2 := bulge_mem z
  fin_cases i
  · show 0 < 13 / 16 + push t z ∧ 13 / 16 + push t z < 2 ∧ -1 < -(bulge z / 2) ∧
      -(bulge z / 2) < 1
    exact ⟨by linarith, by linarith, by linarith [h2.2], by linarith [h2.1]⟩
  · show (0 : ℝ) < 19 / 16 ∧ (19 / 16 : ℝ) < 2 ∧ (-1 : ℝ) < 0 ∧ (0 : ℝ) < 1
    norm_num

theorem pushedY_ends (i : Fin 2) : pushedY i 0 = 0 ∧ pushedY i 1 = 0 := by
  fin_cases i
  · show -(bulge 0 / 2) = 0 ∧ -(bulge 1 / 2) = 0
    rw [bulge_of_le (by norm_num), bulge_of_ge (by norm_num)]
    norm_num
  · exact ⟨rfl, rfl⟩

theorem contDiff_pushedX_right (t : ℝ) (i : Fin 2) : ContDiff ℝ ∞ (pushedX t i) :=
  ContDiff.comp (g := fun p : ℝ × ℝ => pushedX p.1 i p.2) (f := fun z : ℝ => (t, z))
    (contDiff_pushedX i) (contDiff_const.prodMk contDiff_id)

/-- The two strands at the time `t`. -/
noncomputable def pushedTangle (t : ℝ) : TangleB 2 0 :=
  TangleB.ofGraphs 2 two_pos (pushedX t) pushedY (contDiff_pushedX_right t) contDiff_pushedY
    (pushedTangle_sep t) (pushedTangle_box t) pushedY_ends

theorem isGraphOf_pushedTangle (t : ℝ) : (pushedTangle t).IsGraphOf (pushedX t) pushedY :=
  TangleB.isGraphOf_ofGraphs _ _ _ _ _ _ _ _ _

/-- Off the heights between `7/24` and `17/24` the strands are vertical, in the plane `y = 0`. -/
theorem pushedTangle_arc_of_notMem (t : ℝ) (i : Fin 2) {z : ℝ} (h : z ≤ 7 / 24 ∨ 17 / 24 ≤ z) :
    (pushedTangle t).arc i z = (![13 / 16, 19 / 16] i, 0, z) := by
  have hb : bulge z = 0 := h.elim bulge_of_le bulge_of_ge
  rw [isGraphOf_pushedTangle t i z]
  fin_cases i
  · show ((13 / 16 + push t z, -(bulge z / 2), z) : ℝ × ℝ × ℝ) = (13 / 16, 0, z)
    rw [push, hb]
    norm_num
  · rfl

theorem hasStraightEnds_pushedTangle (t : ℝ) : HasStraightEnds (pushedTangle t) := by
  refine ⟨1 / 4, by norm_num, fun i s => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [pushedTangle_arc_of_notMem t i (z := s) (Or.inl (by linarith)),
      pushedTangle_arc_of_notMem t i (z := 0) (Or.inl (by norm_num))]
    simp [inward]
  · rw [pushedTangle_arc_of_notMem t i (z := s) (Or.inr (by linarith)),
      pushedTangle_arc_of_notMem t i (z := 1) (Or.inr (by norm_num))]
    simp [inward]

/-- The crossings of the diagram at the time `t`. -/
theorem mem_crossings_pushedTangle {t : ℝ} {c : ℝ × ℝ} : c ∈ (pushedTangle t).crossings ↔
    c.1 = 19 / 16 ∧ 4 * (c.2 - 1 / 2) ^ 2 = reach t - 3 / 8 := by
  have hr := (reach_mem t).2
  rw [(isGraphOf_pushedTangle t).mem_crossings, ← push_eq_iff]
  constructor
  · rintro ⟨i, j, hij, -, hi, hj⟩
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact ⟨hj.symm, by
        linarith [show 13 / 16 + push t c.2 = c.1 from hi, show 19 / 16 = c.1 from hj]⟩
    · exact ⟨hi.symm, by
        linarith [show 13 / 16 + push t c.2 = c.1 from hj, show 19 / 16 = c.1 from hi]⟩
    · exact (hij rfl).elim
  · rintro ⟨h1, h2⟩
    have h3 := push_eq_iff.1 h2
    refine ⟨0, 1, zero_ne_one, ⟨by nlinarith, by nlinarith⟩, ?_, h1.symm⟩
    show 13 / 16 + push t c.2 = c.1
    linarith

/-- The velocity of the first strand near the middle. -/
theorem deriv_pushedX_zero (t : ℝ) {z : ℝ} (hz : z ∈ Ioo (1 / 3 : ℝ) (2 / 3)) :
    deriv (pushedX t 0) z = -(8 * (z - 1 / 2)) := by
  have h : pushedX t 0 =ᶠ[nhds z] fun z => 13 / 16 + (reach t - 4 * (z - 1 / 2) ^ 2) := by
    filter_upwards [Ioo_mem_nhds hz.1 hz.2] with y hy
    show 13 / 16 + push t y = _
    rw [push, bulge_of_mem (Ioo_subset_Icc_self hy), one_mul]
  rw [h.deriv_eq]
  have h1 : HasDerivAt (fun z => 13 / 16 + (reach t - 4 * (z - 1 / 2) ^ 2))
      (-(4 * (2 * (z - 1 / 2) ^ 1 * 1))) z :=
    (((((hasDerivAt_id z).sub_const (1 / 2)).pow 2).const_mul 4).const_sub (reach t)).const_add _
  rw [h1.deriv]
  ring

/-- The two strands are in general position except at the time `1/2`. -/
theorem hasGenericProjection_pushedTangle_iff {t : ℝ} :
    (pushedTangle t).HasGenericProjection ↔ t ≠ 1 / 2 := by
  have hr := (reach_mem t).2
  have hg := isGraphOf_pushedTangle t
  constructor
  · rintro h rfl
    have h1 : push (1 / 2) (1 / 2) = 3 / 8 := push_eq_iff.2 (by rw [reach_eq_iff.2 rfl]; norm_num)
    have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
    refine h.2.1 _ (hg.mem_jets.2 ⟨0, 1 / 2, hm, rfl⟩) _ (hg.mem_jets.2 ⟨1, 1 / 2, hm, rfl⟩)
      ?_ ?_ ?_
    · intro he
      have h2 : -(bulge (1 / 2) / 2) = 0 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) he
      rw [bulge_of_mem (by constructor <;> norm_num)] at h2
      norm_num at h2
    · refine Prod.ext ?_ rfl
      show 13 / 16 + push (1 / 2) (1 / 2) = 19 / 16
      rw [h1]
      norm_num
    · have h2 : deriv (pushedX (1 / 2) 1) (1 / 2) = 0 := deriv_const _ _
      show deriv (pushedX (1 / 2) 0) (1 / 2) * 1 - 1 * deriv (pushedX (1 / 2) 1) (1 / 2) = 0
      rw [h2, deriv_pushedX_zero _ (by constructor <;> norm_num)]
      norm_num
  · intro ht
    have key : ∀ z : ℝ, pushedX t 0 z = pushedX t 1 z →
        deriv (pushedX t 0) z ≠ deriv (pushedX t 1) z := by
      intro z hz hd
      have h1 := push_eq_iff.1 (by linarith [show 13 / 16 + push t z = 19 / 16 from hz] :
        push t z = 3 / 8)
      have h2 : deriv (pushedX t 1) z = 0 := deriv_const _ _
      rw [h2, deriv_pushedX_zero _ ⟨by nlinarith, by nlinarith⟩] at hd
      have h3 : z - 1 / 2 = 0 := by linarith
      rw [h3] at h1
      exact ht (reach_eq_iff.1 (by linarith))
    have h3 : ∀ i j k : Fin 2, i = j ∨ j = k ∨ i = k := by decide
    refine hg.hasGenericProjection (fun i j hij z _ hz => ?_) fun i j k _ _ _ _ => h3 i j k
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact key z hz
    · exact (key z hz.symm).symm
    · exact (hij rfl).elim

/-- The tangles with the pushed strand sweep out a cobordism. -/
theorem isMotion_pushedTangle :
    IsMotion (pushedTangle 0) (pushedTangle 1) pushedTangle (1 / 4) := by
  have h : ∀ {t t' : ℝ}, reach t = reach t' → pushedTangle t = pushedTangle t' := by
    intro t t' h
    have hx : pushedX t = pushedX t' := by
      unfold pushedX push
      rw [h]
    unfold pushedTangle
    simp only [hx]
  refine ⟨by norm_num, ⟨fun _ => rfl, fun _ => rfl, fun i => ?_, fun j => j.elim0⟩,
    hasStraightEnds_pushedTangle 0, fun t ht => h ?_, fun t ht => h ?_, fun t i s hs => ?_⟩
  · exact (contDiff_pushedX i).prodMk (((contDiff_pushedY i).comp contDiff_snd).prodMk contDiff_snd)
  · rw [reach_of_le ht.le, reach_of_le (by norm_num)]
  · rw [reach_of_ge (by linarith), reach_of_ge (by norm_num)]
  · have hs' : s ≤ 7 / 24 ∨ 17 / 24 ≤ s := hs.imp (fun h => by linarith) fun h => by linarith
    rw [pushedTangle_arc_of_notMem t i hs', pushedTangle_arc_of_notMem 0 i hs']

end FurtherTheorems.TangleMovie
