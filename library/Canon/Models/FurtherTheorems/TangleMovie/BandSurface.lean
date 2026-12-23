/-
A saddle that turns two vertical strands into two arches.
-/
import Canon.Models.FurtherTheorems.TangleMovie.ArchCurve
import Canon.Models.FurtherTheorems.TangleMovie.FlatSurface

/-!
# A saddle between two strands

The surface `(x - 1) ^ 2 = bandSq z t` of the product of the plane `y = 0` with the time.  Up to the
time `1/4` its levels are the two vertical lines at the distance `1/2` from the line `x = 1`; after
the time `5/8` they are two arches, one above the other.  The level changes its shape at the time
`1/2`.

## Main results

* `FurtherTheorems.TangleMovie.fderiv_bandFun_ne_zero`: the surface is regular.
* `FurtherTheorems.TangleMovie.wedge_bandFun_pos`: its orientation along the level curves.
-/

open Set Filter
open scoped ContDiff Topology

namespace FurtherTheorems.TangleMovie

/-- The square of the distance from the line `x = 1` of the points of the saddle with the height `z`
at the time `t`. -/
noncomputable def bandSq (z t : ℝ) : ℝ :=
  1 / 4 - Knot.saddleTime t * (1 / 4 - archSq ((z - 1) ^ 2 - 1 / 4))

section Profile

theorem bandSq_of_le (z : ℝ) {t : ℝ} (h : t ≤ 1 / 4) : bandSq z t = 1 / 4 := by
  rw [bandSq, Knot.saddleTime_of_le h]
  ring

theorem bandSq_of_ge (z : ℝ) {t : ℝ} (h : 5 / 8 ≤ t) :
    bandSq z t = archSq ((z - 1) ^ 2 - 1 / 4) := by
  rw [bandSq, Knot.saddleTime_of_ge h]
  ring

/-- Far from the centre the saddle does not depend on the time. -/
theorem bandSq_of_le_sq {z : ℝ} (h : 1 / 2 ≤ (z - 1) ^ 2) (t : ℝ) : bandSq z t = 1 / 4 := by
  rw [bandSq, archSq_of_ge (by linarith)]
  ring

/-- Near the centre the saddle is given by a polynomial in `z`. -/
theorem bandSq_of_sq_le {z : ℝ} (h : (z - 1) ^ 2 ≤ 3 / 8) (t : ℝ) :
    bandSq z t = 1 / 4 - Knot.saddleTime t * (4 - (z - 1) ^ 2) / 15 := by
  rw [bandSq, archSq_of_le (by linarith)]
  ring

theorem bandSq_le (z t : ℝ) : bandSq z t ≤ 1 / 4 := by
  have h0 := Knot.saddleTime_nonneg t
  have h1 := archSq_le ((z - 1) ^ 2 - 1 / 4)
  unfold bandSq
  nlinarith

/-- Above and below the tops of the arches the saddle is never cut. -/
theorem bandSq_pos_of_lt {z : ℝ} (h : 1 / 4 < (z - 1) ^ 2) (t : ℝ) : 0 < bandSq z t := by
  have h0 := Knot.saddleTime_nonneg t
  have h1 := Knot.saddleTime_le_one t
  have h2 : 0 < archSq ((z - 1) ^ 2 - 1 / 4) := archSq_pos (by linarith)
  have h3 := archSq_le ((z - 1) ^ 2 - 1 / 4)
  unfold bandSq
  nlinarith

/-- Before the time `1/2` the saddle is not cut. -/
theorem bandSq_pos {t : ℝ} (ht : t < 1 / 2) (z : ℝ) : 0 < bandSq z t := by
  rcases lt_or_ge (1 / 4) ((z - 1) ^ 2) with h | h
  · exact bandSq_pos_of_lt h t
  · have h0 := Knot.saddleTime_nonneg t
    have h1 := Knot.saddleTime_lt ht
    rw [bandSq_of_sq_le (by linarith)]
    nlinarith [sq_nonneg (z - 1)]

/-- After the time `1/2` the saddle is cut between two heights. -/
theorem bandSq_sign {t : ℝ} (ht : 1 / 2 < t) (z : ℝ) :
    (bandSq z t < 0 ↔ (z - 1) ^ 2 < 4 * Knot.saddleZeroSq t) ∧
      (bandSq z t = 0 ↔ (z - 1) ^ 2 = 4 * Knot.saddleZeroSq t) := by
  have h0 := Knot.saddleTime_gt ht
  have h1 := Knot.saddleZeroSq_le ht
  rcases lt_or_ge (1 / 4) ((z - 1) ^ 2) with h | h
  · have h2 := bandSq_pos_of_lt h t
    exact ⟨⟨fun h => by linarith, fun h => by linarith⟩, fun h => by linarith, fun h => by linarith⟩
  · have h2 : bandSq z t =
        Knot.saddleTime t / 15 * ((z - 1) ^ 2 - 4 * Knot.saddleZeroSq t) := by
      rw [bandSq_of_sq_le (by linarith), Knot.saddleZeroSq]
      field_simp
      ring
    have h3 : 0 < Knot.saddleTime t / 15 := by linarith
    rw [h2, mul_eq_zero, sub_eq_zero, or_iff_right h3.ne']
    exact ⟨⟨fun h => by nlinarith, fun h => mul_neg_of_pos_of_neg h3 (by linarith)⟩, Iff.rfl⟩

theorem contDiff_bandSq : ContDiff ℝ ∞ fun q : ℝ × ℝ => bandSq q.1 q.2 := by
  have h1 := Knot.contDiff_saddleTime
  have h2 := contDiff_archSq
  unfold bandSq
  fun_prop

end Profile

/-- The equation of the saddle. -/
noncomputable def bandFun (P : ℝ × ℝ × ℝ) : ℝ := bandSq P.2.1 P.2.2 - (P.1 - 1) ^ 2

theorem contDiff_bandFun : ContDiff ℝ ∞ bandFun :=
  (contDiff_bandSq.comp contDiff_snd).sub ((contDiff_fst.sub contDiff_const).pow 2)

theorem gradient3_bandFun_fst (P : ℝ × ℝ × ℝ) :
    (gradient3 bandFun P).1 = -(2 * (P.1 - 1)) := by
  have hg := ((contDiff_bandSq.differentiable (by simp)) P.2).hasFDerivAt
  have h1 : HasFDerivAt (fun P : ℝ × ℝ × ℝ => bandSq P.2.1 P.2.2)
      ((fderiv ℝ (fun q : ℝ × ℝ => bandSq q.1 q.2) P.2).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) P :=
    HasFDerivAt.comp (f := fun P : ℝ × ℝ × ℝ => P.2) P hg hasFDerivAt_snd
  have h2 : HasFDerivAt bandFun _ P := h1.sub ((hasFDerivAt_fst.sub_const 1).pow 2)
  have h0 : fderiv ℝ (fun q : ℝ × ℝ => bandSq q.1 q.2) P.2 (0, 0) = 0 := map_zero _
  rw [gradient3, h2.fderiv]
  simp [h0]

theorem gradient3_bandFun {P : ℝ × ℝ × ℝ} (h : (P.2.1 - 1) ^ 2 < 3 / 8) : gradient3 bandFun P =
    (-(2 * (P.1 - 1)), Knot.saddleTime P.2.2 * (2 * (P.2.1 - 1)) / 15,
      -(deriv Knot.saddleTime P.2.2 * (4 - (P.2.1 - 1) ^ 2) / 15)) := by
  have hx : HasFDerivAt (fun P : ℝ × ℝ × ℝ => P.1) (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) P :=
    hasFDerivAt_fst
  have hz : HasFDerivAt (fun P : ℝ × ℝ × ℝ => P.2.1) ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) P :=
    HasFDerivAt.comp (f := fun P : ℝ × ℝ × ℝ => P.2) P hasFDerivAt_fst hasFDerivAt_snd
  have ht : HasFDerivAt (fun P : ℝ × ℝ × ℝ => P.2.2) ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) P :=
    HasFDerivAt.comp (f := fun P : ℝ × ℝ × ℝ => P.2) P hasFDerivAt_snd hasFDerivAt_snd
  have hσ : HasDerivAt Knot.saddleTime (deriv Knot.saddleTime P.2.2) P.2.2 :=
    (Knot.contDiff_saddleTime.differentiable (by simp) _).hasDerivAt
  have h1 := (((hσ.comp_hasFDerivAt P ht).mul (((hz.sub_const 1).pow 2).const_sub 4)).const_mul
    (1 / 15)).const_sub (1 / 4) |>.sub ((hx.sub_const 1).pow 2)
  have he : bandFun =ᶠ[𝓝 P] fun P =>
      1 / 4 - 1 / 15 * (Knot.saddleTime P.2.2 * (4 - (P.2.1 - 1) ^ 2)) - (P.1 - 1) ^ 2 := by
    have ho : IsOpen {P : ℝ × ℝ × ℝ | (P.2.1 - 1) ^ 2 < 3 / 8} :=
      isOpen_lt (by fun_prop) continuous_const
    filter_upwards [ho.mem_nhds h] with Q hQ
    rw [bandFun, bandSq_of_sq_le (le_of_lt hQ)]
    ring
  have h2 : fderiv ℝ (fun P : ℝ × ℝ × ℝ => 1 / 4 - 1 / 15 * (Knot.saddleTime P.2.2 *
      (4 - (P.2.1 - 1) ^ 2)) - (P.1 - 1) ^ 2) P = _ := h1.fderiv
  rw [gradient3, he.fderiv_eq, h2]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring

theorem hasDerivAt_saddleTime_half : HasDerivAt Knot.saddleTime (1 / 2) (1 / 2) := by
  have h : HasDerivAt (fun t : ℝ => 11 / 16 + t / 2) (1 / 2) (1 / 2) :=
    ((hasDerivAt_id _).div_const 2).const_add _
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds (show (7 / 16 : ℝ) < 1 / 2 by norm_num)
    (show (1 / 2 : ℝ) < 9 / 16 by norm_num)] with t ht
  exact Knot.saddleTime_of_mem ht.1 ht.2

/-- The saddle is a regular surface. -/
theorem fderiv_bandFun_ne_zero {P : ℝ × ℝ × ℝ} (h : bandFun P = 0) : fderiv ℝ bandFun P ≠ 0 := by
  intro h0
  have hg : gradient3 bandFun P = 0 := by
    rw [gradient3, h0]
    rfl
  have hx : P.1 = 1 := by
    have := (gradient3_bandFun_fst P).symm.trans (congrArg Prod.fst hg)
    have h1 : -(2 * (P.1 - 1)) = 0 := this
    linarith
  have hz : bandSq P.2.1 P.2.2 = 0 := by
    rw [bandFun, hx] at h
    linarith
  have hz1 : (P.2.1 - 1) ^ 2 ≤ 1 / 4 := by
    by_contra hcon
    exact (bandSq_pos_of_lt (not_le.1 hcon) P.2.2).ne' hz
  rw [gradient3_bandFun (by linarith)] at hg
  obtain ⟨-, h23⟩ := Prod.ext_iff.1 hg
  obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h23
  simp only [Prod.fst_zero, Prod.snd_zero] at h2 h3
  rw [bandSq_of_sq_le (by linarith)] at hz
  have hσ : Knot.saddleTime P.2.2 ≠ 0 := fun h => by
    rw [h] at hz
    norm_num at hz
  have h4 : P.2.1 - 1 = 0 := by
    have : Knot.saddleTime P.2.2 * (P.2.1 - 1) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hσ
  rw [h4] at hz h3
  have ht := Knot.saddleTime_eq_iff.1 (show Knot.saddleTime P.2.2 = 15 / 16 by linarith)
  rw [ht, hasDerivAt_saddleTime_half.deriv] at h3
  norm_num at h3

/-- The orientation of the saddle along a curve in its level at the time `t`. -/
theorem wedge_bandFun_pos {t s : ℝ} {c : ℝ → ℝ × ℝ × ℝ} {v : ℝ × ℝ × ℝ} (hc : HasDerivAt c v s)
    (h0 : ∀ s, bandFun ((c s).1, (c s).2.2, t) = 0)
    (h : ((c s).1 - 1) * v.2.2 < 0 ∨ 5 / 8 ≤ t ∧ v.2.2 = 0 ∧ ((c s).2.2 - 1) ^ 2 = 1 / 4 ∧
      0 < (1 - (c s).2.2) * v.1) :
    0 < Knot.wedge (flatCoframe bandFun (c s, t)) (v, 0) (0, 1) := by
  have h1 : HasDerivAt (fun s => ((c s).1, (c s).2.2, t)) (v.1, v.2.2, (0 : ℝ)) s :=
    hc.fst.prodMk (hc.snd.snd.prodMk (hasDerivAt_const s t))
  have h2 := (contDiff_bandFun.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s h1
  rw [show bandFun ∘ (fun s => ((c s).1, (c s).2.2, t)) = fun _ => (0 : ℝ) from funext h0] at h2
  have h3 := h2.unique (hasDerivAt_const s 0)
  rw [fderiv_eq_gradient3] at h3
  rw [wedge_flatCoframe]
  have hx := gradient3_bandFun_fst ((c s).1, (c s).2.2, t)
  simp only [det3, flatCoord_apply, Prod.fst_zero, Prod.snd_zero] at h3 ⊢
  rcases h with h | ⟨ht, hv, hz, h⟩
  · generalize gradient3 bandFun ((c s).1, (c s).2.2, t) = g at h3 hx ⊢
    have hw : v.2.2 ≠ 0 := fun h' => by simp [h'] at h
    have h4 : 0 < v.2.2 ^ 2 := by positivity
    have h5 : 0 < -((c s).1 - 1) * v.2.2 * (2 * (v.1 ^ 2 + v.2.2 ^ 2)) :=
      mul_pos (by linarith) (by positivity)
    refine (mul_pos_iff_of_pos_right h4).1 (h5.trans_eq ?_)
    linear_combination (v.1 * v.2.2) * h3 - v.2.2 * (v.1 ^ 2 + v.2.2 ^ 2) * hx
  · rw [gradient3_bandFun (by show ((c s).2.2 - 1) ^ 2 < 3 / 8; rw [hz]; norm_num)]
    simp only [Knot.saddleTime_of_ge ht, hv]
    linarith

end FurtherTheorems.TangleMovie
