/-
The size of the curvature of a solution for a large field that varies.
-/
import Canon.Lemmas.SeibergWitten.MovingField.Excess
import Canon.Lemmas.SeibergWitten.MovingField.FieldCurvature
import Canon.Lemmas.SeibergWitten.MovingField.SharpExcess
import Canon.Lemmas.SeibergWitten.MovingField.SpinorBounds

/-!
# The size of the curvature

The curvature of a solution of bounded mass for a field of the strength `κ` is at most a multiple of
`κ`, and it exceeds its expected value by at most a multiple of `√κ`. The mean value inequality
gives a first bound of the excess, because the excess is nearly subharmonic where it is positive.

## Main result

* `SeibergWitten.MovingField.exists_excess_le`
-/

open MeasureTheory Metric SeibergWitten.LargeField SeibergWitten.ZeroLine
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.MovingField

variable {s t α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {U : Set (ℂ × ℂ)} {p : ℂ × ℂ} {κ : ℝ}

/-- The Laplacian of the smooth positive part of a function that is nearly subharmonic where it is
positive. -/
private theorem neg_le_flatLaplacian_smoothPositivePart {f : ℂ × ℂ → ℝ} {k N : ℝ}
    (hf : ContDiffAt ℝ 2 f p) (hk : 0 ≤ k) (hN : 0 ≤ N) (h : k * f p - N ≤ flatLaplacian f p) :
    -(k + 2 * N) ≤ flatLaplacian (fun q => smoothPositivePart (f q)) p := by
  refine le_trans ?_ (le_flatLaplacian_smoothPositivePart hf)
  set x := f p
  set S := √(1 + x ^ 2)
  have hS0 : 0 < S := sqrt_one_add_sq_pos x
  have hS2 : S ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
  have hxS := abs_lt.1 (abs_lt_sqrt_one_add_sq x)
  have h1 : -1 ≤ (1 + x / S) * x := by
    rw [one_add_div hS0.ne', div_mul_eq_mul_div, le_div_iff₀ hS0]
    have h2 : 1 ≤ S := by nlinarith
    rcases le_total 0 x with h3 | h3
    · nlinarith
    · refine le_of_mul_le_mul_right ?_ (by linarith : 0 < S - x)
      nlinarith
  have h2 : 0 ≤ 1 + x / S ∧ 1 + x / S ≤ 2 := by
    rw [one_add_div hS0.ne', div_le_iff₀ hS0]
    exact ⟨div_nonneg (by linarith) hS0.le, by linarith⟩
  have h3 := mul_le_mul_of_nonneg_left h h2.1
  nlinarith

/-- The excess is at most the sum of the components of the curvature and of the mass. -/
private theorem excess_le (hκ : 0 ≤ κ) :
    excess s t α β A κ p ≤ 1 + ∑ i, ∑ j, |curvature A i j p| + κ * |defect s t α β p| := by
  have h1 : √(1 + ∑ k, antiSelfDual A p k ^ 2) ≤ 1 + ∑ k, |antiSelfDual A p k| := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h2 := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
      (f := fun k => |antiSelfDual A p k|) fun k _ => abs_nonneg _
    simp only [sq_abs] at h2
    have h3 : 0 ≤ ∑ k, |antiSelfDual A p k| := by positivity
    linarith [add_sq 1 (∑ k, |antiSelfDual A p k|)]
  have h2 : ∑ k, |antiSelfDual A p k| ≤ ∑ i, ∑ j, |curvature A i j p| := by
    simp only [Fin.sum_univ_three, Fin.sum_univ_four, antiSelfDual, Matrix.cons_val]
    have h3 := abs_sub (curvature A 0 1 p) (curvature A 2 3 p)
    have h4 := abs_add_le (curvature A 0 2 p) (curvature A 1 3 p)
    have h5 := abs_sub (curvature A 0 3 p) (curvature A 1 2 p)
    have h6 (i j : Fin 4) := abs_nonneg (curvature A i j p)
    linarith [h6 0 0, h6 1 0, h6 1 1, h6 2 0, h6 2 1, h6 2 2, h6 3 0, h6 3 1, h6 3 2, h6 3 3]
  have h3 : -(κ * defect s t α β p) ≤ κ * |defect s t α β p| := by
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left (neg_le_abs _) hκ
  rw [excess]
  linarith

/-- The excess of a solution is smooth. -/
theorem contDiffOn_excess {D : ℝ} (hs : IsVacuumOn D U s t) {c : ℂ × ℂ → ℝ} {w : ℂ × ℂ → ℂ}
    (h : IsSolutionOn κ c w U A α β) : ContDiffOn ℝ ∞ (excess s t α β A κ) U := by
  have h1 : ContDiffOn ℝ ∞ (fun p => √(1 + ∑ k, antiSelfDual A p k ^ 2)) U :=
    (contDiffOn_const.add (ContDiffOn.sum fun k _ => ContDiffOn.pow (fun q hq =>
      (contDiffAt_antiSelfDual (h.contDiffOn_form.contDiffAt (hs.isOpen.mem_nhds
        hq)) k).contDiffWithinAt) 2)).sqrt fun p _ => by positivity
  exact h1.sub (contDiffOn_const.mul (hs.contDiffOn_defect h))

/-- **The excess is at most a multiple of the parameter**, by the mean value inequality. -/
private theorem exists_excess_le_mul (D : ℝ) {r : ℝ} (hr : 0 < r) : ∃ K : ℝ, 0 ≤ K ∧ ∀ κ, 1 ≤ κ →
    ∀ {U : Set (ℂ × ℂ)} {s t α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {p : ℂ × ℂ},
      IsThickSolution s t α β A D κ U → closedBall p r ⊆ U → excess s t α β A κ p ≤ K * κ := by
  obtain ⟨Q, hQ, H⟩ := exists_norm_sq_le D (half_pos hr)
  obtain ⟨L, hL, HL⟩ := exists_le_flatLaplacian_excess D
  obtain ⟨C, hC, HC⟩ := exists_mean_value
  set V := volume.real (closedBall (0 : ℂ × ℂ) (r / 2)) with hV
  set N := 2 * Q + 2 * (L * (1 + Q)) with hN
  have hV0 : 0 ≤ V := measureReal_nonneg
  refine ⟨C * (((r / 2) ^ 4)⁻¹ * (3 * V + 4 * |D|)) + C * N * (r / 2) ^ 2, by positivity,
    fun κ hκ U s t α β A p h hp => ?_⟩
  have hκ0 : 0 ≤ κ := by linarith
  have hU := h.isVacuumOn.isOpen
  have hsol := h.isSolutionOn
  have hr2 : closedBall p (r / 2) ⊆ U := (closedBall_subset_closedBall (by linarith)).trans hp
  have he := contDiffOn_excess h.isVacuumOn hsol
  let u (x : ℂ × ℂ) : ℝ := smoothPositivePart (excess s t α β A κ x)
  have hu : ContDiffOn ℝ ∞ u U := contDiff_smoothPositivePart.comp_contDiffOn he
  have h1 := HC hU hu (half_pos hr) hr2 (by positivity : 0 ≤ N * κ) fun y hy => by
    have h2 := H κ hκ h.isVacuumOn hsol (p := y) ((closedBall_subset_closedBall' (by
      linarith [mem_closedBall.1 hy])).trans hp)
    refine ⟨(smoothPositivePart_pos _).le, le_trans ?_ (neg_le_flatLaplacian_smoothPositivePart
      ((he.contDiffAt (hU.mem_nhds (hr2 hy))).of_le (by norm_cast)) (by positivity) (by positivity)
        (HL (by linarith) h.isVacuumOn hsol y (hr2 hy)))⟩
    have h3 : κ * (‖α y‖ ^ 2 + ‖β y‖ ^ 2) ≤ κ * Q := by gcongr
    have h4 : L * κ * (1 + ‖α y‖ ^ 2 + ‖β y‖ ^ 2) ≤ L * κ * (1 + Q) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [hN]
    linarith
  have h2 : ∫ q in closedBall p (r / 2), u q ≤ (3 * V + 4 * |D|) * κ := by
    have hB := isCompact_closedBall p (r / 2)
    have i1 : IntegrableOn (fun q => ∑ i, ∑ j, |curvature A i j q|) (closedBall p (r / 2)) :=
      ContinuousOn.integrableOn_compact hB (continuousOn_finsetSum _ fun i _ =>
        continuousOn_finsetSum _ fun j _ => ContinuousOn.abs fun q hq =>
          (contDiffAt_curvature (hsol.contDiffOn_form.contDiffAt (hU.mem_nhds
            (hr2 hq))) i j).continuousAt.continuousWithinAt)
    have i2 : IntegrableOn (fun q => κ * |defect s t α β q|) (closedBall p (r / 2)) :=
      ContinuousOn.integrableOn_compact hB (continuousOn_const.mul
        ((h.isVacuumOn.contDiffOn_defect hsol).continuousOn.mono hr2).abs)
    have i3 : IntegrableOn (fun _ : ℂ × ℂ => (3 : ℝ)) (closedBall p (r / 2)) :=
      continuousOn_const.integrableOn_compact hB
    have i4 : IntegrableOn (fun q => 2 * ∑ i, ∑ j, |curvature A i j q| +
        2 * (κ * |defect s t α β q|)) (closedBall p (r / 2)) :=
      (i1.const_mul 2).add (i2.const_mul 2)
    have h3 := setIntegral_mono_on ((hu.continuousOn.mono hr2).integrableOn_compact hB)
      (i3.add i4) measurableSet_closedBall fun q hq => by
        have h4 := smoothPositivePart_le (by positivity)
          (excess_le (s := s) (t := t) (α := α) (β := β) (A := A) (p := q) hκ0)
        change u q ≤ 3 + (2 * ∑ i, ∑ j, |curvature A i j q| + 2 * (κ * |defect s t α β q|))
        exact h4.trans_eq (by ring)
    have h4 : ∫ q in closedBall p (r / 2), (3 + (2 * ∑ i, ∑ j, |curvature A i j q| +
        2 * (κ * |defect s t α β q|))) = 3 * V + (2 * (∫ q in closedBall p (r / 2),
          ∑ i, ∑ j, |curvature A i j q|) + 2 * ∫ q in closedBall p (r / 2),
            κ * |defect s t α β q|) := by
      have : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
      rw [integral_add i3 i4, integral_add (i1.const_mul 2) (i2.const_mul 2), integral_const_mul,
        integral_const_mul, setIntegral_const, smul_eq_mul, mul_comm (volume.real _), hV,
        measureReal_def, measureReal_def, Measure.addHaar_closedBall_center]
    refine (h3.trans_eq h4).trans ?_
    have h5 := h.integral_curvature_le _ hB hr2
    have h6 := h.integral_defect_le _ hB hr2
    have h7 : D * κ ≤ |D| * κ := mul_le_mul_of_nonneg_right (le_abs_self D) hκ0
    have h8 : D ≤ |D| * κ := (le_abs_self D).trans (le_mul_of_one_le_right (abs_nonneg D) hκ)
    have h9 : 3 * V ≤ 3 * V * κ := le_mul_of_one_le_right (by positivity) hκ
    linarith
  have h3 : C * (((r / 2) ^ 4)⁻¹ * ∫ q in closedBall p (r / 2), u q) ≤
      C * (((r / 2) ^ 4)⁻¹ * ((3 * V + 4 * |D|) * κ)) := by gcongr
  linarith [two_mul_le_smoothPositivePart (excess s t α β A κ p),
    smoothPositivePart_pos (excess s t α β A κ p)]

/-- **The size of the curvature** and its excess. -/
theorem exists_excess_le (D : ℝ) {r : ℝ} (hr : 0 < r) : ∃ K : ℝ, 0 < K ∧ ∀ κ, K ≤ κ →
    ∀ {U : Set (ℂ × ℂ)} {s t α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {p : ℂ × ℂ},
      IsThickSolution s t α β A D κ U → closedBall p r ⊆ U →
        excess s t α β A κ p ≤ K * √κ ∧ ∀ i j, |curvature A i j p| ≤ K * κ := by
  obtain ⟨Q, hQ, HQ⟩ := exists_norm_sq_le D (half_pos hr)
  obtain ⟨B, hB, HB⟩ := exists_defect_nonneg D (half_pos hr)
  obtain ⟨M, hM, HM⟩ := exists_excess_le_mul D (half_pos hr)
  obtain ⟨L, hL, HL⟩ := exists_le_flatLaplacian_excess D
  obtain ⟨C, hC, HC⟩ := exists_abs_flatLaplacian_le D
  set N := |D| + 2 * D ^ 2 + Q + B + M + L * (1 + Q) + C with hN
  have hLQ : 0 ≤ L * (1 + Q) := by positivity
  obtain ⟨K, hK, H⟩ := exists_le_sqrt_of_le_flatLaplacian N (half_pos hr)
  refine ⟨K + 4 * D ^ 2 + 1, by positivity, fun κ hκ U s t α β A p h hp => ?_⟩
  have hD := sq_nonneg D
  have hκ1 : 1 ≤ κ := by linarith
  have hκ0 : 0 < κ := by linarith
  have hs := h.isVacuumOn
  have hsol := h.isSolutionOn
  have hr2 : closedBall p (r / 2) ⊆ U := (closedBall_subset_closedBall (by linarith)).trans hp
  have hpU : p ∈ U := hp (mem_closedBall_self hr.le)
  have h1 : excess s t α β A κ p ≤ K * √κ := by
    refine H κ (by linarith) (q := fun p => ‖α p‖ ^ 2 + ‖β p‖ ^ 2) hs.isOpen
      (contDiffOn_excess hs hsol) (hs.contDiffOn_defect hsol) hr2 (fun x hx => ?_)
      ((h.integral_defect_le _ (isCompact_closedBall _ _) hr2).trans
        (by linarith [le_abs_self D]))
    have hx' : closedBall x (r / 2) ⊆ U :=
      (closedBall_subset_closedBall' (by linarith [mem_closedBall.1 hx])).trans hp
    have hxU : x ∈ U := hr2 hx
    have h1 := hs.norm_sq_le hxU
    have h2 := HQ κ hκ1 hs hsol hx'
    have h3 := HB κ hκ1 hs hsol hx'
    have h4 := HL hκ0 hs hsol x hxU
    have h5 := HC hs x hxU
    have h6 := hs.one_le x hxU
    have h7 : ‖α x‖ ^ 2 + ‖β x‖ ^ 2 + defect s t α β x = ‖s x‖ ^ 2 + ‖t x‖ ^ 2 := by
      rw [defect]
      ring
    have h8 : 0 ≤ ‖α x‖ ^ 2 + ‖β x‖ ^ 2 := by positivity
    have h9 := abs_nonneg D
    refine ⟨h8, by linarith, ?_, ?_, by linarith, ?_, ?_, ?_⟩
    · rw [h7]
      exact h6.trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self D]) (by positivity))
    · have h10 := mul_nonneg hκ0.le h3
      rw [mul_add, mul_div_cancel₀ _ hκ0.ne'] at h10
      linarith
    · exact (HM κ hκ1 h hx').trans (mul_le_mul_of_nonneg_right (by linarith) hκ0.le)
    · have h10 : L * κ * (1 + ‖α x‖ ^ 2 + ‖β x‖ ^ 2) ≤ L * κ * (1 + Q) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h11 : L * (1 + Q) * κ ≤ N * κ := mul_le_mul_of_nonneg_right (by linarith) hκ0.le
      linarith
    · rw [flatLaplacian_defect hs hsol hxU]
      have h10 : 0 ≤ κ * ‖secondPart s t α β x‖ ^ 2 := by positivity
      linarith [le_of_abs_le h5, gradientSq_nonneg (A := A) (p := x) α,
        gradientSq_nonneg (A := A) (p := x) β]
  refine ⟨h1.trans (by gcongr; linarith), fun i j =>
    (abs_curvature_le hsol hpU hκ0.le i j).trans ?_⟩
  have h2 : √κ ≤ κ := Real.sqrt_le_iff.2 ⟨hκ0.le, by nlinarith⟩
  have h3 := mul_le_mul_of_nonneg_left (hs.norm_sq_le hpU) hκ0.le
  have h4 := mul_le_mul_of_nonneg_left h2 hK.le
  rw [excess, defect] at h1
  linarith

end SeibergWitten.MovingField
