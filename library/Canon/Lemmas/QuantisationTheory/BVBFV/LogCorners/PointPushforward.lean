/-
Integrating a point out of a smooth form on compactified configurations gives a logarithm.
-/
import Canon.FieldTheoryResults.BVBFV.StateSpace
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Integrating a point out gives a logarithm

On three points the scale of the first two divided by that of all three is the restriction of a
polynomial on the space of the compactified configurations.  Its integral over the third point of
the unit circle is the restriction of no smooth function on that space for two points: when the
two points are at the distance `h` it is at least a multiple of `h log (1 / h)` and tends to zero.
So the class of forms smooth on the compactified configurations is not closed under integrating a
point out, and logarithms of the scales have to be allowed at the corners.

## Main results

* `QuantisationTheory.BVBFV.clusterRatio_blowupMap`: the ratio of the scales is smooth on the
  compactified configurations.
* `QuantisationTheory.BVBFV.not_exists_smooth_integral_clusterRatio`: its integral over a point is
  not.
-/

open scoped ContDiff RealInnerProductSpace Topology
open FieldTheoryResults.BVBFV Function Filter MeasureTheory

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

/-- The pairing of the normalised pair of the first two points with that pair in the normalised
triple. -/
def clusterRatio {D : ℕ} (z : BlowupSpace D 3) : ℝ :=
  ∑ i, ⟪centredPositions (z.2 Finset.univ) {0, 1} i, z.2 {0, 1} i⟫

/-- The ratio is a polynomial, so smooth. -/
theorem contDiff_clusterRatio {D : ℕ} : ContDiff ℝ ∞ (clusterRatio (D := D)) := by
  refine ContDiff.sum fun i _ => ContDiff.inner ℝ ?_ ?_
  · unfold centredPositions
    split_ifs
    · refine ContDiff.sub (by fun_prop) (ContDiff.const_smul _ ?_)
      exact ContDiff.sum fun j _ => by fun_prop
    · exact contDiff_const
  · fun_prop

/-- The sum of the squares of the centred positions is the square of the scale. -/
theorem sum_inner_centredPositions {D m : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin D))
    (S : Finset (Fin m)) :
    ∑ i, ⟪centredPositions x S i, centredPositions x S i⟫ = clusterScale x S ^ 2 := by
  simp [clusterScale, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]

/-- The centred pair of a centred and scaled triple is the scaled centred pair. -/
theorem centredPositions_smul_centredPositions {D m : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin D))
    (a : ℝ) {S : Finset (Fin m)} (hS : S.Nonempty) (i : Fin m) :
    centredPositions (fun j => a • centredPositions x Finset.univ j) S i =
      a • centredPositions x S i := by
  have hc : (S.card : ℝ) ≠ 0 := by simpa using hS.ne_empty
  unfold centredPositions
  split_ifs with h
  · simp only [Finset.mem_univ, if_true, Finset.sum_sub_distrib, ← Finset.smul_sum,
      Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
    match_scalars <;> field_simp
    ring
  · simp

/-- On configurations of points the pairing is the ratio of the scales. -/
theorem clusterRatio_blowupMap {D : ℕ} (x : Fin 3 → EuclideanSpace ℝ (Fin D)) :
    clusterRatio (blowupMap x) = clusterScale x {0, 1} / clusterScale x Finset.univ := by
  set r := clusterScale x ({0, 1} : Finset (Fin 3))
  set R := clusterScale x (Finset.univ : Finset (Fin 3))
  have h : clusterRatio (blowupMap x) = R⁻¹ * r⁻¹ *
      ∑ i, ⟪centredPositions x {0, 1} i, centredPositions x {0, 1} i⟫ := by
    simp only [clusterRatio, blowupMap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [centredPositions_smul_centredPositions x _ (Finset.insert_nonempty _ _), inner_smul_left,
      inner_smul_right]
    simp only [RCLike.conj_to_real]
    ring
  rw [h, sum_inner_centredPositions]
  rcases eq_or_ne r 0 with h0 | h0
  · simp [h0, show clusterScale x ({0, 1} : Finset (Fin 3)) = r from rfl]
  · change R⁻¹ * r⁻¹ * r ^ 2 = r / R
    field_simp

/-- The square of the scale of a pair is half the square of the distance. -/
theorem clusterScale_pair_sq {D : ℕ} (x : Fin 3 → EuclideanSpace ℝ (Fin D)) :
    clusterScale x {0, 1} ^ 2 = ‖x 0 - x 1‖ ^ 2 / 2 := by
  rw [← sum_inner_centredPositions, Fin.sum_univ_three]
  simp only [real_inner_self_eq_norm_sq]
  have h0 : centredPositions x {0, 1} 0 = (2 : ℝ)⁻¹ • (x 0 - x 1) := by
    simp [centredPositions]
    module
  have h1 : centredPositions x {0, 1} 1 = -((2 : ℝ)⁻¹ • (x 0 - x 1)) := by
    simp [centredPositions]
    module
  have h2 : centredPositions x {0, 1} 2 = 0 := by simp [centredPositions]
  rw [h0, h1, h2, norm_neg, norm_zero, norm_smul, Real.norm_eq_abs]
  norm_num
  ring

/-- The square of the scale of three points is a third of the sum of the squares of the
distances. -/
theorem clusterScale_triple_sq {D : ℕ} (x : Fin 3 → EuclideanSpace ℝ (Fin D)) :
    clusterScale x Finset.univ ^ 2 =
      (‖x 0 - x 1‖ ^ 2 + ‖x 0 - x 2‖ ^ 2 + ‖x 1 - x 2‖ ^ 2) / 3 := by
  rw [← sum_inner_centredPositions, Fin.sum_univ_three]
  simp only [centredPositions, Finset.mem_univ, if_true, Finset.card_univ, Fintype.card_fin,
    Fin.sum_univ_three, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
    inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  push_cast
  ring

/-- A point of the unit circle of the plane. -/
def circlePoint (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.cos t, Real.sin t]

/-- The square of a chord. -/
theorem norm_circlePoint_sub_sq (s t : ℝ) :
    ‖circlePoint s - circlePoint t‖ ^ 2 = 4 * Real.sin ((s - t) / 2) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have h : Real.cos (s - t) = 1 - 2 * Real.sin ((s - t) / 2) ^ 2 := by
    have h1 := Real.cos_two_mul ((s - t) / 2)
    have h2 := Real.sin_sq_add_cos_sq ((s - t) / 2)
    rw [show 2 * ((s - t) / 2) = s - t by ring] at h1
    linarith
  simp [circlePoint]
  rw [Real.cos_sub] at h
  nlinarith [Real.sin_sq_add_cos_sq s, Real.sin_sq_add_cos_sq t]

/-- The integral over the third point of the ratio, for two points at the angles `0` and `h`. -/
def ratioIntegral (h : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..2 * Real.pi,
    clusterRatio (blowupMap ![circlePoint 0, circlePoint h, circlePoint t])

/-- The integrand in terms of the chords. -/
theorem clusterRatio_circle (h t : ℝ) :
    clusterRatio (blowupMap ![circlePoint 0, circlePoint h, circlePoint t]) =
      Real.sqrt (3 / 2 * (Real.sin (h / 2) ^ 2 /
        (Real.sin (h / 2) ^ 2 + Real.sin (t / 2) ^ 2 + Real.sin ((h - t) / 2) ^ 2))) := by
  rw [clusterRatio_blowupMap]
  set x := ![circlePoint 0, circlePoint h, circlePoint t]
  have hr : 0 ≤ clusterScale x ({0, 1} : Finset (Fin 3)) / clusterScale x Finset.univ :=
    div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [← Real.sqrt_sq hr, div_pow, clusterScale_pair_sq, clusterScale_triple_sq]
  congr 1
  simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    norm_circlePoint_sub_sq, zero_sub, neg_div, Real.sin_neg, neg_sq]
  rw [← mul_add, ← mul_add]
  field_simp

/-- The integrand is between zero and two. -/
theorem clusterRatio_circle_mem (h t : ℝ) :
    clusterRatio (blowupMap ![circlePoint 0, circlePoint h, circlePoint t]) ∈ Set.Icc (0 : ℝ) 2 := by
  rw [clusterRatio_circle]
  refine ⟨Real.sqrt_nonneg _, Real.sqrt_le_iff.2 ⟨zero_le_two, ?_⟩⟩
  have : Real.sin (h / 2) ^ 2 /
      (Real.sin (h / 2) ^ 2 + Real.sin (t / 2) ^ 2 + Real.sin ((h - t) / 2) ^ 2) ≤ 1 :=
    div_le_one_of_le₀
      (le_add_of_le_of_nonneg (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)) (by positivity)
  linarith

/-- The integrand is measurable. -/
theorem measurable_clusterRatio_circle (h : ℝ) :
    Measurable fun t => clusterRatio (blowupMap ![circlePoint 0, circlePoint h, circlePoint t]) := by
  simp only [clusterRatio_circle]
  fun_prop

/-- The integrand is integrable on every interval. -/
theorem intervalIntegrable_clusterRatio_circle (h a b : ℝ) :
    IntervalIntegrable (fun t => clusterRatio (blowupMap ![circlePoint 0, circlePoint h, circlePoint t]))
      volume a b := by
  refine (intervalIntegrable_const (c := (2 : ℝ))).mono_fun
    (measurable_clusterRatio_circle h).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  have := clusterRatio_circle_mem h t
  simp only [Real.norm_eq_abs, abs_of_nonneg this.1, abs_two]
  exact this.2

/-- The integral tends to zero when the two points meet. -/
theorem tendsto_ratioIntegral : Tendsto ratioIntegral (𝓝[>] 0) (𝓝 0) := by
  have h := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (a := (0 : ℝ)) (b := 2 * Real.pi) (l := 𝓝[>] (0 : ℝ))
    (F := fun h t => clusterRatio (blowupMap ![circlePoint 0, circlePoint h, circlePoint t]))
    (f := fun _ => (0 : ℝ)) (fun _ => 2)
    (Eventually.of_forall fun h => (measurable_clusterRatio_circle h).aestronglyMeasurable)
    (Eventually.of_forall fun h => Eventually.of_forall fun t _ => by
      have := clusterRatio_circle_mem h t
      rw [Real.norm_eq_abs, abs_of_nonneg this.1]
      exact this.2)
    intervalIntegrable_const ?_
  · rw [intervalIntegral.integral_zero] at h
    exact h
  refine ((measure_singleton (2 * Real.pi) : volume {2 * Real.pi} = 0) |>
    measure_eq_zero_iff_ae_notMem.1).mono fun t ht hmem => ?_
  rw [Set.uIoc_of_le Real.two_pi_pos.le] at hmem
  have hs : Real.sin (t / 2) ≠ 0 := by
    refine (Real.sin_pos_of_pos_of_lt_pi (by linarith [hmem.1]) ?_).ne'
    have : t < 2 * Real.pi := lt_of_le_of_ne hmem.2 ht
    linarith
  have hc : ContinuousAt (fun h : ℝ => Real.sqrt (3 / 2 * (Real.sin (h / 2) ^ 2 /
      (Real.sin (h / 2) ^ 2 + Real.sin (t / 2) ^ 2 + Real.sin ((h - t) / 2) ^ 2)))) 0 := by
    refine ((continuousAt_const.mul (ContinuousAt.div (by fun_prop) (by fun_prop) ?_))).sqrt
    positivity
  have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  simp only [clusterRatio_circle]
  simpa using this

/-- Between the two points and the angle one the integrand is at least `2 h / (3 π t)`. -/
theorem le_clusterRatio_circle {h t : ℝ} (hh : 0 < h) (hht : h ≤ t) (ht : t ≤ 1) :
    2 / (3 * Real.pi) * h / t ≤
      clusterRatio (blowupMap ![circlePoint 0, circlePoint h, circlePoint t]) := by
  have htp : 0 < t := hh.trans_le hht
  rw [clusterRatio_circle]
  refine Real.le_sqrt_of_sq_le ?_
  have hj : 2 / Real.pi * (h / 2) ≤ Real.sin (h / 2) :=
    Real.mul_le_sin (by positivity) (by linarith [Real.pi_gt_three])
  have hden : Real.sin (h / 2) ^ 2 + Real.sin (t / 2) ^ 2 + Real.sin ((h - t) / 2) ^ 2 ≤
      3 * (t / 2) ^ 2 := by
    have key : ∀ a : ℝ, |a| ≤ t / 2 → Real.sin a ^ 2 ≤ (t / 2) ^ 2 := fun a ha =>
      sq_le_sq.2 (by
        rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ t / 2)]
        exact Real.abs_sin_le_abs.trans ha)
    have := key (h / 2) (by rw [abs_of_pos (by positivity)]; linarith)
    have := key (t / 2) (by rw [abs_of_pos (by positivity)])
    have := key ((h - t) / 2) (by rw [abs_of_nonpos (by linarith)]; linarith)
    linarith
  have hnum : (h / Real.pi) ^ 2 ≤ Real.sin (h / 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (le_of_eq_of_le (by ring) hj) 2
  have hpos : 0 < Real.sin (h / 2) ^ 2 + Real.sin (t / 2) ^ 2 + Real.sin ((h - t) / 2) ^ 2 := by
    nlinarith [sq_pos_of_pos (div_pos hh Real.pi_pos), sq_nonneg (Real.sin (t / 2)),
      sq_nonneg (Real.sin ((h - t) / 2))]
  calc (2 / (3 * Real.pi) * h / t) ^ 2 ≤ 3 / 2 * ((h / Real.pi) ^ 2 / (3 * (t / 2) ^ 2)) := by
        rw [show (2 / (3 * Real.pi) * h / t) ^ 2 = 4 / 9 * ((h / Real.pi) ^ 2 / t ^ 2) by ring,
          show 3 / 2 * ((h / Real.pi) ^ 2 / (3 * (t / 2) ^ 2)) =
            2 * ((h / Real.pi) ^ 2 / t ^ 2) by ring]
        have : 0 ≤ (h / Real.pi) ^ 2 / t ^ 2 := by positivity
        linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) hnum hpos hden) (by norm_num)

/-- The integral is at least a multiple of `h log (1 / h)`. -/
theorem le_ratioIntegral {h : ℝ} (hh : 0 < h) (h1 : h ≤ 1) :
    2 / (3 * Real.pi) * h * -Real.log h ≤ ratioIntegral h := by
  have hle : ∫ t in h..1, 2 / (3 * Real.pi) * h / t ≤
      ∫ t in h..1, clusterRatio (blowupMap ![circlePoint 0, circlePoint h, circlePoint t]) := by
    refine intervalIntegral.integral_mono_on h1 ?_ (intervalIntegrable_clusterRatio_circle h h 1)
      fun t ht => le_clusterRatio_circle hh ht.1 ht.2
    refine ContinuousOn.intervalIntegrable (continuousOn_const.div continuousOn_id fun t ht => ?_)
    rw [Set.uIcc_of_le h1] at ht
    exact (hh.trans_le ht.1).ne'
  have hint : ∫ t in h..1, 2 / (3 * Real.pi) * h / t = 2 / (3 * Real.pi) * h * -Real.log h := by
    simp only [div_eq_mul_inv, intervalIntegral.integral_const_mul]
    rw [integral_inv_of_pos hh one_pos, Real.log_div one_ne_zero hh.ne', Real.log_one, zero_sub]
  refine hint ▸ hle.trans (intervalIntegral.integral_mono_interval hh.le h1
    (by linarith [Real.pi_gt_three]) (Eventually.of_forall fun t => (clusterRatio_circle_mem h t).1)
    (intervalIntegrable_clusterRatio_circle h _ _))

/-- The compactified configuration of the pair at the angles `0` and `h`, extended to all `h`. -/
def pairPath (h : ℝ) : BlowupSpace 2 2 :=
  (![circlePoint 0, circlePoint h], fun S i => if S = Finset.univ then
    (if i = 0 then (1 : ℝ) else -1) • (Real.sqrt 2)⁻¹ • !₂[Real.sin (h / 2), -Real.cos (h / 2)]
      else 0)

/-- The path is smooth. -/
theorem contDiff_pairPath : ContDiff ℝ ∞ pairPath := by
  refine (contDiff_pi.2 fun i => ?_).prodMk (contDiff_pi.2 fun S => contDiff_pi.2 fun i => ?_)
  · fin_cases i
    · exact contDiff_const
    · show ContDiff ℝ ∞ fun h => circlePoint h
      refine contDiff_euclidean.2 fun j => ?_
      fin_cases j <;> simp [circlePoint] <;> fun_prop
  · split_ifs <;> first | exact contDiff_const | skip
    all_goals
      refine ContDiff.const_smul _ (ContDiff.const_smul _ (contDiff_euclidean.2 fun j => ?_))
      fin_cases j <;> simp <;> fun_prop

/-- The path runs through the configurations of the two points. -/
theorem blowupMap_pair {h : ℝ} (hh : 0 < h) (h1 : h < 2 * Real.pi) :
    blowupMap ![circlePoint 0, circlePoint h] = pairPath h := by
  set x := ![circlePoint 0, circlePoint h]
  set u : EuclideanSpace ℝ (Fin 2) := !₂[Real.sin (h / 2), -Real.cos (h / 2)]
  have hs : 0 < Real.sin (h / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsub : x 0 - x 1 = (2 * Real.sin (h / 2)) • u := by
    have hc := Real.cos_two_mul (h / 2)
    have hs' := Real.sin_two_mul (h / 2)
    rw [show 2 * (h / 2) = h by ring] at hc hs'
    have := Real.sin_sq_add_cos_sq (h / 2)
    ext j
    fin_cases j <;> simp [x, u, circlePoint] <;> nlinarith
  have h0 : centredPositions x Finset.univ 0 = Real.sin (h / 2) • u := by
    rw [show Real.sin (h / 2) • u = (2 : ℝ)⁻¹ • (x 0 - x 1) by rw [hsub, smul_smul]; ring_nf]
    simp [centredPositions, Fin.sum_univ_two]
    module
  have h1' : centredPositions x Finset.univ 1 = -(Real.sin (h / 2) • u) := by
    rw [show Real.sin (h / 2) • u = (2 : ℝ)⁻¹ • (x 0 - x 1) by rw [hsub, smul_smul]; ring_nf]
    simp [centredPositions, Fin.sum_univ_two]
    module
  have hu : ‖u‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [u, Real.sin_sq_add_cos_sq]
  have hscale : clusterScale x Finset.univ = Real.sqrt 2 * Real.sin (h / 2) := by
    rw [clusterScale, Fin.sum_univ_two, h0, h1', norm_neg, norm_smul, hu, mul_one,
      Real.norm_of_nonneg hs.le, ← two_mul, Real.sqrt_mul zero_le_two, Real.sqrt_sq hs.le]
  refine Prod.ext rfl (funext fun S => funext fun i => ?_)
  change (clusterScale x S)⁻¹ • centredPositions x S i = _
  by_cases hS : S = Finset.univ
  · subst hS
    simp only [pairPath, if_true, hscale]
    fin_cases i
    · simp [h0, smul_smul, u]
      field_simp
    · simp [h1', smul_smul, u]
      field_simp
  · have hcard : S.card ≤ 1 := by
      have := Finset.card_lt_card (Finset.ssubset_univ_iff.2 hS)
      simp at this
      omega
    have hz : centredPositions x S i = 0 := by
      by_cases hi : i ∈ S
      · obtain rfl : S = {i} := Finset.eq_singleton_iff_unique_mem.2
          ⟨hi, fun j hj => Finset.card_le_one.1 hcard j hj i hi⟩
        simp [centredPositions]
      · simp [centredPositions, hi]
    simp [pairPath, hS, hz]

/-- **Integrating a point out of a smooth function on compactified configurations gives none**:
the integral of the ratio of the scales over the third point of the circle is the pull-back of no
smooth function of the compactified configurations of two points. -/
theorem not_exists_smooth_integral_clusterRatio :
    ¬ ∃ Θ : BlowupSpace 2 2 → ℝ, ContDiff ℝ ∞ Θ ∧ ∀ a b : ℝ, circlePoint a ≠ circlePoint b →
      Θ (blowupMap ![circlePoint a, circlePoint b]) =
        ∫ t in (0 : ℝ)..2 * Real.pi,
          clusterRatio (blowupMap ![circlePoint a, circlePoint b, circlePoint t]) := by
  rintro ⟨Θ, hΘ, hval⟩
  have hg : ContDiff ℝ ∞ (Θ ∘ pairPath) := hΘ.comp contDiff_pairPath
  have heq : ∀ h : ℝ, 0 < h → h ≤ 1 → (Θ ∘ pairPath) h = ratioIntegral h := by
    intro h hh h1
    have h2 : h < 2 * Real.pi := by linarith [Real.pi_gt_three]
    rw [Function.comp_apply, ← blowupMap_pair hh h2]
    refine hval 0 h fun e => ?_
    have := norm_circlePoint_sub_sq 0 h
    rw [e, sub_self, norm_zero, zero_sub, neg_div, Real.sin_neg, neg_sq] at this
    nlinarith [Real.sin_pos_of_pos_of_lt_pi (show 0 < h / 2 by linarith)
      (show h / 2 < Real.pi by linarith)]
  have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h ∧ h ≤ 1 := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with h hh
    exact ⟨hh.1, hh.2.le⟩
  have hg0 : (Θ ∘ pairPath) 0 = 0 := by
    refine tendsto_nhds_unique (hg.continuous.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))) ?_
    exact tendsto_ratioIntegral.congr' (hev.mono fun h hh => (heq h hh.1 hh.2).symm)
  obtain ⟨K, t, ht, hK⟩ := ((hg.of_le (m := 1) (by simp)).contDiffAt (x := 0)).exists_lipschitzOnWith
  have hlog : ∀ᶠ h in 𝓝[>] (0 : ℝ), (K : ℝ) * (3 * Real.pi / 2) < -Real.log h :=
    (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).eventually_gt_atTop _
  obtain ⟨h, ⟨⟨hh, h1⟩, hl⟩, hmem⟩ :=
    ((hev.and hlog).and (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)) ht)).exists
  have hb := hK.norm_sub_le hmem (mem_of_mem_nhds ht)
  rw [hg0, heq h hh h1, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hh] at hb
  have hlow := le_ratioIntegral hh h1
  have := (le_abs_self _).trans hb
  have hpos : 0 < 2 / (3 * Real.pi) * h := by positivity
  have : 2 / (3 * Real.pi) * h * ((K : ℝ) * (3 * Real.pi / 2)) < K * h + 0 := by
    nlinarith [mul_lt_mul_of_pos_left hl hpos]
  rw [show 2 / (3 * Real.pi) * h * ((K : ℝ) * (3 * Real.pi / 2)) = K * h by field_simp] at this
  linarith

end QuantisationTheory.BVBFV

end
