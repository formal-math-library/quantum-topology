/-
Growth of balls in non-negatively curved spaces.
-/
import Canon.Lemmas.Riemannian.Surgery.NonnegCurved.Hinge
import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# The asymptotic volume ratio

Contraction towards a point by the factor `t` shrinks distances by no more than `t`, so the
Hausdorff measure of balls about it grows no faster than in Euclidean space
(`LocalModels.IsNonnegCurved.hausdorffMeasure_closedBall_mul_le`).  Hence the volume ratio of a
ball decreases with its radius (`LocalModels.IsNonnegCurved.antitoneOn_volumeRatio`), and its limit
does not depend on the centre (`LocalModels.IsNonnegCurved.tendsto_volumeRatio_iInf`,
`LocalModels.IsNonnegCurved.iInf_volumeRatio_eq`).
-/

open Filter Metric Set MeasureTheory
open scoped Topology ENNReal NNReal

namespace LocalModels

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Contraction along segments from `o` by the factor `t` decreases the `d`-dimensional measure
by no more than the factor `t ^ d`. -/
theorem IsNonnegCurved.hausdorffMeasure_mul_le_image (hX : IsNonnegCurved X) (o : X) {d : ℝ}
    (hd : 0 ≤ d) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) {A : Set X} {γ : X → ℝ → X}
    (hγ : ∀ x ∈ A, IsSeg (γ x) o x) :
    ENNReal.ofReal t ^ d * μH[d] A ≤ μH[d] ((fun x => γ x t) '' A) := by
  have : Nonempty X := ⟨o⟩
  set Φ : X → X := fun x => γ x t
  have hΦ : ∀ x ∈ A, ∀ y ∈ A, t * dist x y ≤ dist (Φ x) (Φ y) := fun x hx y hy =>
    hX.mul_dist_le (hγ x hx) (hγ y hy) ⟨ht.le, ht1⟩
  have hinj : InjOn Φ A := fun x hx y hy h => by
    have := hΦ x hx y hy
    rw [h, dist_self] at this
    exact dist_le_zero.1 (nonpos_of_mul_nonpos_right this ht)
  have hlip : LipschitzOnWith (Real.toNNReal t⁻¹) (Function.invFunOn Φ A) (Φ '' A) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [hinj.leftInvOn_invFunOn hx, hinj.leftInvOn_invFunOn hy,
      Real.coe_toNNReal _ (inv_nonneg.2 ht.le), ← div_eq_inv_mul, le_div_iff₀' ht]
    exact hΦ x hx y hy
  have h := hlip.hausdorffMeasure_image_le hd
  rw [hinj.leftInvOn_invFunOn.image_image] at h
  calc ENNReal.ofReal t ^ d * μH[d] A
      ≤ ENNReal.ofReal t ^ d * ((Real.toNNReal t⁻¹ : ℝ≥0∞) ^ d * μH[d] (Φ '' A)) :=
        mul_le_mul' le_rfl h
    _ = μH[d] (Φ '' A) := by
        rw [← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ hd, ← ENNReal.ofReal,
          ← ENNReal.ofReal_mul ht.le, mul_inv_cancel₀ ht.ne', ENNReal.ofReal_one,
          ENNReal.one_rpow, one_mul]

/-- Balls grow no faster than in Euclidean space. -/
theorem IsNonnegCurved.hausdorffMeasure_closedBall_mul_le (hX : IsNonnegCurved X) (o : X) {d : ℝ}
    (hd : 0 ≤ d) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (r : ℝ) :
    ENNReal.ofReal t ^ d * μH[d] (closedBall o r) ≤ μH[d] (closedBall o (t * r)) := by
  choose γ hγ using fun x => hX.exists_seg o x
  refine (hX.hausdorffMeasure_mul_le_image o hd ht ht1 fun x _ => hγ x).trans (measure_mono ?_)
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_closedBall, dist_comm, (hγ x).dist_left ⟨ht.le, ht1⟩]
  exact mul_le_mul_of_nonneg_left ((dist_comm o x).trans_le hx) ht.le

/-- The ratio of the measure of a ball to that of the ball of the same radius in dimension `d`,
up to a constant, decreases with the radius. -/
theorem IsNonnegCurved.antitoneOn_volumeRatio (hX : IsNonnegCurved X) (o : X) {d : ℝ}
    (hd : 0 ≤ d) :
    AntitoneOn (fun r => μH[d] (closedBall o r) / ENNReal.ofReal r ^ d) (Ioi 0) := by
  intro a ha b hb hab
  have h := hX.hausdorffMeasure_closedBall_mul_le o hd (div_pos ha hb)
    ((div_le_one hb).2 hab) b
  rw [div_mul_cancel₀ _ (ne_of_gt hb), ENNReal.ofReal_div_of_pos hb,
    ENNReal.div_rpow_of_nonneg _ _ hd] at h
  refine le_trans (le_of_eq ?_) (ENNReal.div_le_div_right h _)
  have h0 : ENNReal.ofReal a ^ d ≠ 0 := (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 ha)
    ENNReal.ofReal_ne_top).ne'
  have ht : ENNReal.ofReal a ^ d ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hd ENNReal.ofReal_ne_top
  rw [ENNReal.mul_div_right_comm, ENNReal.div_right_comm, ENNReal.div_self h0 ht, one_div,
    mul_comm]
  rfl

/-- The volume ratio tends to its infimum, the asymptotic volume ratio. -/
theorem IsNonnegCurved.tendsto_volumeRatio_iInf (hX : IsNonnegCurved X) (o : X) {d : ℝ}
    (hd : 0 ≤ d) :
    Tendsto (fun r => μH[d] (closedBall o r) / ENNReal.ofReal r ^ d) atTop
      (𝓝 (⨅ r : Ioi (0 : ℝ), μH[d] (closedBall o r) / ENNReal.ofReal r ^ d)) := by
  have h := tendsto_atTop_iInf (f := fun r : Ioi (0 : ℝ) =>
    μH[d] (closedBall o r) / ENNReal.ofReal r ^ d)
    fun a b hab => hX.antitoneOn_volumeRatio o hd a.2 b.2 hab
  exact tendsto_comp_val_Ioi_atTop.1 h

/-- The asymptotic volume ratio does not depend on the centre. -/
theorem IsNonnegCurved.iInf_volumeRatio_eq (hX : IsNonnegCurved X) (o o' : X) {d : ℝ}
    (hd : 0 ≤ d) :
    ⨅ r : Ioi (0 : ℝ), μH[d] (closedBall o r) / ENNReal.ofReal r ^ d =
      ⨅ r : Ioi (0 : ℝ), μH[d] (closedBall o' r) / ENNReal.ofReal r ^ d := by
  suffices key : ∀ p q : X, ⨅ r : Ioi (0 : ℝ), μH[d] (closedBall p r) / ENNReal.ofReal r ^ d ≤
      ⨅ r : Ioi (0 : ℝ), μH[d] (closedBall q r) / ENNReal.ofReal r ^ d from
    le_antisymm (key o o') (key o' o)
  intro p q
  set D := dist p q
  have hfac : Tendsto (fun r => ENNReal.ofReal ((r + D) / r) ^ d) atTop (𝓝 1) := by
    have : Tendsto (fun r : ℝ => 1 + D / r) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_const_nhds.div_atTop tendsto_id)
    have h1 := ((ENNReal.continuous_rpow_const (y := d)).tendsto _).comp
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp this)
    simp only [ENNReal.ofReal_one, ENNReal.one_rpow] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    simp only [Function.comp_apply]
    rw [add_div, div_self hr.ne']
  have hq := ENNReal.Tendsto.mul hfac (Or.inl one_ne_zero)
    ((hX.tendsto_volumeRatio_iInf q hd).comp (tendsto_atTop_add_const_right atTop D tendsto_id))
    (Or.inr ENNReal.one_ne_top)
  rw [one_mul] at hq
  refine le_of_tendsto_of_tendsto (hX.tendsto_volumeRatio_iInf p hd) hq ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  simp only [Function.comp_apply, id]
  calc μH[d] (closedBall p r) / ENNReal.ofReal r ^ d
      ≤ μH[d] (closedBall q (r + D)) / ENNReal.ofReal r ^ d :=
        ENNReal.div_le_div_right (measure_mono (closedBall_subset_closedBall' le_rfl)) _
    _ = _ := by
        have hrD : 0 < r + D := add_pos_of_pos_of_nonneg hr dist_nonneg
        rw [ENNReal.ofReal_div_of_pos hr, ENNReal.div_rpow_of_nonneg _ _ hd,
          ← ENNReal.mul_div_right_comm, mul_comm, ENNReal.div_mul_cancel
            (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hrD) ENNReal.ofReal_ne_top).ne'
            (ENNReal.rpow_ne_top_of_nonneg hd ENNReal.ofReal_ne_top)]

end LocalModels
