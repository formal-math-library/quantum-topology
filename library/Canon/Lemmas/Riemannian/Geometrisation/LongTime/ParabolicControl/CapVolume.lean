/-
Large balls about the tips of surgery caps have small volume.
-/
import Canon.Lemmas.Riemannian.Geometrisation.AlmostIsometricBall
import Canon.Lemmas.Riemannian.Geometrisation.HopfRinow
import Canon.Lemmas.Riemannian.Geometrisation.LocalControl.CapBounds
import Canon.Lemmas.Riemannian.Geometrisation.LocalControl.CapCoordinates
import Canon.Lemmas.Riemannian.Global.ImageVolume
import Canon.Lemmas.Riemannian.Global.LocalComparison
import Canon.Lemmas.Riemannian.Surgery.Existence.CapGeometry
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.CapManifold
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.FarVolume

/-!
# The volume of balls about a surgery cap

A surgery cap of small quality ends in a long cylinder, so the ball of radius `D Q^(-1/2)` about a
point of its core has volume of order `D Q^(-3/2)`, a small multiple of the cube of the radius
when `D` is large.

* `Riemannian.StandardCap.exists_lintegral_gramDensity_capCoord_le`: the volume of the cap.
* `Riemannian.Surgery.exists_volume_ball_surgeryCap_lt`: the balls about the core.

Route: the function `log (1 + |x|²) / 2` does not increase the distances of the cap, so the ball is
the image of a bounded set of coordinates.
-/

open scoped Manifold ContDiff Topology ENNReal
open Bundle Set MeasureTheory

noncomputable section

set_option maxSynthPendingDepth 5

namespace Riemannian

open Coord (Space)

namespace StandardCap

/-- The volume of the cap over the coordinate balls grows linearly in the logarithm of the
radius. -/
theorem exists_lintegral_gramDensity_capCoord_le :
    ∃ W b : ℝ, 0 ≤ W ∧ 0 ≤ b ∧ ∀ k : ℕ,
      ∫⁻ y in Metric.closedBall (0 : Space 3) (Real.exp k), gramDensity (capCoord y) ≤
        ENNReal.ofReal (W + k * b) := by
  have hdens : ∀ y : Space 3, gramDensity (capCoord y) =
      ENNReal.ofReal (Coord.volDensity capCoord y) := fun y => rfl
  set v₁ := (volume (Metric.ball (0 : Space 3) 1)).toReal
  have hv' : volume (Metric.ball (0 : Space 3) 1) = ENNReal.ofReal v₁ :=
    (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Space 3) 1).bddAbove_image
    ((Coord.contDiffOn_volDensity isMetricOn_capCoord).continuousOn.mono (subset_univ _))
  set W := max B 0 * v₁
  refine ⟨W, 3 * Real.exp 1 ^ 3 * v₁, by positivity, by positivity, fun k => ?_⟩
  induction k with
  | zero =>
    simp only [Nat.cast_zero, Real.exp_zero, zero_mul, add_zero]
    refine (setLIntegral_mono' measurableSet_closedBall (g := fun _ => ENNReal.ofReal (max B 0))
      fun y hy => (hdens y).trans_le
        (ENNReal.ofReal_le_ofReal ((hB ⟨y, hy, rfl⟩).trans (le_max_left _ _)))).trans
      (le_of_eq ?_)
    rw [setLIntegral_const, Measure.addHaar_closedBall volume (0 : Space 3) zero_le_one, one_pow,
      hv', ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul (le_max_right _ _)]
  | succ k ih =>
    set r := Real.exp k with hr
    have hr1 : 1 ≤ r := Real.one_le_exp (Nat.cast_nonneg k)
    have hsplit : Metric.closedBall (0 : Space 3) (Real.exp (k + 1 : ℕ)) ⊆
        Metric.closedBall 0 r ∪ (Metric.closedBall 0 (r * Real.exp 1) \ Metric.closedBall 0 r) := by
      rw [union_sdiff_self, Nat.cast_succ, Real.exp_add, ← hr]
      exact subset_union_right
    refine ((lintegral_mono_set hsplit).trans (lintegral_union_le _ _ _)).trans ?_
    refine (add_le_add ih ((setLIntegral_mono'
      (measurableSet_closedBall.diff measurableSet_closedBall)
      (g := fun _ => ENNReal.ofReal (3 / r ^ 3)) fun y hy => ?_).trans
      (le_of_eq (setLIntegral_const _ _)))).trans ?_
    · have hy' : r < ‖y‖ := not_le.1 fun h' => hy.2 (mem_closedBall_zero_iff.2 h')
      refine (hdens y).trans_le (ENNReal.ofReal_le_ofReal
        ((volDensity_capCoord_le (hr1.trans hy'.le)).trans ?_))
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_left₀ (zero_le_one.trans hr1) hy'.le 3)
    refine (add_le_add le_rfl (mul_le_mul' le_rfl ((measure_mono sdiff_subset).trans_eq
      (Measure.addHaar_closedBall volume (0 : Space 3) (by positivity))))).trans (le_of_eq ?_)
    rw [finrank_euclideanSpace_fin, hv', ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    push_cast
    field_simp
    ring

/-- On the cap `log (1 + |x|²) / 2` increases at most by the distance. -/
theorem ofReal_abs_radius_sub_le (x y : Space 3) :
    ENNReal.ofReal |radius x - radius y| ≤
      (letI : RiemannianBundle (fun z : Space 3 => TangentSpace (𝓡 3) z) :=
        ⟨(capMetric 3).toRiemannianMetric⟩
      Manifold.riemannianEDist (𝓡 3) x y) := by
  let _ : RiemannianBundle (fun z : Space 3 => TangentSpace (𝓡 3) z) :=
    ⟨(capMetric 3).toRiemannianMetric⟩
  refine ofReal_abs_sub_le_riemannianEDist_of_mfderiv (E := Space 3)
    (contDiff_radius.of_le (by simp)).contMDiff (fun z v => ?_) x y
  rw [enorm_tangentSpace_eq (capMetric 3), mfderiv_eq_fderiv]
  refine ENNReal.ofReal_le_ofReal (Real.abs_le_sqrt ?_)
  exact (sq_fderiv_radius_le z v).trans_eq (one_mul _)

end StandardCap

namespace Surgery

open StandardCap (capMetric capCoord radius)

/-- **Balls about the core of a cap.** For every `v > 0` there is `D` such that on caps of small
quality the ball of radius `D / √Q` about a point of the core has volume less than `v` times the
cube of the radius. -/
theorem exists_volume_ball_surgeryCap_lt {v : ℝ} (hv : 0 < v) :
    ∃ D > 0, ∃ δ₀ > 0, ∀ {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (Space 3) M]
      [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
      (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x))
      {δ Q : ℝ} {ψ : Space 3 → M}, IsSurgeryCap g δ Q ψ → 0 < δ → δ ≤ δ₀ → 0 < Q →
        ∀ y ∈ Metric.closedBall (0 : Space 3) 1,
          Riemannian.volumeMeasure g (Riemannian.ball g (ψ y) (D / √Q)) <
            ENNReal.ofReal (v * (D / √Q) ^ 3) := by
  obtain ⟨W, b, hW, hb, hvol⟩ := StandardCap.exists_lintegral_gramDensity_capCoord_le
  -- the bound `√2³ (W + (2 D + 3) b)` is less than `v D³` for large `D`
  obtain ⟨D, hD1, hD⟩ : ∃ D : ℝ, 1 ≤ D ∧ √2 ^ 3 * (W + (2 * D + 3) * b) < v * D ^ 3 := by
    set E := √2 ^ 3 * (W + 5 * b)
    have hE : 0 ≤ E := by positivity
    refine ⟨E / v + 1, le_add_of_nonneg_left (by positivity), ?_⟩
    set D := E / v + 1
    have hD1 : (1 : ℝ) ≤ D := le_add_of_nonneg_left (by positivity)
    calc √2 ^ 3 * (W + (2 * D + 3) * b) ≤ √2 ^ 3 * ((W + 5 * b) * D) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          nlinarith [mul_le_mul_of_nonneg_left hD1 hW, mul_le_mul_of_nonneg_left hD1 hb]
      _ = E * D := by ring
      _ < v * D * D := by
          refine mul_lt_mul_of_pos_right ?_ (by linarith)
          rw [show v * D = E + v by simp only [D]; field_simp]
          linarith
      _ ≤ v * D ^ 3 := by nlinarith [mul_le_mul_of_nonneg_left hD1 (by positivity : 0 ≤ v * D * D)]
  have hD0 : 0 < D := one_pos.trans_le hD1
  set k : ℕ := ⌈2 * D + 1⌉₊ + 1
  have hk : (k : ℝ) ≤ 2 * D + 3 := by
    simp only [k]
    push_cast
    linarith [Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 2 * D + 1)]
  refine ⟨D, hD0, min 1 ((k : ℝ) + 1)⁻¹, lt_min one_pos (by positivity), ?_⟩
  intro M _ _ _ _ _ _ g δ Q ψ hψ hδ hδ₀ hQ y hy
  have hδ1 : δ ≤ 1 := hδ₀.trans (min_le_left _ _)
  obtain ⟨Φ, hsrc, hcoe, hΦs, -⟩ := hψ.exists_openPartialHomeomorph hδ hδ1 hQ
  have hδk : (k : ℝ) + 1 ≤ δ⁻¹ := by
    rw [le_inv_comm₀ (by positivity) hδ]
    exact hδ₀.trans (min_le_right _ _)
  set Z := Metric.closedBall (0 : Space 3) (Real.exp k)
  -- the sublevel sets of the radius are inside the coordinate balls
  set c := radius y + 2 * D
  set K := {z : Space 3 | radius z ≤ c}
  have hy1 : radius y ≤ 1 / 2 := by
    have h2 : ‖y‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 hy)
    show Real.log (1 + ‖y‖ ^ 2) / 2 ≤ 1 / 2
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + ‖y‖ ^ 2 by positivity)
    linarith
  have hKsub : K ⊆ Metric.ball (0 : Space 3) (Real.exp k) := fun z hz => by
    rw [mem_ball_zero_iff]
    refine (pow_lt_pow_iff_left₀ (norm_nonneg z) (Real.exp_pos _).le two_ne_zero).1 ?_
    have h1 := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (show radius z ≤ c from hz) two_pos.le)
    rw [StandardCap.exp_two_mul_radius] at h1
    have h2 : Real.exp (2 * c) ≤ Real.exp k ^ 2 := by
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      simp only [c, k]
      push_cast
      linarith [Nat.le_ceil (2 * D + 1)]
    linarith
  have hexp : Real.exp k < Real.exp δ⁻¹ := Real.exp_lt_exp.2 (by linarith)
  -- comparison with the cap
  have hcmp : ∀ z ∈ Metric.ball (0 : Space 3) (Real.exp δ⁻¹), ∀ u,
      capCoord z u u / 2 ≤ Q * pullback g ψ z u u ∧ Q * pullback g ψ z u u ≤ 2 * capCoord z u u := by
    intro z hz u
    have h0 := hψ.close 0 (by simpa using inv_nonneg.2 hδ.le) z hz
    rw [norm_iteratedFDeriv_zero, add_zero] at h0
    simpa using StandardCap.half_le_and_le_two_mul_of_close
      (G := fun z => Q • pullback g ψ z) hδ1 h0 u
  -- the ball lies in the image
  have hsub : Riemannian.ball g (ψ y) (D / √Q) ⊆ ψ '' Z := by
    intro z hz
    obtain ⟨q, hq, rfl⟩ := exists_preimage_of_riemannianEDist_lt (Φ := Φ)
      (R := ENNReal.ofReal (√2 * D)) (p := y) (g := capMetric 3) (h := g) hΦs
      (c := (√(2 * Q))⁻¹) (by positivity)
      (fun x hx u => by
        rw [hsrc] at hx
        rw [inv_pow, Real.sq_sqrt (by positivity), Global.comapForm_apply, hcoe,
          inv_mul_le_iff₀ (by positivity)]
        have h1 : capCoord x u u / 2 ≤ Q * pullback g ψ x u u := (hcmp x hx u).1
        show capCoord x u u ≤ 2 * Q * pullback g ψ x u u
        linarith)
      (StandardCap.isCompact_radius_le c)
      (fun x hx => hsrc.symm ▸ Metric.ball_subset_ball hexp.le (hKsub hx))
      (fun x hx => by
        have h1 := (StandardCap.ofReal_abs_radius_sub_le y x).trans_lt hx
        rw [ENNReal.ofReal_lt_ofReal_iff (by positivity), abs_lt] at h1
        show radius x ≤ c
        have h2 : √2 ≤ 2 := by
          rw [Real.sqrt_le_left] <;> norm_num
        simp only [c]
        nlinarith [h1.1])
      (z := z) (by
        rw [← ENNReal.ofReal_mul (by positivity), hcoe, Real.sqrt_mul (by norm_num)]
        refine lt_of_lt_of_eq hz (congrArg ENNReal.ofReal ?_)
        field_simp)
    refine ⟨q, Metric.ball_subset_closedBall (hKsub ?_), congrFun hcoe.symm q⟩
    have h1 := (StandardCap.ofReal_abs_radius_sub_le y q).trans_lt hq
    rw [ENNReal.ofReal_lt_ofReal_iff (by positivity), abs_lt] at h1
    show radius q ≤ c
    have h2 : √2 ≤ 2 := by
      rw [Real.sqrt_le_left] <;> norm_num
    simp only [c]
    nlinarith [h1.1]
  -- its volume
  have hW' : Z ⊆ Metric.ball (0 : Space 3) (Real.exp δ⁻¹) :=
    Metric.closedBall_subset_ball hexp
  refine (measure_mono hsub).trans_lt ?_
  rw [volumeMeasure_image_eq_lintegral_gramDensity Metric.isOpen_ball hψ.contMDiffOn
    (G := pullback g ψ) (fun _ _ _ _ => rfl) measurableSet_closedBall hW' (hψ.injOn.mono hW')]
  have hle : ∀ z ∈ Z, gramDensity (pullback g ψ z) ≤
      ENNReal.ofReal (√(2 / Q) ^ 3) * gramDensity (capCoord z) := fun z hz => by
    refine Global.gramDensity_le_ofReal_mul StandardCap.isMetricOn_capCoord (mem_univ z)
      (fun a b => g.symm (ψ z) _ _) (by positivity)
      (fun a => Global.inner_apply_self_nonneg (h := g) (ψ z) (mfderiv (𝓡 3) (𝓡 3) ψ z a))
      fun a => ?_
    rw [div_mul_eq_mul_div, le_div_iff₀' hQ]
    exact (hcmp z (hW' hz) a).2
  refine (setLIntegral_mono' measurableSet_closedBall hle).trans_lt ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul' le_rfl (hvol k)).trans_lt ?_
  rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_lt_ofReal_iff (by positivity)]
  rw [Real.sqrt_div' _ hQ.le, div_pow, div_pow, div_mul_eq_mul_div, mul_div_assoc']
  refine div_lt_div_of_pos_right ?_ (by positivity)
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (by positivity)) hD
  linarith [mul_le_mul_of_nonneg_right hk hb]

end Surgery

end Riemannian
