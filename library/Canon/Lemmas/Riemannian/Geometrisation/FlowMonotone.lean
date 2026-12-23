/-
The monotone quantities of a Ricci flow on a closed manifold.
-/
import Canon.Lemmas.Riemannian.Geometrisation.ScalarCurvature
import Canon.Lemmas.Riemannian.Global.Integral
import Canon.Lemmas.Riemannian.PositiveRicci.GlobalScalars
import Canon.Riemannian.RicciFlow

/-!
# Monotonicity along a Ricci flow

For a Ricci flow on a closed manifold of dimension `n`:

* `Riemannian.IsRicciFlowOn.le_deriv_scal`: `(2/n) R² ≤ ∂R/∂t` at the spatial minima;
* `Riemannian.IsRicciFlowOn.neg_div_le_scal`: a bound `R ≥ -n / (2 (t + d))` is kept;
* `Riemannian.IsRicciFlowOn.mul_rpow_volume_le`: `R_min V^{2/n}` does not decrease while `R_min`
  is not positive, given the first variation `V' = -∫ R` of the volume;
* `Riemannian.IsRicciFlowOn.hasConstantCurvature_of_mul_rpow_volume_eq`: in dimension three, when
  it stays the same, the metrics are hyperbolic up to the factor `4 (t + d)`.
-/

open Bundle Set Function MeasureTheory
open scoped Manifold ContDiff Topology

namespace Riemannian

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)} {I : Set ℝ} {a b : ℝ}

/-- At a spatial minimum the scalar curvature of a Ricci flow grows at least like `(2/n) R²`. -/
theorem IsRicciFlowOn.le_deriv_scal (hn : 0 < n) {t : ℝ} {x : M}
    (hmin : ∀ y, Global.scal (g t) x ≤ Global.scal (g t) y) :
    2 / n * Global.scal (g t) x ^ 2 ≤
      Global.lap (g t) (Global.scal (g t)) x + 2 * Global.ricNormSq (g t) x :=
  Global.le_deriv_scal_of_isMin (g t) hn
    ((Global.contMDiff_scal (g t) x).of_le (WithTop.coe_le_coe.2 le_top)) hmin

variable [CompactSpace M]

/-- A bound `R ≥ -n / (2 (t + d))` passes from the initial time of a Ricci flow to all later
times. -/
theorem IsRicciFlowOn.neg_div_le_scal (h : IsRicciFlowOn g (Icc a b)) (hn : 0 < n) {d : ℝ}
    (hd : 0 < a + d) (h0 : ∀ x, -(n : ℝ) / (2 * (a + d)) ≤ Global.scal (g a) x) {t : ℝ}
    (ht : t ∈ Icc a b) (x : M) : -(n : ℝ) / (2 * (t + d)) ≤ Global.scal (g t) x := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have e : ∀ s : ℝ, -1 / (2 / (n : ℝ) * (s + d)) = -(n : ℝ) / (2 * (s + d)) := fun s => by
    rw [div_mul_eq_mul_div, div_div_eq_mul_div]
    ring
  rw [← e]
  exact LongTime.neg_inv_le (c := 2 / (n : ℝ)) (u := fun s => Global.scal (g s)) (u' := fun s y =>
      Global.lap (g s) (Global.scal (g s)) y + 2 * Global.ricNormSq (g s) y)
    (by positivity) hd h.continuousOn_scal
    (fun s hs y => (h.hasDerivWithinAt_scal (Ioc_subset_Icc_self hs) y).mono
      (Icc_subset_Icc_right hs.2))
    (fun s _ y hy => IsRicciFlowOn.le_deriv_scal hn hy) (fun y => (e a).trans_le (h0 y)) ht x

variable [T2Space M] [MeasurableSpace M] [BorelSpace M]

/-- The integral of a continuous function against the volume is at least that of a lower bound. -/
theorem Global.mul_volume_le_integral (g₀ : ContMDiffRiemannianMetric (𝓡 n) ∞
    (EuclideanSpace ℝ (Fin n)) (fun x : M => TangentSpace (𝓡 n) x)) {f : M → ℝ}
    (hf : Continuous f) {m : ℝ} (hm : ∀ x, m ≤ f x) :
    m * (Riemannian.volumeMeasure g₀).real univ ≤ ∫ x, f x ∂(Riemannian.volumeMeasure g₀) := by
  have := isFiniteMeasure_volumeMeasure g₀
  calc m * (Riemannian.volumeMeasure g₀).real univ = ∫ _, m ∂(Riemannian.volumeMeasure g₀) := by
        rw [integral_const, smul_eq_mul, mul_comm]
    _ ≤ _ := integral_mono (integrable_const m) (Global.integrable_of_continuous g₀ hf) hm

/-- A lower bound of a continuous function whose integral against the volume is the least
possible is attained everywhere. -/
theorem Global.eq_of_integral_eq_mul_volume (g₀ : ContMDiffRiemannianMetric (𝓡 n) ∞
    (EuclideanSpace ℝ (Fin n)) (fun x : M => TangentSpace (𝓡 n) x)) {f : M → ℝ}
    (hf : Continuous f) {m : ℝ} (hm : ∀ x, m ≤ f x)
    (heq : ∫ x, f x ∂(Riemannian.volumeMeasure g₀) = m * (Riemannian.volumeMeasure g₀).real univ) (x : M) : f x = m := by
  have := isFiniteMeasure_volumeMeasure g₀
  have := isOpenPosMeasure_volumeMeasure g₀
  by_contra hne
  have hi := Global.integrable_of_continuous g₀ hf
  have h0 : ∫ y, (f y - m) ∂(Riemannian.volumeMeasure g₀) = 0 := by
    rw [integral_sub hi (integrable_const m), heq, integral_const, smul_eq_mul]
    ring
  have hpos : 0 < ∫ y, (f y - m) ∂(Riemannian.volumeMeasure g₀) :=
    (hf.sub continuous_const).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (HasCompactSupport.of_compactSpace _) (fun y => sub_nonneg.2 (hm y))
      (sub_ne_zero.2 hne)
  linarith

/-- Along a Ricci flow on a closed manifold the product `R_min V^{2/n}` does not decrease while
`R_min ≤ 0`, given the first variation `V' = -∫ R` of the volume `V`. -/
theorem IsRicciFlowOn.mul_rpow_volume_le (h : IsRicciFlowOn g (Icc a b)) (hn : 0 < n)
    (hab : a ≤ b) (hVc : ContinuousOn (fun t => (Riemannian.volumeMeasure (g t)).real univ) (Icc a b))
    (hV : ∀ t ∈ Ioo a b, HasDerivAt (fun s => (Riemannian.volumeMeasure (g s)).real univ)
      (-∫ x, Global.scal (g t) x ∂(Riemannian.volumeMeasure (g t))) t)
    {m : ℝ} (hm : m ≤ 0) (h0 : ∀ x, m ≤ Global.scal (g a) x) (x : M) :
    m * (Riemannian.volumeMeasure (g a)).real univ ^ (2 / (n : ℝ)) ≤
      Global.scal (g b) x * (Riemannian.volumeMeasure (g b)).real univ ^ (2 / (n : ℝ)) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine LongTime.mul_rpow_le (u := fun t => Global.scal (g t)) (by positivity) hab
    h.continuousOn_scal
    (fun s hs y => (h.hasDerivWithinAt_scal (Ioc_subset_Icc_self hs) y).mono
      (Icc_subset_Icc_right hs.2))
    (fun s _ y hy => IsRicciFlowOn.le_deriv_scal hn hy) hVc (fun t _ => measureReal_nonneg) hV
    (fun t _ k hk => ?_) hm h0 x
  have := Global.mul_volume_le_integral (g t) (Global.contMDiff_scal (g t)).continuous hk
  linarith

section Dimension3

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [MeasurableSpace M]
  [BorelSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)} {a b : ℝ}

/-- If `R_min V^{2/3}` stays the same along a Ricci flow on a closed three-manifold, each metric in
between has constant curvature `-1 / (4 (t + d))`, where `-3 / (2 (a + d))` is the initial
`R_min`: it is `4 (t + d)` times a hyperbolic metric. -/
theorem IsRicciFlowOn.hasConstantCurvature_of_mul_rpow_volume_eq (h : IsRicciFlowOn g (Icc a b))
    (hVc : ContinuousOn (fun t => (Riemannian.volumeMeasure (g t)).real univ) (Icc a b))
    (hV : ∀ t ∈ Ioo a b, HasDerivAt (fun s => (Riemannian.volumeMeasure (g s)).real univ)
      (-∫ x, Global.scal (g t) x ∂(Riemannian.volumeMeasure (g t))) t)
    {m d : ℝ} (hm : m < 0) (hd : -3 / (2 * (a + d)) = m)
    (h0 : ∀ x, m ≤ Global.scal (g a) x) {x₀ : M}
    (heq : Global.scal (g b) x₀ * (Riemannian.volumeMeasure (g b)).real univ ^ (2 / 3 : ℝ) ≤
      m * (Riemannian.volumeMeasure (g a)).real univ ^ (2 / 3 : ℝ))
    {t : ℝ} (ht : t ∈ Ioo a b) : HasConstantCurvature (g t) (-1 / (4 * (t + d))) := by
  have : Nonempty M := ⟨x₀⟩
  have hVpos : ∀ s, 0 < (Riemannian.volumeMeasure (g s)).real univ := fun s => by
    have := isFiniteMeasure_volumeMeasure (g s)
    exact ENNReal.toReal_pos (volumeMeasure_pos_of_isOpen (g s) isOpen_univ univ_nonempty).ne'
      (measure_ne_top _ _)
  have e : ∀ s : ℝ, -1 / ((2 / 3 : ℝ) * (s + d)) = -3 / (2 * (s + d)) := fun s => by
    rw [div_mul_eq_mul_div, div_div_eq_mul_div]
    ring
  have hu : ∀ s ∈ Ioo a b, ∀ x, Global.scal (g s) x = -3 / (2 * (s + d)) := fun s hs x => by
    rw [← e]
    refine LongTime.eq_of_mul_rpow_eq (u := fun t => Global.scal (g t)) (c := 2 / 3) (by norm_num)
      (hs.1.le.trans hs.2.le) h.continuousOn_scal
      (fun s hs y => (h.hasDerivWithinAt_scal (Ioc_subset_Icc_self hs) y).mono
        (Icc_subset_Icc_right hs.2))
      (fun s _ y hy => ?_) hVc (fun s _ => hVpos s) hV
      (fun s _ k hk => ?_) (fun s _ k hk hVk y => ?_) hm ((e a).trans hd) h0 heq hs x
    · exact_mod_cast IsRicciFlowOn.le_deriv_scal (g := g) (by norm_num : 0 < 3) hy
    · have := Global.mul_volume_le_integral (g s) (Global.contMDiff_scal (g s)).continuous hk
      linarith
    · exact Global.eq_of_integral_eq_mul_volume (g s) (Global.contMDiff_scal (g s)).continuous hk
        (by linarith) y
  have hpos : 0 < a + d := by
    by_contra! h'
    have : 0 ≤ -3 / (2 * (a + d)) := div_nonneg_of_nonpos (by norm_num) (by linarith)
    linarith
  have hne : t + d ≠ 0 := by linarith [ht.1]
  have hmain := hasConstantCurvature_of_scal_eq_riccati (I := Ioo a b) (t := t)
    (isOpen_Ioo.uniqueDiffWithinAt ht) ht (φ := fun s => -3 / (2 * (s + d))) ?_ hu fun x =>
      (h.hasDerivWithinAt_scal (Ioo_subset_Icc_self ht) x).mono Ioo_subset_Icc_self
  · convert hmain using 1
    field_simp
    ring
  · have h1 := (hasDerivAt_const t (-3 : ℝ)).div
      (((hasDerivAt_id' t).add_const d).const_mul 2) (mul_ne_zero two_ne_zero hne)
    refine (h1.congr_deriv ?_).hasDerivWithinAt
    field_simp
    ring

end Dimension3

end Riemannian
