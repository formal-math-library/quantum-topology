/-
The scale of a collapsed space.
-/
import Canon.Lemmas.Riemannian.Geometrisation.AlmostGeometric
import Canon.Lemmas.Riemannian.Geometrisation.CollapseCover.Riemannian
import Canon.Lemmas.Riemannian.VolumeComparison.Volume

/-!
# A slowly varying scale of collapse

Let every point `y` of a space with a measure have a radius `ρ y ≤ 1` whose ball has measure at
most `η (ρ y) ^ 3`, and balls of arbitrarily small radius with measure at least `w t ^ 3`.  Call
`s ≤ ρ z` admissible at `z` if the ball has measure at least `w s ^ 3`; then the supremum of
`s - dist y z / 16` varies slowly, is small against `ρ y`, gives a thin ball at `y` and is
comparable with an admissible radius at a nearby centre, provided that an admissible radius keeps
the balls at nearby points thick at all smaller scales.

Route: the supremum of the regularised radii; its largeness would contradict thinness.

* `CollapseCover.exists_scale`: the scale.
* `Geometrisation.exists_collapse_scale`: the scale of metrics that are thin everywhere at a high
  level, with doubling and thinness as the cover wants them and the anchors for limits.
-/

open Bundle Set MeasureTheory
open scoped Manifold ContDiff Topology

namespace CollapseCover

/-- **The scale of a collapsed space.** -/
theorem exists_scale {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {w w' ε η : ℝ} (hw : 0 < w) (hε : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hηw' : η < w') (hηw : η < w * (ε / 4) ^ 3) {ρ : X → ℝ} (hρ : ∀ y, ρ y ∈ Ioc 0 1)
    (hthin : ∀ y, μ.real (Metric.ball y (ρ y)) ≤ η * ρ y ^ 3)
    (hsmall : ∀ y, ∀ a > 0, ∃ t ∈ Ioc 0 a, w * t ^ 3 ≤ μ.real (Metric.ball y t))
    (hpersist : ∀ y z s, s ∈ Ioc 0 (ε * ρ z) → w * s ^ 3 ≤ μ.real (Metric.ball z s) →
      dist y z ≤ 16 * s → ∀ t ∈ Ioc 0 (20 * s), w' * t ^ 3 ≤ μ.real (Metric.ball y t)) :
    ∃ r : X → ℝ, (∀ y, 0 < r y) ∧ (∀ y z, |r y - r z| ≤ dist y z / 16) ∧ ∀ y,
      r y ≤ ε * ρ y ∧ μ.real (Metric.ball y (4 * r y)) ≤ 64 * w * r y ^ 3 ∧
      ∃ z s, s ∈ Ioc 0 (ε * ρ z) ∧ dist y z ≤ 16 * s ∧ r y ≤ 2 * s ∧
        w * s ^ 3 ≤ μ.real (Metric.ball z s) := by
  let A : X → Set ℝ := fun z => {s | s ∈ Ioc 0 (ρ z) ∧ w * s ^ 3 ≤ μ.real (Metric.ball z s)}
  -- admissible radii are small against `ρ`
  have hAε : ∀ z, ∀ s ∈ A z, s ≤ ε * ρ z := fun z s hs => by
    by_contra! h
    have h0 : 0 < ε * ρ z := mul_pos hε (hρ z).1
    have h1 : w * (ε / 4) ^ 3 * ρ z ^ 3 ≤ η * ρ z ^ 3 :=
      calc w * (ε / 4) ^ 3 * ρ z ^ 3 = w * (ε * ρ z / 4) ^ 3 := by ring
        _ ≤ w * s ^ 3 := by gcongr; linarith
        _ ≤ η * ρ z ^ 3 := hs.2.trans ((measureReal_mono (Metric.ball_subset_ball hs.1.2)).trans (hthin z))
    exact hηw.not_ge (le_of_mul_le_mul_right h1 (pow_pos (hρ z).1 3))
  let S : X → Set ℝ := fun y => {a | ∃ z, ∃ s ∈ A z, a = s - dist y z / 16}
  have hSne : ∀ y, ∃ a ∈ S y, 0 < a := fun y => by
    obtain ⟨t, ht, hμ⟩ := hsmall y (ρ y) (hρ y).1
    exact ⟨t, ⟨y, t, ⟨ht, hμ⟩, by simp⟩, ht.1⟩
  have hbdd : ∀ y, BddAbove (S y) := fun y => ⟨1, by
    rintro _ ⟨z, s, hs, rfl⟩
    linarith [hs.1.2, (hρ z).2, dist_nonneg (x := y) (y := z)]⟩
  have hne : ∀ y, (S y).Nonempty := fun y => (hSne y).imp fun a ha => ha.1
  set r : X → ℝ := fun y => sSup (S y)
  have hr : ∀ y, 0 < r y := fun y => by
    obtain ⟨a, ha, ha0⟩ := hSne y
    exact ha0.trans_le (le_csSup (hbdd y) ha)
  have hlip : ∀ y z, r y ≤ r z + dist y z / 16 := fun y z => csSup_le (hne y) <| by
    rintro _ ⟨x, s, hs, rfl⟩
    linarith [le_csSup (hbdd z) ⟨x, s, hs, rfl⟩, dist_triangle_left z x y, dist_comm y z]
  have hanchor : ∀ y, ∃ z s, s ∈ A z ∧ dist y z ≤ 16 * s ∧ r y ≤ 2 * s := fun y => by
    obtain ⟨_, ⟨z, s, hs, rfl⟩, has⟩ := exists_lt_of_lt_csSup (hne y) (half_lt_self (hr y))
    exact ⟨z, s, hs, by linarith [hr y], by linarith [dist_nonneg (x := y) (y := z)]⟩
  -- the scale is small against `ρ`
  have hrρ : ∀ y, r y ≤ ε * ρ y / 2 := fun y => by
    obtain ⟨z, s, hs, hd, hrs⟩ := hanchor y
    have hbig : 20 * s < ρ y := by
      by_contra! h
      have h1 := (hpersist y z s ⟨hs.1.1, hAε z s hs⟩ hs.2 hd (ρ y) ⟨(hρ y).1, h⟩).trans (hthin y)
      exact hηw'.not_ge (le_of_mul_le_mul_right h1 (pow_pos (hρ y).1 3))
    have h2 : w * s ^ 3 ≤ η * ρ y ^ 3 := hs.2.trans ((measureReal_mono
      (Metric.ball_subset_ball' (by linarith [dist_comm y z, hs.1.1]))).trans (hthin y))
    have h3 : w * s ^ 3 < w * (ε * ρ y / 4) ^ 3 := h2.trans_lt <| by
      calc η * ρ y ^ 3 < w * (ε / 4) ^ 3 * ρ y ^ 3 :=
            mul_lt_mul_of_pos_right hηw (pow_pos (hρ y).1 3)
        _ = w * (ε * ρ y / 4) ^ 3 := by ring
    have h4 : s < ε * ρ y / 4 :=
      lt_of_pow_lt_pow_left₀ 3 (by have := (hρ y).1; positivity) (lt_of_mul_lt_mul_left h3 hw.le)
    linarith
  refine ⟨r, hr, fun y z => abs_sub_le_iff.2 ⟨by linarith [hlip y z],
    by linarith [hlip z y, dist_comm y z]⟩, fun y => ⟨?_, ?_, ?_⟩⟩
  · linarith [hrρ y, hr y]
  · by_contra! h
    have hle : ε * ρ y ≤ 1 / 2 * ρ y := mul_le_mul_of_nonneg_right hε1 (hρ y).1.le
    have h4 : 4 * r y ∈ A y :=
      ⟨⟨by linarith [hr y], by linarith [hrρ y]⟩, le_of_eq_of_le (by ring) h.le⟩
    have h5 : 4 * r y - dist y y / 16 ≤ r y := le_csSup (hbdd y) ⟨y, _, h4, rfl⟩
    rw [dist_self] at h5
    linarith [hr y]
  · obtain ⟨z, s, hs, hd, hrs⟩ := hanchor y
    exact ⟨z, s, ⟨hs.1.1, hAε z s hs⟩, hd, hrs, hs.2⟩

end CollapseCover

namespace Geometrisation

open Riemannian

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [MeasurableSpace M] [BorelSpace M]

/-- A lower bound of the curvature on a ball compares its volume with that of smaller balls. -/
theorem volume_real_ball_le_mul_of_curvature (g : ContMDiffRiemannianMetric (𝓡 3) ∞
      (EuclideanSpace ℝ (Fin 3)) (fun x : M => TangentSpace (𝓡 3) x)) {y : M} {R ρ t : ℝ}
    (hR : 0 < R) (hρ : 0 < ρ) (hRρ : R ≤ ρ)
    (hK : CurvatureMemOn g (Riemannian.ball g y (3 * R)) (Ici (-(ρ ^ 2)⁻¹))) (ht : t ∈ Ioc 0 R) :
    (Riemannian.volumeMeasure g).real (Riemannian.ball g y R) ≤
      (3 * Real.exp 2 * R / t) ^ 3 *
        (Riemannian.volumeMeasure g).real (Riemannian.ball g y t) := by
  have hmain := volume_real_ball_le_of_sectional_ge g (p := y) (k := (ρ ^ 2)⁻¹) (R := R)
    (by positivity) (fun e he z hz hzm u v huv => by
      have := hK _ (Riemannian.ball_subset_ball g y (by linarith) hzm) e he (e.map_target hz) u v huv
      rwa [e.right_inv hz] at this) (t := t / R) ⟨div_pos ht.1 hR, (div_le_one hR).2 ht.2⟩
  rw [div_mul_cancel₀ t hR.ne'] at hmain
  refine hmain.trans (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg)
  rw [div_div_eq_mul_div]
  have h1 : (ρ ^ 2)⁻¹ * R ^ 2 ≤ 1 := by
    rw [inv_mul_le_one₀ (by positivity)]
    exact pow_le_pow_left₀ hR.le hRρ 2
  have : 0 < t := ht.1
  gcongr
  linarith

/-- **The scale of collapse.** There is a constant `C` such that for every `δ` some `w` has the
following property: a metric that is thin everywhere at a high level has a slowly varying scale
`r`, at which balls double by at most `C` and have volume at most `δ r³`, and each point lies
within `17 s` of a centre `z` with `r ≤ 2 s`, a ball of radius `s ≤ ε` and volume at least `w s³`,
and curvature almost non-negative at the scale `s` on the ball of radius `s / ε`. -/
theorem exists_collapse_scale : ∃ C : ℝ, ∀ δ > (0 : ℝ), ∃ w > (0 : ℝ), ∀ ε ∈ Ioc (0 : ℝ) 1,
    ∃ N : ℕ, ∀ n ≥ N, ∀ (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)), (∀ x, IsThinAt g n x) →
    ∃ r : M → ℝ, (∀ y, 0 < r y) ∧
      (∀ (y z : M) (a : ℝ), z ∈ Riemannian.ball g y a → |r y - r z| ≤ a / 16) ∧
      (∀ y, (Riemannian.volumeMeasure g).real (Riemannian.ball g y (21 * r y)) ≤
        C * (Riemannian.volumeMeasure g).real (Riemannian.ball g y (r y / 4))) ∧
      (∀ y, (Riemannian.volumeMeasure g).real (Riemannian.ball g y (4 * r y)) ≤ δ * r y ^ 3) ∧
      ∀ y, ∃ z s, s ∈ Ioc 0 ε ∧ r y ≤ 2 * s ∧ y ∈ Riemannian.ball g z (17 * s) ∧
        CurvatureMemOn g (Riemannian.ball g z (s / ε)) (Ici (-(ε / s) ^ 2)) ∧
        w * s ^ 3 ≤ (Riemannian.volumeMeasure g).real (Riemannian.ball g z s) := by
  refine ⟨(3 * Real.exp 2 * 84) ^ 3, fun δ hδ => ?_⟩
  set c₀ : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)).toReal / 16
  have hc₀ : 0 < c₀ := by
    have : 0 < (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)).toReal :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
    positivity
  set w := min (δ / 64) c₀ with hwdef
  have hw : 0 < w := lt_min (by positivity) hc₀
  refine ⟨w, hw, fun ε hε => ?_⟩
  set w' := w / (3 * Real.exp 2 * 20) ^ 3 with hw'
  set e' := min ε (1 / 100)
  have he' : 0 < e' := lt_min hε.1 (by norm_num)
  have he'1 : e' ≤ 1 / 100 := min_le_right _ _
  obtain ⟨N, hN⟩ := exists_nat_gt (max (1 / w') (1 / (w * (e' / 4) ^ 3)))
  refine ⟨N, fun n hn g hg => ?_⟩
  choose ρ hρ hρK hρvol using hg
  obtain ⟨m, hm, hd⟩ := exists_metricSpace g
  let m' : MetricSpace M := m.replaceTopology hm.symm
  have := isFiniteMeasure_volumeMeasure g
  have hball : ∀ x a, Riemannian.ball g x a = Metric.ball x a := ball_eq_metricBall hd
  have hn1 : max (1 / w') (1 / (w * (e' / 4) ^ 3)) < n + 1 :=
    hN.trans_le (le_trans (Nat.cast_le.2 hn) (by linarith))
  have hw'0 : 0 < w' := by positivity
  obtain ⟨r, hr, hlip, hprop⟩ := CollapseCover.exists_scale (Riemannian.volumeMeasure g) (w := w)
    (w' := w') (ε := e') (η := 1 / (n + 1)) hw he' (he'1.trans (by norm_num))
    ((one_div_lt (by positivity) hw'0).2 (lt_of_le_of_lt (le_max_left _ _) hn1))
    ((one_div_lt (by positivity) (by positivity)).2 (lt_of_le_of_lt (le_max_right _ _) hn1))
    hρ (fun y => by rw [← hball]; exact (hρvol y).trans_eq (by ring))
    (fun y a ha => by
      obtain ⟨t, ht, h⟩ := CollapseCover.exists_mul_pow_le_volume_ball g y ha
      refine ⟨t, ht, ?_⟩
      rw [hball] at h
      refine le_trans ?_ (ENNReal.toReal_mono (measure_ne_top _ _) h)
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg ht.1.le 3), ENNReal.toReal_mul]
      norm_num
      linarith [mul_le_mul_of_nonneg_right (min_le_right (δ / 64) c₀) (pow_nonneg ht.1.le 3),
        show c₀ * t ^ 3 =
            t ^ 3 * (1 / 16 * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)).toReal) by
          simp only [c₀]; ring])
    fun y z s hs hws hd' t ht => by
      have h100 : 100 * s ≤ ρ z := by
        linarith [hs.2, mul_le_mul_of_nonneg_right he'1 (hρ z).1.le]
      have hsub : Riemannian.ball g y (3 * (20 * s)) ⊆ Riemannian.ball g z (ρ z) := by
        rw [hball, hball]
        exact Metric.ball_subset_ball' (by linarith [hs.1])
      have h := volume_real_ball_le_mul_of_curvature g (by linarith [hs.1]) (hρ z).1
        (by linarith [hs.1]) (fun x hx => hρK z x (hsub hx)) ht
      rw [hball, hball] at h
      have hbig : w * s ^ 3 ≤ (Riemannian.volumeMeasure g).real (Metric.ball y (20 * s)) :=
        hws.trans (measureReal_mono (Metric.ball_subset_ball'
          (by linarith [dist_comm y z, hs.1])))
      refine le_of_eq_of_le ?_ ((div_le_iff₀' (by have := ht.1; have := hs.1; positivity)).2
        (hbig.trans h))
      have := ht.1.ne'
      have := hs.1.ne'
      rw [hw']
      field_simp
  refine ⟨r, hr, fun y z a hz => (hlip y z).trans ?_, fun y => ?_, fun y => ?_, fun y => ?_⟩
  · rw [hball, Metric.mem_ball'] at hz
    linarith
  · have hry : 100 * r y ≤ ρ y := by
      linarith [(hprop y).1, mul_le_mul_of_nonneg_right he'1 (hρ y).1.le]
    have hsub : Riemannian.ball g y (3 * (21 * r y)) ⊆ Riemannian.ball g y (ρ y) := by
      rw [hball, hball]
      exact Metric.ball_subset_ball (by linarith [hr y])
    have h := volume_real_ball_le_mul_of_curvature g (t := r y / 4) (by linarith [hr y])
      (hρ y).1 (by linarith [hr y]) (fun x hx => hρK y x (hsub hx))
      ⟨by linarith [hr y], by linarith [hr y]⟩
    refine h.trans_eq ?_
    have := (hr y).ne'
    congr 1
    field_simp
    ring
  · rw [hball]
    refine (hprop y).2.1.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (hr y).le 3))
    linarith [min_le_left (δ / 64) c₀]
  · obtain ⟨z, s, hs, hd', hrs, hws⟩ := (hprop y).2.2
    have hsε : s ≤ ε * ρ z := hs.2.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (hρ z).1.le)
    refine ⟨z, s, ⟨hs.1, hsε.trans (mul_le_of_le_one_right hε.1.le (hρ z).2)⟩, hrs, ?_,
      fun x hx e he hxe u v huv => ?_, by rw [hball]; exact hws⟩
    · rw [hball, Metric.mem_ball]
      linarith [hs.1]
    · have hsρ : s / ε ≤ ρ z := (div_le_iff₀' hε.1).2 hsε
      rw [hball, Metric.mem_ball] at hx
      have h := hρK z x (by rw [hball, Metric.mem_ball]; exact hx.trans_le hsρ) e he hxe u v huv
      rw [mem_Ici] at h ⊢
      refine le_trans (neg_le_neg ?_) h
      rw [← inv_pow]
      refine pow_le_pow_left₀ (inv_nonneg.2 (hρ z).1.le) ?_ 2
      rw [inv_le_comm₀ (hρ z).1 (div_pos hε.1 hs.1), inv_div]
      exact hsρ

end Geometrisation
