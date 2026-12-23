/-
A scale of collapse enlarged near one ball.
-/
import Canon.Lemmas.Riemannian.Geometrisation.Collapse.Scale

/-!
# Enlarging the scale of collapse near a point

The chosen member of the collapse cover has to contain a tube about a loop of a model, which is
large against the scale `r` at the model's centre `z`.  The maximum of `r y` and
`R - d (y, z) / 16` is again a scale: where it differs from `r` the point is at distance less than
`16 R` from `z`, where the curvature is almost non-negative at the scale `R`, so relative volume
comparison gives doubling and carries thinness from `r` up to the larger radius.

## Main results

* `Geometrisation.exists_enlarged_scale`: the enlarged scale.
-/

open Bundle Set MeasureTheory
open scoped Manifold ContDiff Topology

namespace Geometrisation

open Riemannian

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [MeasurableSpace M] [BorelSpace M]

/-- **An enlarged scale.** There is a constant `C` such that a scale `r` that doubles by `C₀` and
has volumes at most `δ r³` can be enlarged, at the cost of a factor `C` in `δ` and of doubling by
`max C₀ C`, to be at least `R` at a point `z`, provided that on the ball of radius `80 R` around
`z` the curvature is at least `-(80 R)⁻²`; it changes only within `16 R` of `z`. -/
theorem exists_enlarged_scale : ∃ C > (0 : ℝ), ∀ (C₀ δ : ℝ), 0 ≤ δ →
    ∀ (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)) (r : M → ℝ), (∀ y, 0 < r y) →
    (∀ (y z : M) (a : ℝ), z ∈ Riemannian.ball g y a → |r y - r z| ≤ a / 16) →
    (∀ y, (Riemannian.volumeMeasure g).real (Riemannian.ball g y (21 * r y)) ≤
      C₀ * (Riemannian.volumeMeasure g).real (Riemannian.ball g y (r y / 4))) →
    (∀ y, (Riemannian.volumeMeasure g).real (Riemannian.ball g y (4 * r y)) ≤ δ * r y ^ 3) →
    ∀ (z : M) (R : ℝ), 0 < R →
    CurvatureMemOn g (Riemannian.ball g z (80 * R)) (Ici (-((80 * R) ^ 2)⁻¹)) →
    ∃ r' : M → ℝ, (∀ y, r y ≤ r' y) ∧ R ≤ r' z ∧
      (∀ (y x : M) (a : ℝ), x ∈ Riemannian.ball g y a → |r' y - r' x| ≤ a / 16) ∧
      (∀ y, (Riemannian.volumeMeasure g).real (Riemannian.ball g y (21 * r' y)) ≤
        max C₀ C * (Riemannian.volumeMeasure g).real (Riemannian.ball g y (r' y / 4))) ∧
      (∀ y, (Riemannian.volumeMeasure g).real (Riemannian.ball g y (4 * r' y)) ≤
        C * δ * r' y ^ 3) ∧
      ∀ y, r' y = r y ∨ r' y ≤ R ∧ y ∈ Riemannian.ball g z (16 * R) := by
  refine ⟨(3 * Real.exp 2 * 84) ^ 3, by positivity,
    fun C₀ δ hδ g r hr hlip hdouble hthin z R hR hK => ?_⟩
  set C : ℝ := (3 * Real.exp 2 * 84) ^ 3 with hC
  have h1e : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  have hC1 : 1 ≤ C := one_le_pow₀ (by nlinarith)
  obtain ⟨m, hm, hd⟩ := exists_metricSpace g
  let m' : MetricSpace M := m.replaceTopology hm.symm
  have := isFiniteMeasure_volumeMeasure g
  have hball : ∀ x a, Riemannian.ball g x a = Metric.ball x a := ball_eq_metricBall hd
  simp only [hball] at hlip hdouble hthin hK ⊢
  set r' : M → ℝ := fun y => max (r y) (R - dist y z / 16)
  have hcase : ∀ y, r' y = r y ∨ r y ≤ r' y ∧ r' y = R - dist y z / 16 := fun y => by
    rcases le_total (R - dist y z / 16) (r y) with h | h
    · exact Or.inl (max_eq_left h)
    · exact Or.inr ⟨le_max_left _ _, max_eq_right h⟩
  -- comparison at a point where the scale is enlarged
  have hvol : ∀ y, r y ≤ r' y → r' y = R - dist y z / 16 → ∀ a t : ℝ, 0 < a → a ≤ 21 →
      t ∈ Ioc 0 (a * r' y) → (Riemannian.volumeMeasure g).real (Metric.ball y (a * r' y)) ≤
        (3 * Real.exp 2 * (a * r' y) / t) ^ 3 *
          (Riemannian.volumeMeasure g).real (Metric.ball y t) := fun y hry he a t ha ha21 ht => by
    have h0 : 0 < r' y := (hr y).trans_le hry
    have hsub : Metric.ball y (3 * (a * r' y)) ⊆ Metric.ball z (80 * R) :=
      Metric.ball_subset_ball' (by nlinarith [dist_nonneg (x := y) (y := z)])
    have h := volume_real_ball_le_mul_of_curvature g (y := y) (mul_pos ha h0)
      (ρ := 80 * R) (by positivity) (by nlinarith [dist_nonneg (x := y) (y := z)])
      (by rw [hball]; exact fun x hx => hK x (hsub hx)) ht
    rwa [hball, hball] at h
  refine ⟨r', fun y => le_max_left _ _, le_max_of_le_right (by simp), fun y x a hx => ?_,
    fun y => ?_, fun y => ?_, fun y => ?_⟩
  · have h := hlip y x a hx
    rw [Metric.mem_ball'] at hx
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le h ?_)
    rw [show R - dist y z / 16 - (R - dist x z / 16) = (dist x z - dist y z) / 16 by ring, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 16)]
    gcongr
    exact (abs_dist_sub_le x y z).trans (by rw [dist_comm x y]; exact hx.le)
  · rcases hcase y with e | ⟨hle, e⟩
    · rw [e]
      exact (hdouble y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) measureReal_nonneg)
    · have h0 : 0 < r' y := (hr y).trans_le hle
      refine (hvol y hle e 21 (r' y / 4) (by norm_num) le_rfl
        ⟨by linarith, by linarith⟩).trans ?_
      refine mul_le_mul_of_nonneg_right (le_of_eq_of_le ?_ (le_max_right _ _)) measureReal_nonneg
      rw [hC]
      field_simp
      ring
  · rcases hcase y with e | ⟨hle, e⟩
    · rw [e]
      refine (hthin y).trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (hr y).le 3))
      exact le_mul_of_one_le_left hδ hC1
    · have h0 : 0 < r' y := (hr y).trans_le hle
      refine (hvol y hle e 4 (4 * r y) (by norm_num) (by norm_num)
        ⟨by linarith [hr y], by linarith⟩).trans
        ((mul_le_mul_of_nonneg_left (hthin y) (pow_nonneg (div_nonneg
          (mul_nonneg (by positivity) (by linarith)) (by linarith [hr y])) 3)).trans ?_)
      have := (hr y).ne'
      rw [show (3 * Real.exp 2 * (4 * r' y) / (4 * r y)) ^ 3 * (δ * r y ^ 3) =
        (3 * Real.exp 2) ^ 3 * δ * r' y ^ 3 by field_simp]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hδ) (pow_nonneg h0.le 3)
      rw [hC]
      refine pow_le_pow_left₀ (by positivity) ?_ 3
      nlinarith
  · rcases hcase y with e | ⟨hle, e⟩
    · exact Or.inl e
    · refine Or.inr ⟨by linarith [dist_nonneg (x := y) (y := z)], ?_⟩
      rw [Metric.mem_ball]
      linarith [hr y]

end Geometrisation
