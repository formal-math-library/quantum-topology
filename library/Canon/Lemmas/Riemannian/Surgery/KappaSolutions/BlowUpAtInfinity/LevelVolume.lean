/-
A split manifold with compact levels has linear volume growth.
-/
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.Factor.PotentialLines
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SliceGeometry
import Canon.Lemmas.Riemannian.Surgery.NonnegCurved.BallVolumeUpper

/-!
# Compact levels exclude positive volume ratio

Under nonnegative curvature a function with unit gradient and a compact level splits the manifold
as a line times a set of finite diameter, so balls of radius `r` are covered by about `2 r` balls
of bounded radius.

* `Riemannian.KappaSolutions.HasNonnegSectionalCurvature.exists_volumeMeasure_lt_of_isCompact`:
  no volume ratio `θ > 0` bounds all balls about a point from below.
-/

open Bundle Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian.KappaSolutions

variable {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)} {φ : M → ℝ}

/-- **Compact levels exclude positive volume ratio.** -/
theorem HasNonnegSectionalCurvature.exists_volumeMeasure_lt_of_isCompact
    (hK : HasNonnegSectionalCurvature g) (hg : IsComplete g)
    (hd : letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
      ∀ x y : M, Manifold.riemannianEDist (𝓡 n) x y = ENNReal.ofReal (dist x y))
    (hn : 2 ≤ n) (hφ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ) (hu : HasUnitGradient g φ)
    (hS : IsCompact {x | φ x = 0}) (p : M) {θ : ℝ} (hθ : 0 < θ) :
    ∃ r : ℝ, 0 < r ∧
      Riemannian.volumeMeasure g (Metric.closedBall p r) < ENNReal.ofReal (θ * r ^ n) := by
  have := properSpace_of_isComplete g hg hd
  have hX := hK.isNonnegCurved hg hd
  obtain ⟨P, hP0, -, hPd, hPs⟩ := hu.exists_splitting hφ hd hX
  obtain ⟨D, hD, hDsub⟩ := hS.isBounded.subset_closedBall_lt 0 (P p)
  choose c hcφ hcP using fun k : ℤ => hPs p k
  set C := euclideanBallBound n * (D + 1) ^ n
  have hC : 0 ≤ C := mul_nonneg (euclideanBallBound_nonneg n) (by positivity)
  -- the cover by balls of bounded radius
  have hcov : ∀ r, 0 ≤ r → Metric.closedBall p r ⊆
      ⋃ k ∈ Finset.Icc ⌊φ p - r⌋ ⌊φ p + r⌋, Metric.closedBall (c k) (D + 1) := fun r hr x hx => by
    have hxp := (hu.abs_sub_le_dist hφ hd x p).trans hx
    rw [abs_le] at hxp
    refine mem_iUnion₂.2 ⟨⌊φ x⌋, Finset.mem_Icc.2 ⟨Int.floor_le_floor (by linarith),
      Int.floor_le_floor (by linarith)⟩, ?_⟩
    have h1 : dist (P x) (P p) ≤ D := hDsub (hP0 x)
    have h2 := hPd x (c ⌊φ x⌋)
    rw [hcφ, hcP] at h2
    have h3 : 0 ≤ φ x - ⌊φ x⌋ := sub_nonneg.2 (Int.floor_le _)
    have h4 : φ x - ⌊φ x⌋ ≤ 1 := (sub_lt_iff_lt_add'.2 (Int.lt_floor_add_one _)).le
    rw [Metric.mem_closedBall]
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    nlinarith [dist_nonneg (x := P x) (y := P p)]
  set r := 4 * C / θ + 1
  have hr : 1 ≤ r := le_add_of_nonneg_left (by positivity)
  refine ⟨r, by linarith, ?_⟩
  have hcard : ((Finset.Icc ⌊φ p - r⌋ ⌊φ p + r⌋).card : ℝ) ≤ 2 * r + 2 := by
    rw [Int.card_Icc]
    have h1 := Int.floor_le (φ p + r)
    have h2 := Int.lt_floor_add_one (φ p - r)
    have h3 : ⌊φ p - r⌋ ≤ ⌊φ p + r⌋ + 1 :=
      (Int.floor_le_floor (by linarith)).trans (Int.le_add_one le_rfl)
    have h4 : (((⌊φ p + r⌋ + 1 - ⌊φ p - r⌋).toNat : ℤ) : ℝ) =
        ((⌊φ p + r⌋ + 1 - ⌊φ p - r⌋ : ℤ) : ℝ) := by
      rw [Int.toNat_of_nonneg (by linarith)]
    push_cast at h4
    linarith
  calc Riemannian.volumeMeasure g (Metric.closedBall p r)
      ≤ ∑ k ∈ Finset.Icc ⌊φ p - r⌋ ⌊φ p + r⌋,
          Riemannian.volumeMeasure g (Metric.closedBall (c k) (D + 1)) :=
        (measure_mono (hcov r (by linarith))).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ _k ∈ Finset.Icc ⌊φ p - r⌋ ⌊φ p + r⌋, ENNReal.ofReal C :=
        Finset.sum_le_sum fun k _ =>
          volumeMeasure_closedBall_le_of_isNonnegCurved g hd hX _ (by linarith)
    _ ≤ ENNReal.ofReal ((2 * r + 2) * C) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcard hC)
    _ < ENNReal.ofReal (θ * r ^ n) := by
        have h4 : 4 * C < θ * r := by
          rw [mul_comm θ, ← div_lt_iff₀ hθ]
          exact lt_add_one _
        have h5 : r * r ≤ r ^ n := by
          rw [← sq]
          exact pow_le_pow_right₀ hr hn
        refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_
        nlinarith [mul_le_mul_of_nonneg_left h5 hθ.le]

end Riemannian.KappaSolutions
