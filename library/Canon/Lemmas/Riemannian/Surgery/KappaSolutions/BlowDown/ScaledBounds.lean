/-
Bounded geometry of a kappa solution about a point with bounded curvature at the last time.
-/
import Canon.Lemmas.Riemannian.Coordinate.CurvatureSquare
import Canon.Lemmas.Riemannian.Geometrisation.HopfRinow
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.OfFlow
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SurfaceSlices.Harnack
import Canon.Lemmas.Riemannian.Surgery.Shi.BallEstimate

/-!
# Bounded geometry from a curvature bound at the last time

As the scalar curvature of a kappa solution increases in time and the balls shrink, a bound of `R`
on a ball of time `0` is one on the balls of all earlier times.  So Shi's estimates bound all
derivatives of the curvature about the centre at all times, and the noncollapsing bounds the
volume of small balls from below.

* `Riemannian.KappaSolutions.exists_derivSq_le_of_scal_le`: the derivatives.
* `Riemannian.KappaSolutions.IsKappaSolution.volume_le_of_scal_le`: the volume.
-/

open Bundle Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

set_option maxSynthPendingDepth 3

namespace Riemannian

namespace KappaSolutions

/-- With nonnegative curvature in dimension three a bound of `R` is one of `|Rm|²`. -/
theorem HasNonnegSectionalCurvature.derivSq_zero_le {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)} (h : HasNonnegSectionalCurvature g) {x : M} {A : ℝ}
    (hx : Global.scal g x ≤ A) : Global.derivSq g 0 x ≤ 3 * A ^ 2 := by
  have h1 : √(Global.derivSq g 0 x) ≤ √3 * A :=
    (Global.curvatureNorm_eq_sqrt_derivSq_zero g x).symm.trans_le
      ((h.curvatureNorm_le x).trans (mul_le_mul_of_nonneg_left hx (Real.sqrt_nonneg _)))
  calc Global.derivSq g 0 x = √(Global.derivSq g 0 x) ^ 2 :=
        (Real.sq_sqrt (Global.derivSq_nonneg _ _ _)).symm
    _ ≤ (√3 * A) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    _ = 3 * A ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

/-- **All derivatives of the curvature at all times.** The constants depend only on the bound `A`
of the scalar curvature on the ball of radius `2` of time `0`. -/
theorem exists_derivSq_le_of_scal_le (A : ℝ) :
    ∃ C : ℕ → ℝ, ∀ {M : Type*} [TopologicalSpace M] [T2Space M] [PreconnectedSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
      [BorelSpace M] {κ : ℝ}
      {g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : M => TangentSpace (𝓡 3) x)}, IsKappaSolution κ g →
      ∀ p : M, (∀ x ∈ ball (g 0) p 2, Global.scal (g 0) x ≤ A) →
        ∀ t ≤ 0, ∀ x ∈ ball (g 0) p 1, ∀ m, Global.derivSq (g t) m x ≤ C m := by
  choose C hC using fun m => Shi.exists_derivSq_le_ball 3 (3 * A ^ 2) (τ := 1) (r₀ := 1 / 4)
    (R := 1 / 2) one_pos (by norm_num) (by norm_num) m
  refine ⟨C, fun {M} _ _ _ _ _ _ _ κ g h p hA t ht x hx m => ?_⟩
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) := ⟨(g 0).toRiemannianMetric⟩
  set K := {y | Manifold.riemannianEDist (𝓡 3) p y ≤ ENNReal.ofReal (3 / 2)}
  have hK : IsCompact K := isCompact_setOf_riemannianEDist_le (g 0) (h.isComplete 0 le_rfl) p _
  have hflow : IsRicciFlowOn g (Icc (t - 1) (t - 1 + 1)) :=
    h.flow.mono (fun s hs => by rw [mem_Iic]; linarith [hs.2]) ordConnected_Icc
      ⟨t - 1, ⟨le_rfl, by linarith⟩, t - 1 + 1, ⟨by linarith, le_rfl⟩, by linarith⟩
  have hball : ∀ s ∈ Icc (t - 1) (t - 1 + 1), ball (g s) x (1 / 2) ⊆ K := fun s hs y hy => by
    have hy' : Manifold.riemannianEDist (𝓡 3) x y < ENNReal.ofReal (1 / 2) :=
      h.ball_subset (show s ≤ 0 by linarith [hs.2]) le_rfl x _ hy
    refine Manifold.riemannianEDist_triangle.trans ((add_le_add hx.le hy'.le).trans ?_)
    rw [← ENNReal.ofReal_add zero_le_one (by norm_num)]
    norm_num
  have hxb : x ∈ ball (g (t - 1 + 1)) x (1 / 4) := by
    let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) :=
      ⟨(g (t - 1 + 1)).toRiemannianMetric⟩
    show Manifold.riemannianEDist (𝓡 3) x x < ENNReal.ofReal (1 / 4)
    rw [Manifold.riemannianEDist_self, ENNReal.ofReal_pos]
    norm_num
  have := hC m g (t - 1) x K hflow hK hball (fun s hs y hy =>
    (h.nonneg s (by linarith [hs.2])).derivSq_zero_le
      ((h.monotoneOn_scal_of_le_three le_rfl y (mem_Iic.2 (by linarith [hs.2])) (mem_Iic.2 le_rfl)
        (by linarith [hs.2])).trans (hA y (lt_of_le_of_lt hy
          ((ENNReal.ofReal_lt_ofReal_iff two_pos).2 (by norm_num)))))) m le_rfl x hxb
  simpa using this

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] {κ : ℝ}
  {g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}

/-- **Small balls have volume from below.** -/
theorem IsKappaSolution.volume_le_of_scal_le (h : IsKappaSolution κ g) {p : M} {r A : ℝ}
    (hr : 0 < r) (hA : ∀ x ∈ ball (g 0) p r, Global.scal (g 0) x ≤ A)
    (hrA : √3 * A * r ^ 2 ≤ 1) :
    ENNReal.ofReal (κ * r ^ 3) ≤ Riemannian.volumeMeasure (g 0) (ball (g 0) p r) :=
  h.noncollapsed 0 le_rfl p r hr fun y hy => by
    refine ((h.nonneg 0 le_rfl).curvatureNorm_le y).trans ?_
    rw [← one_div, le_div_iff₀ (by positivity)]
    exact le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hA y hy) (Real.sqrt_nonneg _)) (sq_nonneg r)) hrA

end KappaSolutions

end Riemannian
