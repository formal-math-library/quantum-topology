/-
The square of the gradient of a cutoff function of a ball.
-/
import Canon.Lemmas.Riemannian.Cutoff
import Canon.Lemmas.Riemannian.Global.Defs

/-!
# The gradient of the cutoff functions

* `Riemannian.Coord.gradInner_self_le_sq_of_abs_fderiv_le`: `|df(v)| ≤ c |v|` gives
  `|∇f|² ≤ c²`.
* `Riemannian.exists_contMDiff_cutoff_ball_gradInner`: cutoff functions of balls with
  `|∇φ|² ≤ (C / s)²`.
-/

open Bundle Set
open scoped Manifold ContDiff Topology

namespace Riemannian

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)

/-- If the differential of a function is bounded by `c` times the norm of a metric, the square of
its gradient is at most `c²`. -/
theorem Coord.gradInner_self_le_sq_of_abs_fderiv_le {n : ℕ}
    {G : Coord.Space n → Coord.Space n →L[ℝ] Coord.Space n →L[ℝ] ℝ} {U : Set (Coord.Space n)}
    (hG : IsMetricOn G U) {y : Coord.Space n} (hy : y ∈ U) {f : Coord.Space n → ℝ} {c : ℝ}
    (h : ∀ v, |fderiv ℝ f y v| ≤ c * √(G y v v)) : Coord.gradInner G f f y ≤ c ^ 2 := by
  set w : Coord.Space n :=
    ∑ i, (∑ j, Coord.ginv G i j y * Coord.pd j f y) • Coord.vec i with hw
  set P := Coord.gradInner G f f y
  have hfd : fderiv ℝ f y w = P := by
    simp only [hw, P, Coord.gradInner, map_sum, map_smul, smul_eq_mul, Finset.sum_mul, Coord.pd]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hGvec : ∀ k, G y w (Coord.vec k) = Coord.pd k f y := fun k => by
    calc G y w (Coord.vec k)
        = ∑ i, (∑ j, Coord.ginv G i j y * Coord.pd j f y) * Coord.gram G y i k := by
          simp [hw, Coord.gram]
      _ = ∑ j, (∑ i, Coord.ginv G j i y * Coord.gram G y i k) * Coord.pd j f y := by
          simp only [Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
            rw [Coord.ginv_symm hG y i j]
            ring
      _ = Coord.pd k f y := by
          simp [Coord.sum_ginv_mul_gram hG hy]
  have hGw : G y w w = P := by
    conv_lhs => arg 2; rw [hw]
    simp only [map_sum, map_smul, smul_eq_mul, hGvec, P, Coord.gradInner, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hb := h w
  rw [hfd, hGw] at hb
  rcases le_or_gt P 0 with hP | hP
  · exact hP.trans (sq_nonneg c)
  rw [abs_of_pos hP] at hb
  have hs : 0 < √P := Real.sqrt_pos.2 hP
  have hle : √P ≤ c := le_of_mul_le_mul_right (by rw [Real.mul_self_sqrt hP.le]; exact hb) hs
  calc P = √P ^ 2 := (Real.sq_sqrt hP.le).symm
    _ ≤ c ^ 2 := pow_le_pow_left₀ hs.le hle 2

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- **Cutoff functions with a gradient bound.** For every metric `g`, point `x` and `s > 0` with
`B(x, s)` relatively compact a smooth function `φ` with values in `[0, 1]` is `1` on `B(x, s/2)`,
has support in `B(x, s)` and has `|∇φ|² ≤ (C / s)²`, `C = cutoffConst`. -/
theorem exists_contMDiff_cutoff_ball_gradInner_of_isCompact [SigmaCompactSpace M] [T2Space M]
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)) (x : M) {s : ℝ} (hs : 0 < s)
    (hK : IsCompact (closure (ball g x s))) :
    ∃ φ : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ ∧ (∀ p, φ p ∈ Icc 0 1) ∧
      (∀ p ∈ ball g x (s / 2), φ p = 1) ∧ tsupport φ ⊆ ball g x s ∧
      ∀ p, Global.gradInner g φ φ p ≤ (cutoffConst / s) ^ 2 := by
  obtain ⟨φ, hφ, h01, h1, hsupp, hd⟩ := exists_contMDiff_cutoff_ball g x hs hK
  exact ⟨φ, hφ, h01, h1, hsupp, fun p => Coord.gradInner_self_le_sq_of_abs_fderiv_le
    (isMetricOn_chartMetric g (chart_mem_atlas _ p)) (mem_chart_target _ p)
    fun v => hd _ (chart_mem_atlas _ p) _ (mem_chart_target _ p) v⟩

/-- On a closed manifold all balls have cutoff functions with a gradient bound. -/
theorem exists_contMDiff_cutoff_ball_gradInner [CompactSpace M] [T2Space M]
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)) (x : M) {s : ℝ} (hs : 0 < s) :
    ∃ φ : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ ∧ (∀ p, φ p ∈ Icc 0 1) ∧
      (∀ p ∈ ball g x (s / 2), φ p = 1) ∧ tsupport φ ⊆ ball g x s ∧
      ∀ p, Global.gradInner g φ φ p ≤ (cutoffConst / s) ^ 2 := by
  exact exists_contMDiff_cutoff_ball_gradInner_of_isCompact g x hs isClosed_closure.isCompact

end Riemannian
