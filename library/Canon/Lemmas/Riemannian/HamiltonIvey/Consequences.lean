/-
What Hamilton-Ivey pinching says about the curvature tensor.
-/
import Canon.Lemmas.Riemannian.HamiltonIvey.Pinching
import Canon.Riemannian.CurvatureNorm

/-!
# Consequences of Hamilton-Ivey pinching

* `Riemannian.HamiltonIvey.curvatureNormSq_le_of_defect_le`: upper bounds on every `X` and on
  `|R|` bound the whole curvature tensor of a metric on a domain of `ℝ³`.
* `Riemannian.HamiltonIvey.defectAt_le_curvatureNorm`: every `X` is at most `|Rm|`, so
  `|Rm| ≤ 1` gives pinching at time `0`.
* `Riemannian.HamiltonIvey.IsPinched.defectAt_le`: for every `ε > 0` every `X` of a pinched metric
  is at most `ε max(R, 0)` up to a constant, so negative curvature is negligible where `R` is
  large.
* `Riemannian.HamiltonIvey.IsPinched.curvatureNorm_le`: the scalar curvature of a pinched metric
  controls `|Rm|`.
-/

open scoped Manifold ContDiff
open Matrix
open Bundle
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

namespace Riemannian.HamiltonIvey

/-- If every `X` is at most `K`, then `|Rm|² ≤ 36 (|R| + K)²`. -/
theorem curvatureNormSq_le_of_defect_le
    {g : Coord.Space 3 → Coord.Space 3 →L[ℝ] Coord.Space 3 →L[ℝ] ℝ} {U : Set (Coord.Space 3)}
    {y : Coord.Space 3} (hg : IsMetricOn g U) (hy : y ∈ U) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ w, w ≠ 0 → defect g y w ≤ K) :
    curvatureNormSq g y ≤ 36 * (|Coord.scal g y| + K) ^ 2 := by
  obtain ⟨d, hR, hN, hd⟩ := exists_ricci_eigenvalues hg hy
  rw [ThreeDim.curvatureNormSq_eq hg hy, ← tensorInner_ric_eq_trace hg hy,
    ← Coord.scal_eq_trace hg hy, hN]
  rw [Fin.sum_univ_three] at hR ⊢
  have hp : ∀ p, 2 * d p - Coord.scal g y ≤ K := fun p => by
    obtain ⟨w, hw, hw'⟩ := hd p
    exact hw' ▸ h w hw
  have habs := le_abs_self (Coord.scal g y)
  have habs' := neg_abs_le (Coord.scal g y)
  have hsq : ∀ p, d p ^ 2 ≤ (|Coord.scal g y| + K) ^ 2 * 3 := fun p => by
    have hlo : -(|Coord.scal g y| + K) ≤ d p := by
      fin_cases p <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
        linarith [hp 0, hp 1, hp 2]
    have hhi : d p ≤ |Coord.scal g y| + K := by linarith [hp p]
    nlinarith [mul_nonneg (sub_nonneg.2 hhi) (neg_le_iff_add_nonneg.1 hlo),
      sq_nonneg (|Coord.scal g y| + K)]
  nlinarith [hsq 0, hsq 1, hsq 2, sq_nonneg (Coord.scal g y)]

/-- Every `X` is at most the norm of the curvature tensor. -/
theorem defect_le_sqrt_curvatureNormSq
    {g : Coord.Space 3 → Coord.Space 3 →L[ℝ] Coord.Space 3 →L[ℝ] ℝ} {U : Set (Coord.Space 3)}
    {y : Coord.Space 3} (hg : IsMetricOn g U) (hy : y ∈ U) {w : Fin 3 → ℝ} (hw : w ≠ 0) :
    defect g y w ≤ √(curvatureNormSq g y) := by
  obtain ⟨P, d, hP, hd⟩ := ThreeDim.exists_ricci_frame hg hy
  have h1 := ThreeDim.trace_pow_inv_mul hP hd 1
  rw [pow_one, ← Coord.scal_eq_trace hg hy] at h1
  have h2 := ThreeDim.trace_pow_inv_mul hP hd 2
  rw [ThreeDim.curvatureNormSq_eq hg hy, h2, ← Coord.scal_eq_trace hg hy]
  set u := (P.transpose * Coord.gram g y) *ᵥ w with hu
  have hwu : w = P *ᵥ u := by
    rw [hu, Matrix.mulVec_mulVec, mul_eq_one_comm.1 hP, Matrix.one_mulVec]
  have e : ∀ A : Matrix (Fin 3) (Fin 3) ℝ,
      Coord.form (fun i j => A i j) w w = u ⬝ᵥ (Pᵀ * A * P) *ᵥ u := fun A => by
    have key : ∀ z : Fin 3 → ℝ, (P *ᵥ z) ⬝ᵥ A *ᵥ (P *ᵥ z) = z ⬝ᵥ (Pᵀ * A * P) *ᵥ z := fun z => by
      rw [mulVec_mulVec, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec,
        dotProduct_comm, Matrix.mul_assoc]
    rw [form_eq_dotProduct, ← key, ← hwu]
  set N := √(4 * ∑ i, d i ^ 2 - Coord.scal g y ^ 2)
  have hsum : ∀ q : Fin 3 → ℝ, ∀ p, (2 * q p - (q 0 + q 1 + q 2)) ^ 2 ≤
      4 * (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2) - (q 0 + q 1 + q 2) ^ 2 := fun q p => by
    fin_cases p <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      nlinarith [sq_nonneg (q 0), sq_nonneg (q 1), sq_nonneg (q 2), sq_nonneg (q 0 - q 1),
        sq_nonneg (q 0 - q 2), sq_nonneg (q 1 - q 2)]
  simp only [Fin.sum_univ_three, pow_one] at h1
  have hp : ∀ p, 2 * d p - Coord.scal g y ≤ N := fun p => by
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    rw [h1, Fin.sum_univ_three]
    exact hsum d p
  have e2 : Coord.form (fun i j => Coord.gram g y i j) w w = ∑ i, u i ^ 2 := by
    rw [e (Coord.gram g y), hP, Matrix.one_mulVec]
    simp [dotProduct, sq]
  have e3 : Coord.form (fun i j => Coord.ric g i j y) w w = ∑ i, d i * u i ^ 2 := by
    refine (e (Coord.ricMatrix g y)).trans ?_
    rw [hd]
    simp [dotProduct, Matrix.mulVec_diagonal, sq, mul_left_comm]
  have hpos := form_gram_pos hg hy hw
  rw [e2] at hpos
  rw [defect, e2, e3, tsub_le_iff_right, div_le_iff₀ hpos, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith [hp i]) (sq_nonneg _)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {g₀ : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)} {t ε : ℝ}

/-- Every `X` is at most the norm of the curvature tensor. -/
theorem defectAt_le_curvatureNorm (g₀ : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)) (x : M) (v : TangentSpace (𝓡 3) x) (hv : v ≠ 0) :
    defectAt g₀ x v ≤ curvatureNorm g₀ x := by
  have he := chart_mem_atlas (EuclideanSpace ℝ (Fin 3)) x
  have hx := mem_chart_source (EuclideanSpace ℝ (Fin 3)) x
  exact (forall_defectAt_iff g₀ he hx (P := (· ≤ curvatureNorm g₀ x))).2 (fun w hw =>
    defect_le_sqrt_curvatureNormSq (isMetricOn_chartMetric g₀ he)
      ((chartAt (EuclideanSpace ℝ (Fin 3)) x).map_source hx) hw) v hv

/-- A metric with `|Rm| ≤ 1` is pinched at time `0`. -/
theorem isPinched_zero_of_curvatureNorm_le (h : ∀ x, curvatureNorm g₀ x ≤ 1) : IsPinched g₀ 0 :=
  isPinched_zero fun x v hv => (defectAt_le_curvatureNorm g₀ x v hv).trans (h x)

/-- **Negative curvature of a pinched metric is small against the scalar curvature:** for every
`ε > 0` every `X` is at most `ε max(R, 0)` or at most `exp (3 + 1/ε) / (1 + t)`. -/
theorem IsPinched.defectAt_le (h : IsPinched g₀ t) (ht : 0 ≤ t) (hε : 0 < ε) (x : M)
    (v : TangentSpace (𝓡 3) x) (hv : v ≠ 0) :
    defectAt g₀ x v ≤ ε * max (Global.scal g₀ x) 0 + Real.exp (3 + ε⁻¹) / (1 + t) :=
  le_of_bound_le (by linarith) hε ((h x).2 v hv)

/-- **The scalar curvature of a pinched metric controls the curvature tensor.** -/
theorem IsPinched.curvatureNorm_le (h : IsPinched g₀ t) (ht : 0 ≤ t) (x : M) :
    curvatureNorm g₀ x ≤ 12 * |Global.scal g₀ x| + 6 * (Real.exp 4 / (1 + t)) := by
  have he := chart_mem_atlas (EuclideanSpace ℝ (Fin 3)) x
  have hx := mem_chart_source (EuclideanSpace ℝ (Fin 3)) x
  set e := chartAt (EuclideanSpace ℝ (Fin 3)) x
  have hC : 0 ≤ Real.exp 4 / (1 + t) := div_nonneg (Real.exp_pos 4).le (by linarith)
  have hK : ∀ v : TangentSpace (𝓡 3) x, v ≠ 0 →
      defectAt g₀ x v ≤ |Global.scal g₀ x| + Real.exp 4 / (1 + t) := fun v hv => by
    have := h.defectAt_le ht one_pos x v hv
    rw [one_mul, inv_one, show (3 : ℝ) + 1 = 4 by norm_num] at this
    have := max_le (le_abs_self (Global.scal g₀ x)) (abs_nonneg (Global.scal g₀ x))
    linarith
  have hb := curvatureNormSq_le_of_defect_le (isMetricOn_chartMetric g₀ he) (e.map_source hx)
    (add_nonneg (abs_nonneg _) hC) ((forall_defectAt_iff g₀ he hx (P := (· ≤ _))).1 hK)
  rw [← Global.scal_eq g₀ he hx] at hb
  rw [curvatureNorm]
  refine Real.sqrt_le_iff.2 ⟨by positivity, hb.trans (le_of_eq ?_)⟩
  ring

end Riemannian.HamiltonIvey
