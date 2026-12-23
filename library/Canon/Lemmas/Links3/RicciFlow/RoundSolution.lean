/-
Closed manifolds are noncollapsed; metrics of constant positive curvature on all scales.
-/
import Canon.Lemmas.Riemannian.CompactComplete
import Canon.Lemmas.Riemannian.ConstantCurvatureRicci
import Canon.Lemmas.Riemannian.Entropy.LowerBound
import Canon.Lemmas.Riemannian.Entropy.UpperBound
import Canon.Lemmas.Riemannian.RoundSphere
import Canon.Lemmas.Riemannian.ScaleMetric
import Canon.Published3.RicciFlow.Noncollapsed
import Canon.Published3.Riemannian.CurvatureOperator
import Canon.Published3.Riemannian.CurvatureOperatorAt
import Mathlib.Analysis.Matrix.Order

/-!
# Metrics of constant positive curvature on closed manifolds

* `Published3.RicciFlow.exists_isNoncollapsed`: a metric of a closed manifold is noncollapsed
  below every scale.
* `Published3.RicciFlow.exists_isNoncollapsed_of_constant`: a metric of constant positive curvature
  of a closed manifold is noncollapsed on all scales.
* `Published3.RicciFlow.IsNoncollapsed.scaleMetric`, `isNonnegCurvatureOperator_scaleMetric`: the
  multiples of a metric.
* `Published3.RicciFlow.isNonnegCurvatureOperator_of_constant`: nonnegative constant curvature gives
  a nonnegative curvature operator.
* `Published3.RicciFlow.isRicciFlowOn_Iic_homotheticFlow`, `hasConstantCurvature_homotheticFlow`:
  the shrinking flow of a metric of constant positive curvature.
-/

open scoped Manifold ContDiff
open Bundle MeasureTheory Set

namespace Published3.RicciFlow

open Published3.Riemannian (IsNonnegCurvatureOperator curvatureOperatorAt curvatureQuadraticForm)
open _root_.Riemannian (HasConstantCurvature)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- A metric of a closed manifold is noncollapsed below every scale. -/
theorem exists_isNoncollapsed [T2Space M] [CompactSpace M]
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)) (ρ : ℝ) :
    ∃ κ : ℝ, 0 < κ ∧ IsNoncollapsed g κ ρ := by
  let _ : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    exact ⟨1, one_pos, fun x r hr _ _ => by
      simpa using _root_.Riemannian.one_le_volumeMeasure_ball_of_dim_zero g x hr⟩
  obtain ⟨C, hC⟩ := _root_.Riemannian.Global.exists_le_entropy g hn (ρ ^ 2)
  refine ⟨Real.exp (-C - _root_.Riemannian.Global.entropyUpperConst n), Real.exp_pos _,
    fun x r hr hrρ hRm => ?_⟩
  obtain ⟨τ, hτ, φ, hφ, hpos, h1, hle⟩ :=
    _root_.Riemannian.Global.exists_entropy_le_log g x r hr hRm
  have hlog := (hC τ ⟨hτ.1, hτ.2.trans (by gcongr)⟩ φ hφ hpos h1).trans hle
  set μ := _root_.Riemannian.volumeMeasure g
  have hfin : IsFiniteMeasure μ := _root_.Riemannian.isFiniteMeasure_volumeMeasure g
  have hμ : 0 < (μ (_root_.Riemannian.ball g x r)).toReal :=
    ENNReal.toReal_pos (_root_.Riemannian.volumeMeasure_pos_of_isOpen g
      (_root_.Riemannian.isOpen_ball g x r) ⟨x, _root_.Riemannian.mem_ball_self g x hr⟩).ne'
      (measure_ne_top μ _)
  have hrn : (0 : ℝ) < r ^ n := pow_pos hr n
  have h2 : Real.exp (-C - _root_.Riemannian.Global.entropyUpperConst n) ≤
      (μ (_root_.Riemannian.ball g x r)).toReal / r ^ n :=
    (Real.exp_le_exp.2 (by linarith)).trans (Real.exp_log (div_pos hμ hrn)).le
  rw [le_div_iff₀ hrn] at h2
  exact (ENNReal.ofReal_le_ofReal h2).trans ENNReal.ofReal_toReal_le

variable {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)} {κ c : ℝ}

/-- Noncollapsing is kept when the metric is multiplied by `c > 0` and the scale by `√c`. -/
theorem IsNoncollapsedAt.scaleMetric {v r : ℝ} {x : M} (h : IsNoncollapsedAt g v r x)
    (hc : 0 < c) : IsNoncollapsedAt (_root_.Riemannian.scaleMetric g c) v (√c * r) x := by
  let _ : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  intro hR
  rw [_root_.Riemannian.ball_scaleMetric hc] at hR ⊢
  rw [_root_.Riemannian.volumeMeasure_scaleMetric hc, Measure.smul_apply, smul_eq_mul, mul_pow,
    mul_left_comm, ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul' le_rfl (h fun y hy => ?_)
  have h1 := hR y hy
  rw [_root_.Riemannian.curvatureNorm_scaleMetric hc, mul_pow, Real.sq_sqrt hc.le, mul_inv] at h1
  exact le_of_mul_le_mul_left h1 (inv_pos.2 hc)

/-- A metric that is noncollapsed on all scales is so after multiplication by `c > 0`. -/
theorem IsNoncollapsed.scaleMetric {v : ℝ} (h : ∀ ρ, IsNoncollapsed g v ρ) (hc : 0 < c) (ρ : ℝ) :
    IsNoncollapsed (_root_.Riemannian.scaleMetric g c) v ρ := fun x r hr _ => by
  have hs : 0 < √c := Real.sqrt_pos.2 hc
  have h1 := (h (r / √c) x (r / √c) (div_pos hr hs) le_rfl).scaleMetric hc
  rwa [mul_div_cancel₀ _ hs.ne'] at h1

/-- A metric of constant positive curvature on a closed manifold is noncollapsed on all scales. -/
theorem exists_isNoncollapsed_of_constant [T2Space M] [CompactSpace M] (hn : 2 ≤ n)
    (h : HasConstantCurvature g κ) (hκ : 0 < κ) :
    ∃ v : ℝ, 0 < v ∧ ∀ ρ, IsNoncollapsed g v ρ := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  set B := √(2 * n * (n - 1)) * |κ| with hB
  have hB0 : 0 < B := mul_pos (Real.sqrt_pos.2 (mul_pos (by linarith) (by linarith)))
    (abs_pos.2 hκ.ne')
  obtain ⟨v, hv, hv'⟩ := exists_isNoncollapsed g (√B)⁻¹
  refine ⟨v, hv, fun ρ x r hr _ hR => hv' x r hr ?_ hR⟩
  have h0 := hR x (_root_.Riemannian.mem_ball_self _ x hr)
  rwa [le_inv_comm₀ hr (Real.sqrt_pos.2 hB0), Real.sqrt_le_left (inv_nonneg.2 hr.le), inv_pow, hB,
    ← h.curvatureNorm_eq x]

/-- The curvature operator of `c g` is `c` times that of `g`. -/
theorem isNonnegCurvatureOperator_scaleMetric {x : M}
    (h : IsNonnegCurvatureOperator (curvatureOperatorAt g x)) (hc : 0 < c) :
    IsNonnegCurvatureOperator (curvatureOperatorAt (_root_.Riemannian.scaleMetric g c) x) := by
  have h1 : curvatureOperatorAt (_root_.Riemannian.scaleMetric g c) x =
      fun I => c * curvatureOperatorAt g x I := funext fun I => by
    have hm := _root_.Riemannian.isMetricOn_chartMetric g
      (chart_mem_atlas (EuclideanSpace ℝ (Fin n)) x)
    have hy := (chartAt (EuclideanSpace ℝ (Fin n)) x).map_source (mem_chart_source _ x)
    rw [curvatureOperatorAt, show _root_.Riemannian.AdmitsCompleteMetricWithCurvatureIn.chartMetric
      (_root_.Riemannian.scaleMetric g c).inner (chartAt _ x) = fun y => c •
        _root_.Riemannian.AdmitsCompleteMetricWithCurvatureIn.chartMetric g.inner (chartAt _ x) y
      from funext (_root_.Riemannian.chartMetric_scaleMetric hc _),
      Published3.Riemannian.riemannTensor, hm.curvature_const_smul hy hc]
    rfl
  rw [h1]
  refine ⟨⟨fun i j k l => ?_, fun i j k l => ?_⟩, fun φ hφ => ?_⟩
  · rw [h.antisymm, mul_neg]
  · rw [h.pair_symm]
  · refine (mul_nonneg hc.le (h.nonneg φ hφ)).trans_eq ?_
    simp only [curvatureQuadraticForm, Finset.mul_sum, mul_assoc]

/-- In constant curvature `κ` the curvature operator is `κ (G_jk G_il - G_ik G_jl)`, for the
positive definite matrix `G` of the metric. -/
theorem exists_posDef_curvatureOperatorAt (h : HasConstantCurvature g κ) (x : M) :
    ∃ G : Matrix (Fin n) (Fin n) ℝ, G.PosDef ∧ ∀ i j k l,
      curvatureOperatorAt g x ![i, j, k, l] = κ * (G j k * G i l - G i k * G j l) := by
  have hm := _root_.Riemannian.isMetricOn_chartMetric g
    (chart_mem_atlas (EuclideanSpace ℝ (Fin n)) x)
  have hy := (chartAt (EuclideanSpace ℝ (Fin n)) x).map_source (mem_chart_source _ x)
  have hK := h.at_chartAt x
  set m := _root_.Riemannian.AdmitsCompleteMetricWithCurvatureIn.chartMetric g.inner
    (chartAt (EuclideanSpace ℝ (Fin n)) x)
  set y := chartAt (EuclideanSpace ℝ (Fin n)) x x
  set G : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
    m y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) with hG
  refine ⟨G, .of_dotProduct_mulVec_pos (Matrix.ext fun i j => hm.symm y _ _) fun v hv0 => ?_,
    fun i j k l => ?_⟩
  · have h0 : WithLp.toLp 2 v ≠ 0 := fun h => hv0 (congrArg WithLp.ofLp h)
    have hv : WithLp.toLp 2 v =
        ∑ i, v i • (EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin n)) := by
      ext j
      simp [Pi.single_apply]
    refine (hm.pos y hy _ h0).trans_eq ?_
    conv_lhs => rw [hv]
    simp [dotProduct, Matrix.mulVec, Finset.mul_sum, G, mul_comm, hm.symm y]
  · show m y (_root_.Riemannian.curvature m y (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)) (EuclideanSpace.single l 1) = _
    rw [hm.curvature_eq_of_sectionalCurvature_eq hy hK]
    simp [G]

/-- The quadratic form of `κ (G_jk G_il - G_ik G_jl)` at `φ` is `2 κ` times that of the Kronecker
square of `G`. -/
theorem curvatureQuadraticForm_eq_kronecker {T : (Fin 4 → Fin n) → ℝ}
    {G φ : Matrix (Fin n) (Fin n) ℝ}
    (hT : ∀ i j k l, T ![i, j, k, l] = κ * (G j k * G i l - G i k * G j l))
    (hφ : φ.transpose = -φ) :
    curvatureQuadraticForm T φ = 2 * κ * dotProduct (star fun p : Fin n × Fin n => φ p.1 p.2)
      ((Matrix.kronecker G G).mulVec fun p => φ p.1 p.2) := by
  have hφ' : ∀ i j, φ j i = -φ i j := fun i j => congrFun (congrFun hφ i) j
  have h1 : ∑ i, ∑ j, ∑ k, ∑ l, G i k * G j l * φ i j * φ l k =
      -∑ i, ∑ j, ∑ k, ∑ l, G j k * G i l * φ i j * φ l k := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [hφ' i j]
    ring
  have h2 : curvatureQuadraticForm T φ =
      2 * κ * ∑ i, ∑ j, ∑ k, ∑ l, G j k * G i l * φ i j * φ l k := by
    simp only [curvatureQuadraticForm, hT, mul_sub, sub_mul, Finset.sum_sub_distrib, mul_assoc,
      ← Finset.mul_sum] at h1 ⊢
    rw [h1]
    ring
  rw [h2]
  congr 1
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Finset.mul_sum, Matrix.kronecker]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  simp
  ring

/-- Nonnegative constant curvature gives a nonnegative curvature operator. -/
theorem isNonnegCurvatureOperator_of_constant (h : HasConstantCurvature g κ) (hκ : 0 ≤ κ) (x : M) :
    IsNonnegCurvatureOperator (curvatureOperatorAt g x) := by
  obtain ⟨G, hG, hT⟩ := exists_posDef_curvatureOperatorAt h x
  have hs : ∀ i j, G i j = G j i := fun i j => congrFun (congrFun hG.isHermitian j) i
  refine ⟨⟨fun i j k l => ?_, fun i j k l => ?_⟩, fun φ hφ => ?_⟩
  · rw [hT, hT]
    ring
  · rw [hT, hT, hs l i, hs k j, hs k i, hs l j]
    ring
  · rw [curvatureQuadraticForm_eq_kronecker hT hφ]
    exact mul_nonneg (by positivity)
      ((hG.posSemidef.kronecker hG.posSemidef).dotProduct_mulVec_nonneg _)

/-- In constant positive curvature the quadratic form of the curvature operator is positive. -/
theorem curvatureQuadraticForm_pos_of_constant (h : HasConstantCurvature g κ) (hκ : 0 < κ) (x : M)
    {φ : Matrix (Fin n) (Fin n) ℝ} (hφ : φ.transpose = -φ) (h0 : φ ≠ 0) :
    0 < curvatureQuadraticForm (curvatureOperatorAt g x) φ := by
  obtain ⟨G, hG, hT⟩ := exists_posDef_curvatureOperatorAt h x
  rw [curvatureQuadraticForm_eq_kronecker hT hφ]
  exact mul_pos (by positivity) ((hG.kronecker hG).dotProduct_mulVec_pos fun h1 =>
    h0 (Matrix.ext fun i j => congrFun h1 (i, j)))

/-- The factor of the homothetic flow of constant positive curvature is positive at the times
`t ≤ 0`. -/
theorem homotheticFlow_factor_pos (hn : 2 ≤ n) (hκ : 0 < κ) {t : ℝ} (ht : t ≤ 0) :
    0 < 1 - 2 * ((n : ℝ) - 1) * κ * t := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have : 0 ≤ 2 * ((n : ℝ) - 1) * κ * -t :=
    mul_nonneg (mul_nonneg (by linarith) hκ.le) (neg_nonneg.2 ht)
  linarith

/-- The homothetic flow of a metric of constant positive curvature is an ancient Ricci flow. -/
theorem isRicciFlowOn_Iic_homotheticFlow (hn : 2 ≤ n) (h : HasConstantCurvature g κ) (hκ : 0 < κ) :
    _root_.Riemannian.IsRicciFlowOn (_root_.Riemannian.homotheticFlow g κ) (Iic 0) :=
  _root_.Riemannian.isRicciFlowOn_homotheticFlow h ordConnected_Iic
    ⟨0, self_mem_Iic, -1, by simp, by norm_num⟩ fun _ ht => homotheticFlow_factor_pos hn hκ ht

/-- The homothetic flow of a metric of constant positive curvature has constant positive curvature,
which does not decrease in time. -/
theorem hasConstantCurvature_homotheticFlow (hn : 2 ≤ n) (h : HasConstantCurvature g κ)
    (hκ : 0 < κ) {t : ℝ} (ht : t ≤ 0) :
    ∃ k, 0 < k ∧ k ≤ κ ∧ HasConstantCurvature (_root_.Riemannian.homotheticFlow g κ t) k := by
  have hc := homotheticFlow_factor_pos hn hκ ht
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 0 ≤ 2 * ((n : ℝ) - 1) * κ * -t :=
    mul_nonneg (mul_nonneg (by linarith) hκ.le) (neg_nonneg.2 ht)
  exact ⟨_, div_pos hκ hc, div_le_self hκ.le (by linarith), h.scaleMetric hc⟩

/-- The norm of the curvature tensor of a metric of constant positive curvature is positive. -/
theorem curvatureNorm_pos_of_constant (hn : 2 ≤ n) (h : HasConstantCurvature g κ) (hκ : 0 < κ)
    (x : M) : 0 < _root_.Riemannian.curvatureNorm g x := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [h.curvatureNorm_eq]
  exact mul_pos (Real.sqrt_pos.2 (mul_pos (by linarith) (by linarith))) (abs_pos.2 hκ.ne')

end Published3.RicciFlow
