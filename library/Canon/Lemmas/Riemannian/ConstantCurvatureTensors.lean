/-
Ricci tensor, curvature norm and scalings of metrics of constant curvature.
-/
import Canon.Lemmas.Riemannian.CurvatureNaturality
import Canon.Riemannian.ConstantCurvature
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# Tensors of metrics of constant curvature

* `Riemannian.IsMetricOn.ricci_eq`, `Riemannian.IsMetricOn.curvatureNormSq_eq`: in coordinates,
  constant curvature `κ` gives `Ric = (n - 1) κ g` and `|Rm|² = 2 n (n - 1) κ²`.
* `Riemannian.HasConstantCurvature.ricciTensor_eq`,
  `Riemannian.HasConstantCurvature.curvatureNorm_eq`: the same on a manifold.
* `Riemannian.scaleMetric g c`: the metric `c g`.
-/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

namespace Riemannian

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)

section Coordinates

variable {n : ℕ}
  {m : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
  {U : Set (EuclideanSpace ℝ (Fin n))} {y : EuclideanSpace ℝ (Fin n)} {κ : ℝ}

/-- Constant curvature `κ` gives `Ric = (n - 1) κ g`. -/
theorem IsMetricOn.ricci_eq (hm : IsMetricOn m U) (hy : y ∈ U)
    (hK : ∀ u v, LinearIndependent ℝ ![u, v] → sectionalCurvature m y u v = κ)
    (v w : EuclideanSpace ℝ (Fin n)) : ricci m y v w = (n - 1) * κ * m y v w := by
  have hv : ∀ i : Fin n, curvature m y (EuclideanSpace.single i 1) v w i =
      κ * m y v w - κ * (v i * m y (EuclideanSpace.single i 1) w) := fun i => by
    rw [hm.curvature_eq_of_sectionalCurvature_eq hy hK]
    simp
    ring
  have hs : ∑ i : Fin n, v i * m y (EuclideanSpace.single i 1) w = m y v w := by
    conv_rhs => rw [← (stdBasis n).sum_repr v]
    simp [map_sum, stdBasis_apply]
  simp only [ricci, hv, Finset.sum_sub_distrib, ← Finset.mul_sum, hs]
  simp
  ring

/-- The inverse of the matrix of a metric: `∑ c, g^{kc} g_{ca} = δ_{ka}`. -/
theorem IsMetricOn.sum_inv_mul (hm : IsMetricOn m U) (hy : y ∈ U) (k a : Fin n) :
    ∑ c, (Matrix.of fun i j => m y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))⁻¹ k c *
      m y (EuclideanSpace.single c 1) (EuclideanSpace.single a 1) =
      if k = a then 1 else 0 := by
  set G : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j => m y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  have hG : G = LinearMap.toMatrix₂ (stdBasis n) (stdBasis n) (bilinLM (m y)) := by
    ext i j
    simp [G, LinearMap.toMatrix₂_apply, stdBasis_apply]
  have hdet : IsUnit G.det := by
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
    intro x₁ x₂ hx
    by_contra hne
    set d := x₁ - x₂ with hd
    have hd0 : G.mulVec d = 0 := by rw [hd, Matrix.mulVec_sub, hx, sub_self]
    set v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 d
    have hv : v ≠ 0 := fun h => hne (sub_eq_zero.1 (congrArg WithLp.ofLp h))
    have h2 := LinearMap.sum_repr_mul_repr_mul (stdBasis n) (stdBasis n) (B := bilinLM (m y)) v v
    have : m y v v = dotProduct d (G.mulVec d) := by
      rw [hG, ← bilinLM_apply, ← h2]
      simp [Finsupp.sum_fintype, dotProduct, Matrix.mulVec, LinearMap.toMatrix₂_apply,
        stdBasis_apply, v, Finset.mul_sum, mul_comm]
    exact (hm.pos y hy v hv).ne' (by rw [this, hd0, dotProduct_zero])
  have := congrFun (congrFun (Matrix.nonsing_inv_mul G hdet) k) a
  simpa [Matrix.mul_apply, Matrix.one_apply, G] using this

/-- Constant curvature `κ` gives `|Rm|² = 2 n (n - 1) κ²`. -/
theorem IsMetricOn.curvatureNormSq_eq (hm : IsMetricOn m U) (hy : y ∈ U)
    (hK : ∀ u v, LinearIndependent ℝ ![u, v] → sectionalCurvature m y u v = κ) :
    curvatureNormSq m y = 2 * n * (n - 1) * κ ^ 2 := by
  set e : Fin n → EuclideanSpace ℝ (Fin n) := fun i => EuclideanSpace.single i 1
  set G : Fin n → Fin n → ℝ := fun i a => m y (e i) (e a)
  set h : Matrix (Fin n) (Fin n) ℝ := (Matrix.of fun i a => m y (e i) (e a))⁻¹ with hh
  have hc : ∀ k a, ∑ c, h k c * G c a = if k = a then 1 else 0 := hm.sum_inv_mul hy
  have hc' : ∀ k a, ∑ c, h k c * G a c = if k = a then 1 else 0 := fun k a => by
    simpa only [G, hm.symm y (e a)] using hc k a
  have inner : ∀ p q r s, ∑ k, ∑ c, h k c * (G p k * G q c * r * s) = G p q * r * s :=
    fun p q r s => by
    have : ∀ k, ∑ c, h k c * (G p k * G q c * r * s) = (if k = q then G p k * r * s else 0) :=
      fun k => by
        rw [show ∑ c, h k c * (G p k * G q c * r * s) =
          G p k * r * s * ∑ c, h k c * G q c by rw [Finset.mul_sum]; congr 1; ext c; ring, hc']
        simp
    simp [this]
  have trace_h : ∑ i, ∑ a, h i a * G i a = n := by
    simp [show ∀ i, ∑ a, h i a * G i a = 1 from fun i => by simpa using hc' i i]
  have hR : ∀ i j k a b c, m y (curvature m y (e i) (e j) (e k)) (curvature m y (e a) (e b) (e c)) =
      κ ^ 2 * (G j k * G b c * G i a * 1 - G j k * G a c * G i b * 1 - G i k * G b c * G j a * 1
        + G i k * G a c * G j b * 1) := fun i j k a b c => by
    rw [hm.curvature_eq_of_sectionalCurvature_eq hy hK,
      hm.curvature_eq_of_sectionalCurvature_eq hy hK]
    simp [G]
    ring
  have hS : ∀ i a j b, ∑ k, ∑ c, h k c *
      m y (curvature m y (e i) (e j) (e k)) (curvature m y (e a) (e b) (e c)) =
      2 * κ ^ 2 * (G i a * G j b - G i b * G j a) := fun i a j b => by
    simp only [hR, mul_add, mul_sub, mul_left_comm _ (κ ^ 2), Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, inner]
    ring
  have hmid : ∀ i a, ∑ j, ∑ b, h j b * (2 * κ ^ 2 * (G i a * G j b - G i b * G j a)) =
      2 * κ ^ 2 * (n - 1) * G i a := fun i a => by
    have e2 : ∑ j, ∑ b, h j b * (G i b * G j a) = G i a := by
      have : ∀ j, ∑ b, h j b * (G i b * G j a) = (if j = i then G j a else 0) := fun j => by
        rw [show ∑ b, h j b * (G i b * G j a) = G j a * ∑ b, h j b * G i b by
          rw [Finset.mul_sum]; congr 1; ext b; ring, hc']
        simp
      simp [this]
    have e1 : ∑ j, ∑ b, h j b * (G i a * G j b) = n * G i a := by
      rw [← trace_h]
      simp only [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => by ring
    simp only [mul_sub, mul_left_comm _ (2 * κ ^ 2), Finset.sum_sub_distrib, ← Finset.mul_sum,
      e1, e2]
    ring
  simp only [curvatureNormSq, e, h, G] at hS hmid trace_h ⊢
  simp only [hS, hmid, mul_left_comm _ (2 * κ ^ 2 * ((n : ℝ) - 1)), ← Finset.mul_sum, trace_h]
  ring

/-- Multiplying a metric by `c > 0` divides its sectional curvatures by `c`. -/
theorem IsMetricOn.sectionalCurvature_smul (hm : IsMetricOn m U) (hy : y ∈ U) {c : ℝ} (hc : 0 < c)
    (u v : EuclideanSpace ℝ (Fin n)) :
    sectionalCurvature (fun z => c • m z) y u v = c⁻¹ * sectionalCurvature m y u v := by
  have hs : ∀ z a b, (c • m z) a b = (c • m z) b a := fun z a b => by
    rw [smul_apply, smul_apply, smul_apply, smul_apply, hm.symm]
  have hΓ : ∀ z ∈ U, ∀ a b, christoffel (fun z => c • m z) z a b = christoffel m z a b :=
    fun z hz a b => by
      refine christoffel_eq_of_compatible hs (isInvertible_of_pos _ fun w hw => ?_)
        (christoffel_comm hm.symm z) (fun w p q => ?_) a b
      · simpa using mul_pos hc (hm.pos z hz w hw)
      · have hd : HasFDerivAt (fun z => c • m z) (c • fderiv ℝ m z) z :=
          ((hm.contDiffAt hz).differentiableAt (by simp)).hasFDerivAt.const_smul c
        rw [hd.fderiv]
        simp [fderiv_eq_christoffel hm.symm (hm.isInvertible hz) w p q, mul_add]
  have hR : curvature (fun z => c • m z) y u v u = curvature m y u v u := by
    have he : ∀ a b, fderiv ℝ (fun z => christoffel (fun z => c • m z) z a b) y =
        fderiv ℝ (fun z => christoffel m z a b) y := fun a b =>
      Filter.EventuallyEq.fderiv_eq <|
        Filter.eventually_of_mem (hm.isOpen.mem_nhds hy) fun z hz => hΓ z hz a b
    simp only [curvature, he, hΓ y hy]
  rw [sectionalCurvature, hR, sectionalCurvature]
  simp only [smul_apply, smul_eq_mul]
  field_simp

end Coordinates

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)} {κ c : ℝ}

/-- The sectional curvatures at the centre of the preferred chart. -/
theorem HasConstantCurvature.at_chartAt (h : HasConstantCurvature g κ) (x : M)
    (u v : EuclideanSpace ℝ (Fin n)) (huv : LinearIndependent ℝ ![u, v]) :
    sectionalCurvature (chartMetric g.inner (chartAt (EuclideanSpace ℝ (Fin n)) x))
      (chartAt (EuclideanSpace ℝ (Fin n)) x x) u v = κ :=
  h _ (chart_mem_atlas _ x) _
    ((chartAt (EuclideanSpace ℝ (Fin n)) x).map_source (mem_chart_source _ x)) u v huv

/-- A metric of constant curvature `κ` has `Ric = (n - 1) κ g`. -/
theorem HasConstantCurvature.ricciTensor_eq (h : HasConstantCurvature g κ) (x : M)
    (v w : TangentSpace (𝓡 n) x) : ricciTensor g x v w = (n - 1) * κ * g.inner x v w := by
  refine ((isMetricOn_chartMetric g (chart_mem_atlas _ x)).ricci_eq
    ((chartAt (EuclideanSpace ℝ (Fin n)) x).map_source (mem_chart_source _ x))
    (h.at_chartAt x) v w).trans ?_
  exact congrArg (fun B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ =>
    ((n : ℝ) - 1) * κ * B v w) (LocalModels.chartMetric_chartAt g.inner x)

/-- A metric of constant curvature `κ` has `|Rm| = √(2 n (n - 1)) |κ|`. -/
theorem HasConstantCurvature.curvatureNorm_eq (h : HasConstantCurvature g κ) (x : M) :
    curvatureNorm g x = Real.sqrt (2 * n * (n - 1)) * |κ| := by
  rw [curvatureNorm, (isMetricOn_chartMetric g (chart_mem_atlas _ x)).curvatureNormSq_eq
    ((chartAt (EuclideanSpace ℝ (Fin n)) x).map_source (mem_chart_source _ x)) (h.at_chartAt x)]
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul' _ (sq_nonneg κ)]

/-- The metric `c g` for a positive number `c`; it is `g` itself for the other numbers. -/
noncomputable def scaleMetric
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)) (c : ℝ) :
    ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x) :=
  if hc : 0 < c then
    { inner := fun x => c • g.inner x
      symm := fun x v w => congrArg (c * ·) (g.symm x v w)
      pos := fun x v hv => mul_pos hc (g.pos x v hv)
      isVonNBounded := fun x => LocalModels.isVonNBounded_setOf_lt_one
        (E := EuclideanSpace ℝ (Fin n)) (c • g.inner x) fun v hv => mul_pos hc (g.pos x v hv)
      contMDiff := fun x => ContMDiffAt.const_smul_section (a := c) (g.contMDiff x) }
  else g

theorem scaleMetric_inner (hc : 0 < c) (x : M) (v w : TangentSpace (𝓡 n) x) :
    (scaleMetric g c).inner x v w = c * g.inner x v w := by
  rw [scaleMetric, dif_pos hc]
  rfl

/-- The coordinate expressions of `c g`. -/
theorem chartMetric_scaleMetric (hc : 0 < c)
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) (y : EuclideanSpace ℝ (Fin n)) :
    chartMetric (scaleMetric g c).inner e y = c • chartMetric g.inner e y :=
  ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v =>
    scaleMetric_inner hc (e.symm y) (mfderiv (𝓡 n) (𝓡 n) e.symm y u)
      (mfderiv (𝓡 n) (𝓡 n) e.symm y v)

/-- If `g` has constant curvature `κ` then `c g` has constant curvature `κ / c`. -/
theorem HasConstantCurvature.scaleMetric (h : HasConstantCurvature g κ) (hc : 0 < c) :
    HasConstantCurvature (scaleMetric g c) (κ / c) := by
  intro e he y hy u v huv
  rw [show chartMetric (Riemannian.scaleMetric g c).inner e = fun z => c • chartMetric g.inner e z
    from funext (chartMetric_scaleMetric hc e), (isMetricOn_chartMetric g he).sectionalCurvature_smul hy hc,
    h e he y hy u v huv, inv_mul_eq_div]

end Riemannian
