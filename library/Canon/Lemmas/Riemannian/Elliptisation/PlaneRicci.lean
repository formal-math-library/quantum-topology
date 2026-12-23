/-
The trace of the Ricci tensor on a tangent plane.
-/
import Canon.Lemmas.Riemannian.Coordinate.Defs
import Canon.Lemmas.Riemannian.CurvatureNaturality
import Canon.Lemmas.Riemannian.Geometrisation.EinsteinThree
import Canon.Lemmas.Riemannian.Global.Defs

/-!
# The trace of the Ricci tensor on a tangent plane

* `Riemannian.gram`, `Riemannian.areaDensity`: the Gram determinant of two tangent vectors and the
  area of the parallelogram that they span.
* `Riemannian.planeRicci`: the trace of the Ricci tensor on their plane, `0` when they are
  dependent.
* `Riemannian.abs_planeRicci_le`: it is at most `2 C` when `|Ric(z, z)| ≤ C g(z, z)`.
* `Riemannian.planeRicci_eq_sectionalCurvature_add`: in dimension three it is the sectional
  curvature of the plane plus half the scalar curvature.
-/

open Module
open scoped Manifold ContDiff
open Bundle
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 3

namespace Riemannian

namespace Plane

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))

/-- The Gram determinant of two tangent vectors. -/
noncomputable def gram (x : M) (v w : TangentSpace (𝓡 n) x) : ℝ :=
  g.inner x v v * g.inner x w w - g.inner x v w * g.inner x w v

/-- The area of the parallelogram on two tangent vectors. -/
noncomputable def areaDensity (x : M) (v w : TangentSpace (𝓡 n) x) : ℝ :=
  √(gram g x v w)

/-- The trace of the Ricci tensor on the plane of two tangent vectors, `0` for dependent ones. -/
noncomputable def planeRicci (x : M) (v w : TangentSpace (𝓡 n) x) : ℝ :=
  (ricciTensor g x v v * g.inner x w w + ricciTensor g x w w * g.inner x v v -
    (ricciTensor g x v w + ricciTensor g x w v) * g.inner x v w) / gram g x v w

/-- The Gram determinant times `g(v, v)` is the square of the part of `w` orthogonal to `v`. -/
theorem inner_orth (x : M) (v w : TangentSpace (𝓡 n) x) :
    g.inner x (g.inner x v v • w - g.inner x v w • v) (g.inner x v v • w - g.inner x v w • v) =
      g.inner x v v * gram g x v w := by
  simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, gram, g.symm x w v]
  ring

/-- The Gram determinant is not negative, and where it vanishes it does so for every metric. -/
theorem gram_pos_or (x : M) (v w : TangentSpace (𝓡 n) x) :
    0 < gram g x v w ∨ ∀ h : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x), gram h x v w = 0 := by
  rcases eq_or_ne v 0 with rfl | hv
  · exact Or.inr fun h => by simp [gram]
  · have hvv := g.pos x v hv
    by_cases hz : g.inner x v v • w - g.inner x v w • v = 0
    · refine Or.inr fun h => ?_
      have hw : w = (g.inner x v w / g.inner x v v) • v := by
        rw [div_eq_inv_mul, mul_smul, ← sub_eq_zero.1 hz, smul_smul, inv_mul_cancel₀ hvv.ne',
          one_smul]
      rw [hw, gram]
      simp only [map_smul, smul_apply, smul_eq_mul]
      ring
    · have h := g.pos x _ hz
      rw [inner_orth] at h
      exact Or.inl ((mul_pos_iff_of_pos_left hvv).1 h)

/-- The Gram determinant is not negative. -/
theorem gram_nonneg (x : M) (v w : TangentSpace (𝓡 n) x) : 0 ≤ gram g x v w :=
  (gram_pos_or g x v w).elim le_of_lt fun h => (h g).ge

/-- The Ricci tensor at a point as a bilinear map. -/
noncomputable def ricciLM {U : Set (EuclideanSpace ℝ (Fin n))}
    {m : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {y : EuclideanSpace ℝ (Fin n)} (hm : IsMetricOn m U) (hy : y ∈ U) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun v w => LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
      (((curvatureLM hm hy).flip v).flip w))
    (fun a a' b => by
      rw [← map_add]; congr 1; refine LinearMap.ext fun u => ?_; simp)
    (fun s a b => by
      rw [← map_smul]; congr 1; refine LinearMap.ext fun u => ?_; simp)
    (fun a b b' => by
      rw [← map_add]; congr 1; refine LinearMap.ext fun u => ?_; simp)
    (fun s a b => by
      rw [← map_smul]; congr 1; refine LinearMap.ext fun u => ?_; simp)

/-- The value of the Ricci tensor as a bilinear map. -/
theorem ricciLM_apply {U : Set (EuclideanSpace ℝ (Fin n))}
    {m : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {y : EuclideanSpace ℝ (Fin n)} (hm : IsMetricOn m U) (hy : y ∈ U)
    (v w : EuclideanSpace ℝ (Fin n)) : ricciLM hm hy v w = ricci m y v w :=
  (ricci_eq_trace hm hy v w).symm

/-- The Ricci tensor of a manifold is bilinear. -/
theorem exists_ricciTensor_eq (x : M) :
    ∃ R : TangentSpace (𝓡 n) x →ₗ[ℝ] TangentSpace (𝓡 n) x →ₗ[ℝ] ℝ,
      ∀ v w, ricciTensor g x v w = R v w :=
  ⟨ricciLM (isMetricOn_chartMetric g (chart_mem_atlas _ x))
      ((chartAt (EuclideanSpace ℝ (Fin n)) x).map_source (mem_chart_source _ x)),
    fun v w => (ricciLM_apply (isMetricOn_chartMetric g (chart_mem_atlas _ x))
      ((chartAt (EuclideanSpace ℝ (Fin n)) x).map_source (mem_chart_source _ x)) v w).symm⟩

/-- The trace on a plane is at most `2 C` when `|Ric(z, z)| ≤ C g(z, z)`. -/
theorem abs_planeRicci_le {x : M} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ z, |ricciTensor g x z z| ≤ C * g.inner x z z) (v w : TangentSpace (𝓡 n) x) :
    |planeRicci g x v w| ≤ 2 * C := by
  rcases gram_pos_or g x v w with hG | hG
  · have hv : v ≠ 0 := fun h0 => by simp [gram, h0] at hG
    have hvv := g.pos x v hv
    set z := g.inner x v v • w - g.inner x v w • v with hz
    obtain ⟨R, hR⟩ := exists_ricciTensor_eq g x
    have key : planeRicci g x v w * (g.inner x v v * gram g x v w) =
        ricciTensor g x v v * gram g x v w + ricciTensor g x z z := by
      rw [planeRicci]
      field_simp
      simp only [hR, hz, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
        smul_eq_mul, gram, g.symm x w v]
      ring
    refine le_of_mul_le_mul_right ?_ (mul_pos hvv hG)
    rw [← abs_of_pos (mul_pos hvv hG), ← abs_mul, key, abs_of_pos (mul_pos hvv hG)]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos hG]
    have h2 := h z
    rw [hz, inner_orth, ← hz] at h2
    nlinarith [mul_le_mul_of_nonneg_right (h v) hG.le]
  · rw [planeRicci, hG g, div_zero, abs_zero]
    positivity

end Plane

namespace IsMetricOn

variable {n : ℕ} {m : EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
  {U : Set (EuclideanSpace ℝ (Fin n))} {y : EuclideanSpace ℝ (Fin n)}

/-- The scalar curvature in an orthogonal frame. -/
theorem scal_eq_sum (h : IsMetricOn m U) (hy : y ∈ U)
    (b : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (hb : ∀ i j, i ≠ j → m y (b i) (b j) = 0) :
    Coord.scal m y = ∑ i, ricci m y (b i) (b i) / m y (b i) (b i) := by
  classical
  set A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    ((stdBasis n).equiv b (Equiv.refl _)).toLinearMap with hA
  have hAi : ∀ i, A (stdBasis n i) = b i := fun i => by
    simp [hA, -OrthonormalBasis.coe_toBasis]
  have hinj : Function.Injective A := ((stdBasis n).equiv b (Equiv.refl _)).injective
  have key := sum_inv_mul_pullback ((bilinLM (m y)).compl₁₂ A A) (bilinLM (m y))
    (Plane.ricciLM h hy) hinj (fun u v => rfl)
  have hd : LinearMap.toMatrix₂ (stdBasis n) (stdBasis n) ((bilinLM (m y)).compl₁₂ A A) =
      Matrix.diagonal fun i => m y (b i) (b i) := by
    ext i j
    rw [LinearMap.toMatrix₂_apply, LinearMap.compl₁₂_apply, hAi, hAi, bilinLM_apply]
    rcases eq_or_ne i j with rfl | hij
    · simp
    · rw [Matrix.diagonal_apply_ne _ hij, hb i j hij]
  have hi : (Matrix.diagonal fun i => m y (b i) (b i))⁻¹ =
      Matrix.diagonal fun i => (m y (b i) (b i))⁻¹ :=
    Matrix.inv_eq_right_inv (by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      exact congrArg Matrix.diagonal (funext fun i =>
        mul_inv_cancel₀ (h.pos y hy _ (b.ne_zero i)).ne'))
  simp only [hd, hi, hAi, Plane.ricciLM_apply] at key
  refine Eq.trans ?_ (key.symm.trans (Finset.sum_congr rfl fun i _ => ?_))
  · simp only [Coord.scal, Coord.ginv, Coord.gram, gram_inv_eq, stdBasis_apply]
    rfl
  · rw [Finset.sum_eq_single i (fun j _ hj => by rw [Matrix.diagonal_apply_ne' _ hj, zero_mul])
      (by simp), Matrix.diagonal_apply_eq, inv_mul_eq_div]

/-- In dimension three the trace of the Ricci tensor on the plane of two orthogonal vectors is
the sectional curvature of the plane plus half the scalar curvature. -/
theorem ricci_div_add_ricci_div_eq
    {m : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ]
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {U : Set (EuclideanSpace ℝ (Fin 3))} {y : EuclideanSpace ℝ (Fin 3)} (h : IsMetricOn m U)
    (hy : y ∈ U) (b : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)))
    (hb : ∀ i j, i ≠ j → m y (b i) (b j) = 0) :
    ricci m y (b 0) (b 0) / m y (b 0) (b 0) + ricci m y (b 1) (b 1) / m y (b 1) (b 1) =
      sectionalCurvature m y (b 0) (b 1) + Coord.scal m y / 2 := by
  have hanti : ∀ a c d, curvature m y a c d = -curvature m y c a d := fun a c d => by
    simp only [h.curvature_eq hy]
    abel
  have h34 : ∀ a c d e, m y (curvature m y a c d) e = -m y (curvature m y a c e) d :=
    h.apply_curvature_swap hy
  have hself : ∀ a d e, m y (curvature m y a a d) e = 0 := fun a d e => by
    have h0 : curvature m y a a d = 0 := by
      simp only [h.curvature_eq hy]
      abel
    simp [h0]
  have hsame : ∀ a c, m y (curvature m y c a a) c = m y (curvature m y a c c) a := fun a c => by
    rw [hanti c a a, map_neg, neg_apply, h34 a c a c, neg_neg]
  rw [h.scal_eq_sum hy b hb, sectionalCurvature]
  simp only [h.ricci_eq_sum hy b hb, Fin.sum_univ_three, hself, zero_div, hb 0 1 (by decide)]
  rw [hsame (b 0) (b 1), hsame (b 0) (b 2), hsame (b 1) (b 2), h34 (b 0) (b 1) (b 0) (b 1)]
  have h0 := (h.pos y hy _ (b.ne_zero 0)).ne'
  have h1 := (h.pos y hy _ (b.ne_zero 1)).ne'
  have h2 := (h.pos y hy _ (b.ne_zero 2)).ne'
  field_simp
  ring

end IsMetricOn

namespace Plane

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- **In dimension three** the trace of the Ricci tensor on a plane is its sectional curvature plus
half the scalar curvature. -/
theorem planeRicci_eq_sectionalCurvature_add
    (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x))
    (x : M) (v w : TangentSpace (𝓡 3) x) (hG : 0 < gram g x v w) :
    planeRicci g x v w = sectionalCurvature (Global.chartG g x) (Global.chartPt (n := 3) x) v w +
      Global.scal g x / 2 := by
  set c := chartAt (EuclideanSpace ℝ (Fin 3)) x with hc
  set m := Global.chartG g x with hm
  set y := Global.chartPt (n := 3) x with hy'
  have hM : IsMetricOn m c.target := isMetricOn_chartMetric g (chart_mem_atlas _ x)
  have hy : y ∈ c.target := c.map_source (mem_chart_source _ x)
  -- in the preferred chart the metric at the point is the metric itself
  have hin : ∀ a b : EuclideanSpace ℝ (Fin 3), m y a b = g.inner x a b := fun a b => by
    have h := chartMetric_apply_mfderiv g (chart_mem_atlas _ x) (mem_chart_source _ x) a b
    have hid : ∀ u : EuclideanSpace ℝ (Fin 3),
        mfderiv (𝓡 3) (𝓡 3) (chartAt (EuclideanSpace ℝ (Fin 3)) x) x u = u := fun u => by
      have h1 := (transition_chartAt (chart_mem_atlas _ x) (mem_chart_source _ x)).2 u
      rw [Filter.EventuallyEq.fderiv_eq (f := id)] at h1
      · rw [fderiv_id] at h1
        exact h1.symm
      · exact (chartAt (EuclideanSpace ℝ (Fin 3)) x).eventually_right_inverse
          ((chartAt (EuclideanSpace ℝ (Fin 3)) x).map_source (mem_chart_source _ x))
    rw [hid, hid] at h
    exact h
  let V : EuclideanSpace ℝ (Fin 3) := v
  let W : EuclideanSpace ℝ (Fin 3) := w
  have hgram : gram g x v w = m y V V * m y W W - m y V W * m y W V := by
    rw [hin, hin, hin, hin]; rfl
  have hs : ∀ a b, m y a b = m y b a := hM.symm y
  have hvv : 0 < m y V V := hM.pos y hy V fun h0 => by simp [hgram, h0] at hG
  set W' : EuclideanSpace ℝ (Fin 3) := W - (m y V W / m y V V) • V with hW'
  have hVW' : m y V W' = 0 := by
    simp only [hW', map_sub, map_smul, smul_eq_mul]
    field_simp
    ring
  have hW'2 : m y W' W' * m y V V = gram g x v w := by
    rw [hgram]
    simp only [hW', map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hs W V]
    field_simp
    ring
  have hw'pos : 0 < m y W' W' := (mul_pos_iff_of_pos_right hvv).1 (hW'2 ▸ hG)
  obtain ⟨N, hN0, hNV, hNW⟩ : ∃ N, N ≠ 0 ∧ m y V N = 0 ∧ m y W' N = 0 := by
    let L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ × ℝ :=
      (m y V).toLinearMap.prod (m y W').toLinearMap
    have hk : LinearMap.ker L ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp)
    obtain ⟨N, hN, hN0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
    have := LinearMap.mem_ker.1 hN
    exact ⟨N, hN0, congrArg Prod.fst this, congrArg Prod.snd this⟩
  have hNN : 0 < m y N N := hM.pos y hy N hN0
  have hli : LinearIndependent ℝ ![V, W', N] := by
    rw [Fintype.linearIndependent_iff]
    intro s hsum
    simp only [Fin.sum_univ_three, Matrix.cons_val] at hsum
    have e0 := congrArg (m y V) hsum
    have e1 := congrArg (m y W') hsum
    have e2 := congrArg (m y N) hsum
    simp [hVW', hNV, hNW, hs W' V, hs N V, hs N W', hvv.ne', hw'pos.ne', hNN.ne'] at e0 e1 e2
    intro i
    fin_cases i <;> assumption
  set b := basisOfLinearIndependentOfCardEqFinrank hli (by simp) with hb
  have hbo : ∀ i j, i ≠ j → m y (b i) (b j) = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
        | exact absurd rfl hij
        | simp [hb, hVW', hNV, hNW, hs W' V, hs N V, hs N W']
  have key := hM.ricci_div_add_ricci_div_eq hy b hbo
  simp only [hb, coe_basisOfLinearIndependentOfCardEqFinrank, Matrix.cons_val] at key
  -- the sectional curvature depends on the plane only
  have hK : sectionalCurvature m y V W' = sectionalCurvature m y V W := by
    have hR : ∀ d, curvature m y V W' d = curvature m y V W d := fun d => by
      simp only [hW', hM.curvature_eq hy, map_sub, map_smul, sub_apply, smul_apply]
      module
    rw [sectionalCurvature, sectionalCurvature, hR, hVW', mul_comm (m y V V) (m y W' W'), hW'2,
      hgram, hs W V]
    congr 1
    · simp only [hW', map_sub, map_smul, smul_eq_mul]
      have := hM.apply_curvature_swap hy V W V V
      linear_combination (m y V W / m y V V / 2) * this
    · ring
  rw [hK] at key
  show planeRicci g x v w = sectionalCurvature m y V W + Coord.scal m y / 2
  rw [← key, planeRicci]
  have hr : ∀ a b : EuclideanSpace ℝ (Fin 3), ricciTensor g x a b = ricciLM hM hy a b :=
    fun a b => (ricciLM_apply hM hy a b).symm
  rw [hr v v, hr v w, hr w v, hr w w, ← hin v v, ← hin v w, ← hin w w, hgram]
  simp only [← ricciLM_apply hM hy, hW', map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, sub_apply, smul_apply, hs W V]
  have h2 : m y V V * m y W W - m y V W ^ 2 ≠ 0 := by
    have := hG.ne'
    rw [hgram, hs W V] at this
    simpa [sq] using this
  show (ricciLM hM hy V V * m y W W + ricciLM hM hy W W * m y V V -
    (ricciLM hM hy V W + ricciLM hM hy W V) * m y V W) / (_ : ℝ) = _
  have he : m y W W - m y V W / m y V V * m y V W -
      m y V W / m y V V * (m y V W - m y V W / m y V V * m y V V) =
      (m y V V * m y W W - m y V W ^ 2) / m y V V := by
    field_simp
    ring
  rw [he, show m y V V * m y W W - m y V W * m y V W = m y V V * m y W W - m y V W ^ 2 by ring,
    div_div_eq_mul_div, div_add_div _ _ hvv.ne' h2, div_eq_div_iff h2 (mul_ne_zero hvv.ne' h2)]
  field_simp
  ring

end Plane

end Riemannian
