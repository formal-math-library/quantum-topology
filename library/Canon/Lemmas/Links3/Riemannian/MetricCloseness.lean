/-
The curvature of Riemannian metrics that are close.
-/
import Canon.Lemmas.Links3.Riemannian.TensorNaturality
import Canon.Lemmas.Riemannian.Geodesic.Exponential
import Canon.Published3.Riemannian.MetricCloseness

/-!
# The curvature of metrics that are close

The difference of the Levi-Civita connections of two metrics `g` and `h` is a tensor, which the
covariant derivative of `g - h` determines. So the difference of their curvature tensors is small if
`g - h` and its first two derivatives are small.

* `Published3.Riemannian.sqrt_curvature_sub_le`: the curvature tensors in coordinates.
* `Published3.Riemannian.IsMetricWithin.abs_inner_sub_le`,
  `Published3.Riemannian.IsMetricWithin.abs_ricciTensor_sub_le`: the lengths of vectors and the
  Ricci curvatures of metrics that are close in the sense of `Published3.Riemannian.IsMetricWithin`.
-/

open scoped ContDiff Topology
open Riemannian (christoffel christoffelCLM christoffelCLM_apply curvature IsMetricOn
  fderiv_eq_christoffel christoffel_comm)

set_option maxSynthPendingDepth 3

namespace Published3.Riemannian

open CovariantTensor

variable {n m : ℕ}
  {g h : EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
  {U : Set (EuclideanSpace ℝ (Fin n))} {y : EuclideanSpace ℝ (Fin n)}

/-- The values of a tensor are bounded by its norm. -/
theorem abs_toForm_le (hs : ∀ u v, h y u v = h y v u) (hp : ∀ u, u ≠ 0 → 0 < h y u u)
    (S : CovariantTensor n m) (v : Fin m → EuclideanSpace ℝ (Fin n)) :
    |S.toForm y v| ≤ √(tensorNormSq h S y) * ∏ s, √(h y (v s) (v s)) := by
  obtain ⟨b, hb⟩ := exists_orthonormal hs hp
  have hr (u) (k) : b.repr u k = h y u (b k) := by
    conv_rhs => rw [← b.sum_repr u, map_sum]
    simp [hb]
  have hu (u) : h y u u = ∑ k, h y u (b k) ^ 2 := by
    conv_lhs => rw [← b.sum_repr u, map_sum, b.sum_repr]
    simp [hr, sq]
  have hv : S.toForm y v = ∑ K : Fin m → Fin n,
      S.toForm y (fun s => b (K s)) * ∏ s, h y (v s) (b (K s)) := by
    conv_lhs => rw [show v = fun s => ∑ k, h y (v s) (b k) • b k from
      funext fun s => by simp only [← hr, b.sum_repr]]
    rw [MultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun K _ => ?_
    rw [MultilinearMap.map_smul_univ, smul_eq_mul, mul_comm]
  rw [← Real.sqrt_prod _ fun s _ => (hu (v s)).symm ▸ Finset.sum_nonneg fun k _ => sq_nonneg _,
    ← Real.sqrt_mul (tensorNormSq_nonneg hs hp S)]
  refine Real.abs_le_sqrt ?_
  rw [hv, tensorNormSq, tensorInner_eq_sum hb]
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans (le_of_eq ?_)
  congr 1
  · exact Finset.sum_congr rfl fun K _ => sq _
  · simp only [hu, Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.prod_pow]

/-- The inequality of Cauchy and Schwarz. -/
private theorem abs_apply_le (hs : ∀ u v, h y u v = h y v u) (hp : ∀ u, u ≠ 0 → 0 < h y u u)
    (u v : EuclideanSpace ℝ (Fin n)) : |h y u v| ≤ √(h y u u) * √(h y v v) := by
  refine abs_le.2 ⟨?_, _root_.Riemannian.apply_le_sqrt_mul_sqrt _ hs hp u v⟩
  have := _root_.Riemannian.apply_le_sqrt_mul_sqrt _ hs hp (-u) v
  simp only [map_neg, neg_apply, neg_neg] at this
  linarith

/-- The difference of two metrics as a tensor. -/
private theorem toForm_difference {S : CovariantTensor n 2}
    (hS : ∀ I z,
      S I z = (g z - h z) (EuclideanSpace.single (I 0) 1) (EuclideanSpace.single (I 1) 1))
    (z : EuclideanSpace ℝ (Fin n)) (v : Fin 2 → EuclideanSpace ℝ (Fin n)) :
    S.toForm z v = g z (v 0) (v 1) - h z (v 0) (v 1) := by
  let T : MultilinearMap ℝ (fun _ : Fin 2 => EuclideanSpace ℝ (Fin n)) ℝ :=
    MultilinearMap.mk' (fun v => (g z - h z) (v 0) (v 1))
      (fun v i a b => by fin_cases i <;> simp [Function.update] <;> ring)
      fun v i c a => by fin_cases i <;> simp [Function.update, mul_sub]
  exact (congrArg (fun T => T v) (eq_toForm (T := T) fun I => (hS I z).symm)).symm

/-- The derivative of a tensor on constant vector fields. -/
private theorem fderiv_toForm_const {S : CovariantTensor n m} (hS : ∀ I, DifferentiableAt ℝ (S I) y)
    (u : EuclideanSpace ℝ (Fin n)) (v : Fin m → EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun z => S.toForm z v) y u = toForm (covariantDerivative h S) y (Fin.cons u v) +
      ∑ s, S.toForm y (Function.update v s (christoffel h y u (v s))) := by
  have := fderiv_toForm h hS (X := fun s _ => v s) (fun s => differentiableAt_const _) u
  simpa using this

/-- The first derivative of the difference of two metrics in terms of the difference of their
connections. -/
private theorem toForm_covariantDerivative_difference {S : CovariantTensor n 2}
    (hg : IsMetricOn g U) (hh : IsMetricOn h U) (hy : y ∈ U)
    (hS : ∀ I z,
      S I z = (g z - h z) (EuclideanSpace.single (I 0) 1) (EuclideanSpace.single (I 1) 1))
    (v : Fin 3 → EuclideanSpace ℝ (Fin n)) :
    (covariantDerivative h S).toForm y v =
      g y ((christoffelCLM g - christoffelCLM h) y (v 0) (v 1)) (v 2) +
        g y (v 1) ((christoffelCLM g - christoffelCLM h) y (v 0) (v 2)) := by
  have hgd := ((hg.contDiffAt hy).differentiableAt (by simp)).hasFDerivAt
  have hhd := ((hh.contDiffAt hy).differentiableAt (by simp)).hasFDerivAt
  have hSd (I) : DifferentiableAt ℝ (S I) y := by
    rw [show S I = _ from funext (hS I)]
    exact (((hgd.sub hhd).clm_apply (hasFDerivAt_const _ y)).clm_apply
      (hasFDerivAt_const _ y)).differentiableAt
  have h1 := fderiv_toForm_const (h := h) hSd (v 0) (Fin.tail v)
  have h2 := (((hgd.sub hhd).clm_apply (hasFDerivAt_const (v 1) y)).clm_apply
    (hasFDerivAt_const (v 2) y)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z => toForm_difference hS z (Fin.tail v))
  rw [h2.fderiv, Fin.cons_self_tail] at h1
  simp only [toForm_difference hS, Fin.sum_univ_two] at h1
  have h3 := fderiv_eq_christoffel hg.symm (hg.isInvertible hy) (v 0) (v 1) (v 2)
  have h4 := fderiv_eq_christoffel hh.symm (hh.isInvertible hy) (v 0) (v 1) (v 2)
  simp [Function.update, Fin.tail] at h1
  simp [h3, h4] at h1 ⊢
  linarith

/-- The second derivative of the difference of two metrics, and the difference of their curvatures,
in terms of the difference of their connections and its derivative. -/
private theorem exists_toForm_secondDerivative {S : CovariantTensor n 2} (hg : IsMetricOn g U)
    (hh : IsMetricOn h U) (hy : y ∈ U)
    (hS : ∀ I z,
      S I z = (g z - h z) (EuclideanSpace.single (I 0) 1) (EuclideanSpace.single (I 1) 1)) :
    ∃ T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
        EuclideanSpace ℝ (Fin n), (∀ x u v, T x u v = T x v u) ∧
      (∀ v : Fin 4 → EuclideanSpace ℝ (Fin n),
        (covariantDerivative h (covariantDerivative h S)).toForm y v =
          g y (T (v 0) (v 1) (v 2)) (v 3) + g y (v 2) (T (v 0) (v 1) (v 3)) +
            g y ((christoffelCLM g - christoffelCLM h) y (v 1) (v 2))
              ((christoffelCLM g - christoffelCLM h) y (v 0) (v 3)) +
            g y ((christoffelCLM g - christoffelCLM h) y (v 0) (v 2))
              ((christoffelCLM g - christoffelCLM h) y (v 1) (v 3))) ∧
      ∀ u v w, curvature g y u v w - curvature h y u v w = T u v w - T v u w := by
  set A := christoffelCLM g - christoffelCLM h with hA
  have hgC := (hg.differentiableAt_christoffelCLM hy).hasFDerivAt
  have hhC := (hh.differentiableAt_christoffelCLM hy).hasFDerivAt
  have hAd : HasFDerivAt A (fderiv ℝ (christoffelCLM g) y - fderiv ℝ (christoffelCLM h) y) y :=
    hgC.sub hhC
  have hgd := ((hg.contDiffAt hy).differentiableAt (by simp)).hasFDerivAt
  have hsymm (u v) : A y u v = A y v u := by
    simp [hA, christoffel_comm hg.symm y u v, christoffel_comm hh.symm y u v]
  have hDsymm (x u v) : (fderiv ℝ (christoffelCLM g) y - fderiv ℝ (christoffelCLM h) y) x u v =
      (fderiv ℝ (christoffelCLM g) y - fderiv ℝ (christoffelCLM h) y) x v u := by
    have h1 := (hAd.clm_apply (hasFDerivAt_const u y)).clm_apply (hasFDerivAt_const v y)
    have h2 := (hAd.clm_apply (hasFDerivAt_const v y)).clm_apply (hasFDerivAt_const u y)
    have h3 := h1.unique (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => by
      simp [hA, christoffel_comm hg.symm z u v, christoffel_comm hh.symm z u v]))
    simpa using congrArg (fun L => L x) h3
  refine ⟨fun x u v => (fderiv ℝ (christoffelCLM g) y - fderiv ℝ (christoffelCLM h) y) x u v +
    christoffelCLM g y x (A y u v) - A y (christoffelCLM h y x u) v -
    A y u (christoffelCLM h y x v),
    fun x u v => ?_, fun v => ?_, fun u v w => ?_⟩
  · simp only [hDsymm x u v, hsymm u v, hsymm (christoffelCLM h y x u) v,
      hsymm u (christoffelCLM h y x v)]
    abel
  · have hSd (I) : ContDiffOn ℝ ∞ (S I) U := by
      rw [show S I = _ from funext (hS I)]
      exact ((hg.contDiffOn.sub hh.contDiffOn).clm_apply contDiffOn_const).clm_apply
        contDiffOn_const
    have h1 := fderiv_toForm_const (h := h) (m := 3) (S := covariantDerivative h S) (y := y)
      (fun I => ((contDiffOn_covariantDerivative hh hSd I).contDiffAt
        (hg.isOpen.mem_nhds hy)).differentiableAt (by simp)) (v 0) (Fin.tail v)
    have h2 := (((hgd.clm_apply ((hAd.clm_apply (hasFDerivAt_const (v 1) y)).clm_apply
      (hasFDerivAt_const (v 2) y))).clm_apply (hasFDerivAt_const (v 3) y)).add
      ((hgd.clm_apply (hasFDerivAt_const (v 2) y)).clm_apply ((hAd.clm_apply
        (hasFDerivAt_const (v 1) y)).clm_apply (hasFDerivAt_const (v 3) y)))).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hg.isOpen.mem_nhds hy) fun z hz =>
        toForm_covariantDerivative_difference hg hh hz hS (Fin.tail v))
    rw [h2.fderiv, Fin.cons_self_tail] at h1
    simp only [toForm_covariantDerivative_difference hg hh hy hS, Fin.sum_univ_three] at h1
    have h3 (a b) : fderiv ℝ g y (v 0) a b = g y (christoffelCLM g y (v 0) a) b +
        g y a (christoffelCLM g y (v 0) b) :=
      fderiv_eq_christoffel hg.symm (hg.isInvertible hy) (v 0) a b
    have h4 (a b) : christoffel h y a b = christoffelCLM h y a b := rfl
    simp [Function.update, Fin.tail, h3, h4, hA, -christoffelCLM_apply] at h1 ⊢
    linarith
  · rw [hg.curvature_eq hy, hh.curvature_eq hy]
    have h1 : christoffelCLM h y v u = christoffelCLM h y u v := christoffel_comm hh.symm y v u
    simp [hA, h1, -christoffelCLM_apply]
    abel

/-- **The curvature of a nearby metric.** If the difference of two metrics and its first two
derivatives are at most `δ` at a point, then so is the difference of their curvature tensors, up to
a factor. -/
theorem sqrt_curvature_sub_le {S : CovariantTensor n 2} (hg : IsMetricOn g U)
    (hh : IsMetricOn h U) (hy : y ∈ U)
    (hS : ∀ I z,
      S I z = (g z - h z) (EuclideanSpace.single (I 0) 1) (EuclideanSpace.single (I 1) 1))
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2)
    (h0 : tensorNormSq h S y ≤ δ ^ 2) (h1 : tensorNormSq h (covariantDerivative h S) y ≤ δ ^ 2)
    (h2 : tensorNormSq h (covariantDerivative h (covariantDerivative h S)) y ≤ δ ^ 2)
    (u v w : EuclideanSpace ℝ (Fin n)) :
    √(h y (curvature g y u v w - curvature h y u v w) (curvature g y u v w - curvature h y u v w)) ≤
      100 * δ * (√(h y u u) * √(h y v v) * √(h y w w)) := by
  set q : EuclideanSpace ℝ (Fin n) → ℝ := fun u => √(h y u u) with hq
  have hq0 (a) : 0 ≤ q a := Real.sqrt_nonneg _
  have hqq (a) : h y a a = q a ^ 2 := (Real.sq_sqrt (by
    rcases eq_or_ne a 0 with rfl | ha
    exacts [by simp, (hh.pos y hy a ha).le])).symm
  -- the values of tensors
  have hT {m : ℕ} {T : CovariantTensor n m} (hT : tensorNormSq h T y ≤ δ ^ 2)
      (a : Fin m → EuclideanSpace ℝ (Fin n)) : |T.toForm y a| ≤ δ * ∏ s, q (a s) :=
    (abs_toForm_le (hh.symm y) (hh.pos y hy) T a).trans (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_iff.2 ⟨hδ0, hT⟩) (Finset.prod_nonneg fun s _ => hq0 _))
  have he (a b) : |g y a b - h y a b| ≤ δ * (q a * q b) := by
    have := hT h0 ![a, b]
    rwa [toForm_difference hS, Fin.prod_univ_two] at this
  have hcs (a b) : |h y a b| ≤ q a * q b := abs_apply_le (hh.symm y) (hh.pos y hy) a b
  have hgab (a b) : |g y a b| ≤ 3 / 2 * (q a * q b) := by
    have := abs_add_le (g y a b - h y a b) (h y a b)
    rw [sub_add_cancel] at this
    nlinarith [he a b, hcs a b, mul_nonneg (hq0 a) (hq0 b)]
  -- a vector is bounded by its products
  have hR {a : EuclideanSpace ℝ (Fin n)} {K : ℝ} (hK : 0 ≤ K) (h : ∀ w, |g y a w| ≤ K * q w) :
      q a ≤ 2 * K := by
    have h3 := (abs_le.1 (he a a)).1
    have h4 := (le_abs_self _).trans (h a)
    rw [hqq] at h3
    by_contra! hlt
    nlinarith [hq0 a]
  obtain ⟨T, hTs, hT2, hc⟩ := exists_toForm_secondDerivative hg hh hy hS
  have hT1 := toForm_covariantDerivative_difference hg hh hy hS
  have hAs (a b) : (christoffelCLM g - christoffelCLM h) y a b =
      (christoffelCLM g - christoffelCLM h) y b a := by
    simp [christoffel_comm hg.symm y a b, christoffel_comm hh.symm y a b]
  generalize (christoffelCLM g - christoffelCLM h) y = A at hT1 hT2 hAs
  -- the difference of the connections
  have hA (u v) : q (A u v) ≤ 3 * δ * (q u * q v) := by
    have hpos := mul_nonneg hδ0 (mul_nonneg (hq0 u) (hq0 v))
    refine (hR (K := 3 / 2 * (δ * (q u * q v))) (by linarith) fun w => ?_).trans (by linarith)
    have e1 := hT (m := 3) h1 ![u, v, w]
    have e2 := hT (m := 3) h1 ![v, u, w]
    have e3 := hT (m := 3) h1 ![w, u, v]
    rw [hT1] at e1 e2 e3
    simp only [Fin.prod_univ_three, Matrix.cons_val] at e1 e2 e3
    rw [hAs v u] at e2
    rw [hAs w u, hAs w v, hg.symm y (A u w)] at e3
    rw [abs_le] at e1 e2 e3 ⊢
    constructor <;> linarith
  -- its derivative
  have hgA (a b c d) : |g y (A a b) (A c d)| ≤ 27 / 4 * (δ * (q a * q b * q c * q d)) := by
    have e := mul_le_mul (hA a b) (hA c d) (hq0 _)
      (mul_nonneg (by linarith) (mul_nonneg (hq0 a) (hq0 b)))
    have hpos := mul_nonneg hδ0
      (mul_nonneg (mul_nonneg (hq0 a) (hq0 b)) (mul_nonneg (hq0 c) (hq0 d)))
    have := mul_le_mul_of_nonneg_right hδ hpos
    refine (hgab _ _).trans ?_
    linarith
  have hTb (x u v) : q (T x u v) ≤ 50 * (δ * (q x * q u * q v)) := by
    have hpos := mul_nonneg hδ0 (mul_nonneg (mul_nonneg (hq0 x) (hq0 u)) (hq0 v))
    refine (hR (K := 25 * (δ * (q x * q u * q v))) (by linarith) fun w => ?_).trans (by linarith)
    have hpos' := mul_nonneg hpos (hq0 w)
    have e1 := hT (m := 4) h2 ![x, u, v, w]
    have e2 := hT (m := 4) h2 ![x, v, u, w]
    have e3 := hT (m := 4) h2 ![x, w, u, v]
    rw [hT2] at e1 e2 e3
    simp only [Fin.prod_univ_four, Matrix.cons_val] at e1 e2 e3
    rw [hTs x v u] at e2
    rw [hTs x w u, hTs x w v, hg.symm y (T x u w)] at e3
    have f1 := hgA u v x w
    have f2 := hgA x v u w
    have f3 := hgA v u x w
    have f4 := hgA x u v w
    have f5 := hgA w u x v
    have f6 := hgA x u w v
    rw [abs_le] at *
    constructor <;> linarith
  have hsub (a b) : q (a - b) ≤ q a + q b := by
    refine abs_le_of_sq_le_sq' ?_ (add_nonneg (hq0 a) (hq0 b)) |>.2
    have := (abs_le.1 (hcs a b)).1
    rw [← hqq, add_sq, ← hqq, ← hqq]
    simp only [map_sub, sub_apply, hh.symm y b a]
    linarith
  rw [hc]
  refine (hsub _ _).trans ?_
  have e1 := hTb u v w
  have e2 := hTb v u w
  calc _ ≤ _ := add_le_add e1 e2
    _ = _ := by ring

/-- The trace of an endomorphism in an orthonormal basis. -/
private theorem trace_eq_sum {b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))}
    (hb : ∀ i j, h y (b i) (b j) = if i = j then 1 else 0)
    (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :
    LinearMap.trace ℝ _ L = ∑ i, h y (L (b i)) (b i) := by
  rw [LinearMap.trace_eq_matrix_trace ℝ b]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  conv_rhs => rw [← b.sum_repr (L (b i)), map_sum]
  simp [hb]

/-- **The Ricci curvature of a nearby metric.** -/
theorem abs_ricci_sub_le {S : CovariantTensor n 2} (hg : IsMetricOn g U)
    (hh : IsMetricOn h U) (hy : y ∈ U)
    (hS : ∀ I z,
      S I z = (g z - h z) (EuclideanSpace.single (I 0) 1) (EuclideanSpace.single (I 1) 1))
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2)
    (h0 : tensorNormSq h S y ≤ δ ^ 2) (h1 : tensorNormSq h (covariantDerivative h S) y ≤ δ ^ 2)
    (h2 : tensorNormSq h (covariantDerivative h (covariantDerivative h S)) y ≤ δ ^ 2)
    (v : EuclideanSpace ℝ (Fin n)) :
    |_root_.Riemannian.ricci g y v v - _root_.Riemannian.ricci h y v v| ≤
      100 * n * δ * h y v v := by
  obtain ⟨b, hb⟩ := exists_orthonormal (hh.symm y) (hh.pos y hy)
  rw [_root_.Riemannian.ricci_eq_trace hg hy, _root_.Riemannian.ricci_eq_trace hh hy,
    trace_eq_sum hb, trace_eq_sum hb, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (100 * δ * h y v v)
    fun i _ => ?_).trans_eq ?_)
  · have h3 := sqrt_curvature_sub_le hg hh hy hS hδ0 hδ h0 h1 h2 (b i) v v
    have h4 := abs_apply_le (hh.symm y) (hh.pos y hy)
      (curvature g y (b i) v v - curvature h y (b i) v v) (b i)
    have hv : 0 ≤ h y v v := by
      rcases eq_or_ne v 0 with rfl | hv
      exacts [by simp, (hh.pos y hy v hv).le]
    rw [hb, if_pos rfl, Real.sqrt_one, one_mul, Real.mul_self_sqrt hv] at h3
    rw [hb, if_pos rfl, Real.sqrt_one, mul_one] at h4
    refine (le_of_eq ?_).trans (h4.trans h3)
    rw [map_sub, sub_apply]
    rfl
  · simp
    ring

section Manifold

open Bundle
open scoped Manifold
open _root_.Riemannian (ricciTensor ricciTensor_eq_ricci chartMetric_apply_mfderiv
  isMetricOn_chartMetric)
open _root_.Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {h g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)} {s : Set M} {k : ℕ} {ε : ℝ} {x : M}

/-- The derivatives of the difference of two metrics that are close. -/
private theorem IsMetricWithin.tensorNormSq_le (H : IsMetricWithin h g s k ε) (hx : x ∈ s) {j : ℕ}
    (hj : j ≤ k) : tensorNormSq (chartMetric h.inner (chartAt (EuclideanSpace ℝ (Fin n)) x))
      (iteratedCovariantDerivative (chartMetric h.inner (chartAt (EuclideanSpace ℝ (Fin n)) x))
        (metricDifference h g (chartAt (EuclideanSpace ℝ (Fin n)) x)) j)
      (chartAt (EuclideanSpace ℝ (Fin n)) x x) ≤ ε ^ 2 := by
  obtain ⟨δ, hδ, h1⟩ := H
  have hm := isMetricOn_chartMetric h (chart_mem_atlas (EuclideanSpace ℝ (Fin n)) x)
  have hy := (chartAt (EuclideanSpace ℝ (Fin n)) x).map_source (mem_chart_source _ x)
  refine (Finset.single_le_sum (fun i _ => tensorNormSq_nonneg (hm.symm _) (hm.pos _ hy) _)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hj))).trans ((h1 x hx).trans ?_)
  exact pow_le_pow_left₀ hδ.1 hδ.2.le 2

/-- Metrics that are close differ little on each vector. -/
theorem IsMetricWithin.abs_inner_sub_le (H : IsMetricWithin h g s k ε) (hx : x ∈ s)
    (v : TangentSpace (𝓡 n) x) : |g.inner x v v - h.inner x v v| ≤ ε * h.inner x v v := by
  have he := chart_mem_atlas (EuclideanSpace ℝ (Fin n)) x
  have hxe := mem_chart_source (EuclideanSpace ℝ (Fin n)) x
  have hm := isMetricOn_chartMetric h he
  have hy := (chartAt (EuclideanSpace ℝ (Fin n)) x).map_source hxe
  have hε : 0 ≤ ε := by
    obtain ⟨δ, hδ, -⟩ := H
    exact hδ.1.trans hδ.2.le
  set w := mfderiv (𝓡 n) (𝓡 n) (chartAt (EuclideanSpace ℝ (Fin n)) x) x v with hw
  have h1 := abs_toForm_le (hm.symm _) (hm.pos _ hy)
    (metricDifference h g (chartAt (EuclideanSpace ℝ (Fin n)) x)) ![w, w]
  have hv : 0 ≤ h.inner x v v := by
    rcases eq_or_ne v 0 with rfl | hv
    exacts [by simp, (h.pos x v hv).le]
  rw [toForm_difference (S := metricDifference h g _) (g := chartMetric g.inner _)
    (h := chartMetric h.inner _) (fun _ _ => rfl), Fin.prod_univ_two] at h1
  simp only [Matrix.cons_val, hw] at h1
  rw [chartMetric_apply_mfderiv g he hxe, chartMetric_apply_mfderiv h he hxe,
    Real.mul_self_sqrt hv] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.2 ⟨hε, H.tensorNormSq_le hx
    (j := 0) (Nat.zero_le k)⟩) hv)

/-- **The Ricci curvature of metrics that are close** with two derivatives differs little. -/
theorem IsMetricWithin.abs_ricciTensor_sub_le (H : IsMetricWithin h g s k ε) (hk : 2 ≤ k)
    (hε : ε ≤ 1 / 2) (hx : x ∈ s) (v : TangentSpace (𝓡 n) x) :
    |ricciTensor g x v v - ricciTensor h x v v| ≤ 100 * n * ε * h.inner x v v := by
  have he := chart_mem_atlas (EuclideanSpace ℝ (Fin n)) x
  have hxe := mem_chart_source (EuclideanSpace ℝ (Fin n)) x
  rw [ricciTensor_eq_ricci g he hxe, ricciTensor_eq_ricci h he hxe,
    ← chartMetric_apply_mfderiv h he hxe]
  have hε0 : 0 ≤ ε := by
    obtain ⟨δ, hδ, -⟩ := H
    exact hδ.1.trans hδ.2.le
  exact abs_ricci_sub_le (isMetricOn_chartMetric g he) (isMetricOn_chartMetric h he)
    ((chartAt (EuclideanSpace ℝ (Fin n)) x).map_source hxe)
    (S := metricDifference h g (chartAt (EuclideanSpace ℝ (Fin n)) x)) (fun _ _ => rfl) hε0 hε
    (H.tensorNormSq_le hx (j := 0) (Nat.zero_le k)) (H.tensorNormSq_le hx (j := 1) (by omega))
    (H.tensorNormSq_le hx (j := 2) hk) _

end Manifold

end Published3.Riemannian
