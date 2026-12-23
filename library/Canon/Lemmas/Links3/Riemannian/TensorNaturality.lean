/-
Covariant derivatives and inner products of tensors under changes of coordinates.
-/
import Canon.Lemmas.Links3.Riemannian.TensorInner
import Canon.Lemmas.Riemannian.CurvatureNaturality
import Canon.Published3.Riemannian.RiemannTensor
import Canon.Published3.Riemannian.TensorPullback

/-!
# Tensors under changes of coordinates

Let the map `τ` pull the metric `g'` back to the metric `g`, as the transition map between two
charts of a Riemannian manifold does.  Then `τ` pulls the covariant derivatives, the inner products
and the curvature tensor of `g'` back to those of `g`.

* `Published3.Riemannian.covariantDerivative_tensorPullback`: `∇(τ^*S) = τ^*(∇'S)`.
* `Published3.Riemannian.tensorInner_tensorPullback`: `⟨τ^*S, τ^*T⟩ = ⟨S, T⟩' ∘ τ`.
* `Published3.Riemannian.riemannTensor_eq_tensorPullback`: the curvature tensors.
* `Published3.Riemannian.iteratedCovariantDerivative_eq_tensorPullback`: iterated derivatives.
* `Published3.Riemannian.tensorNormSq_iteratedCovariantDerivative_riemannTensor`,
  `Published3.Riemannian.tensorNormSq_iteratedCovariantDerivative_chartMetric`: the function
  `|∇ᵏRm|²` does not depend on the coordinates.
-/

open Filter
open Riemannian (christoffel christoffelCLM christoffelCLM_apply curvature curvatureLM IsMetricOn
  PullsBackNear)
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)
open scoped ContDiff Manifold Topology

namespace Published3.Riemannian

open CovariantTensor

variable {n p m : ℕ}

/-! ### Pull-backs on vectors -/

/-- The pull-back of a tensor field on vectors. -/
theorem toForm_tensorPullback (τ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (S : CovariantTensor p m) (y : EuclideanSpace ℝ (Fin n))
    (v : Fin m → EuclideanSpace ℝ (Fin n)) :
    toForm (tensorPullback τ S) y v = S.toForm (τ y) fun s => fderiv ℝ τ y (v s) := by
  have h : (S.toForm (τ y)).compLinearMap (fun _ => (fderiv ℝ τ y).toLinearMap) =
      toForm (tensorPullback τ S) y := eq_toForm fun I => S.toForm_apply (τ y) _
  exact (congrArg (fun T => T v) h).symm

/-- The product rule for a covariant tensor field on vector fields along a map. -/
theorem fderiv_toForm_comp (g : EuclideanSpace ℝ (Fin p) →
      EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ)
    {S : CovariantTensor p m} {τ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    {y : EuclideanSpace ℝ (Fin n)} (hS : ∀ I, DifferentiableAt ℝ (S I) (τ y))
    (hτ : DifferentiableAt ℝ τ y)
    {X : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    (hX : ∀ s, DifferentiableAt ℝ (X s) y) (u : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun z => S.toForm (τ z) fun s => X s z) y u =
      toForm (covariantDerivative g S) (τ y) (Fin.cons (fderiv ℝ τ y u) fun s => X s y) +
        ∑ s, S.toForm (τ y) (Function.update (fun t => X t y) s
          (fderiv ℝ (X s) y u + christoffel g (τ y) (fderiv ℝ τ y u) (X s y))) := by
  have hc : ∀ s i, HasFDerivAt (fun z => X s z i)
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ).comp (fderiv ℝ (X s) y)) y :=
    fun s i => (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ).hasFDerivAt.comp y
      (hX s).hasFDerivAt
  have hd : HasFDerivAt (fun z => S.toForm (τ z) fun s => X s z)
      (∑ I : Fin m → Fin p, (S I (τ y) • (∑ s, (∏ t ∈ Finset.univ.erase s, X t y (I t)) •
        (EuclideanSpace.proj (I s) : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ).comp (fderiv ℝ (X s) y)) +
          (∏ s, X s y (I s)) • (fderiv ℝ (S I) (τ y)).comp (fderiv ℝ τ y))) y := by
    simp only [toForm_apply]
    refine HasFDerivAt.fun_sum fun I _ => ((hS I).hasFDerivAt.comp y hτ.hasFDerivAt).mul ?_
    exact HasFDerivAt.finsetProd fun s _ => hc s (I s)
  rw [hd.fderiv, toForm_covariantDerivative]
  simp only [MultilinearMap.map_update_add, Finset.sum_add_distrib]
  have h1 : ∀ s, S.toForm (τ y) (Function.update (fun t => X t y) s (fderiv ℝ (X s) y u)) =
      ∑ I : Fin m → Fin p, S I (τ y) * ((∏ t ∈ Finset.univ.erase s, X t y (I t)) *
        fderiv ℝ (X s) y u (I s)) := fun s => by
    rw [toForm_apply]
    exact Finset.sum_congr rfl fun I _ => by rw [prod_update_left, mul_comm (_ : ℝ) (∏ t ∈ _, _)]
  simp only [h1, _root_.sum_apply, _root_.smul_apply, _root_.add_apply,
    ContinuousLinearMap.comp_apply, smul_eq_mul, PiLp.proj_apply]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum, mul_comm (fderiv ℝ _ _ _)]
  ring

/-- The components of a pull-back are differentiable. -/
theorem differentiableAt_tensorPullback {S : CovariantTensor p m}
    {τ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)} {y : EuclideanSpace ℝ (Fin n)}
    (hS : ∀ I, DifferentiableAt ℝ (S I) (τ y)) (hτ : ContDiffAt ℝ 2 τ y) (I : Fin m → Fin n) :
    DifferentiableAt ℝ (tensorPullback τ S I) y := by
  have hA : DifferentiableAt ℝ (fderiv ℝ τ) y :=
    (hτ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  refine DifferentiableAt.fun_sum fun J _ =>
    ((hS J).comp y (hτ.differentiableAt (by simp))).mul ?_
  have hc : ∀ s, HasFDerivAt (fun z => fderiv ℝ τ z (EuclideanSpace.single (I s) 1) (J s)) _ y :=
    fun s => (EuclideanSpace.proj (J s) : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ).hasFDerivAt.comp y
      (hA.hasFDerivAt.clm_apply (hasFDerivAt_const _ y))
  exact (HasFDerivAt.finsetProd fun s _ => hc s).differentiableAt

section Metric

variable {g g' : EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
  {U U' : Set (EuclideanSpace ℝ (Fin n))}
  {τ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin n)}

/-- **The covariant derivative does not depend on the coordinates**: `∇(τ^*S) = τ^*(∇'S)`. -/
theorem covariantDerivative_tensorPullback (hg : IsMetricOn g U) (hg' : IsMetricOn g' U')
    (hy : y ∈ U) (hy' : τ y ∈ U') (hτ : ContDiffAt ℝ 2 τ y) (hp : PullsBackNear g g' τ y)
    {S : CovariantTensor n m} (hS : ∀ I, DifferentiableAt ℝ (S I) (τ y))
    (I : Fin (m + 1) → Fin n) :
    covariantDerivative g (tensorPullback τ S) I y =
      tensorPullback τ (covariantDerivative g' S) I y := by
  have hA : DifferentiableAt ℝ (fderiv ℝ τ) y :=
    (hτ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hB : ∀ u v, fderiv ℝ (fun z => fderiv ℝ τ z v) y u = fderiv ℝ (fderiv ℝ τ) y u v :=
    fun u v => by
      rw [(hA.hasFDerivAt.clm_apply (hasFDerivAt_const v y)).fderiv]
      simp
  have key : ∀ (u : EuclideanSpace ℝ (Fin n)) (v : Fin m → EuclideanSpace ℝ (Fin n)),
      toForm (covariantDerivative g (tensorPullback τ S)) y (Fin.cons u v) =
        toForm (covariantDerivative g' S) (τ y)
          (Fin.cons (fderiv ℝ τ y u) fun s => fderiv ℝ τ y (v s)) := fun u v => by
    have h1 := fderiv_toForm g (differentiableAt_tensorPullback hS hτ)
      (X := fun s _ => v s) (fun s => differentiableAt_const _) u
    have h2 := fderiv_toForm_comp g' hS (hτ.differentiableAt (by simp))
      (X := fun s z => fderiv ℝ τ z (v s)) (fun s => hA.clm_apply (differentiableAt_const _)) u
    simp only [toForm_tensorPullback] at h1
    rw [h2] at h1
    have h3 : ∀ s, (fun t => fderiv ℝ τ y (Function.update v s (christoffel g y u (v s)) t)) =
        Function.update (fun t => fderiv ℝ τ y (v t)) s
          (fderiv ℝ (fun z => fderiv ℝ τ z (v s)) y u +
            christoffel g' (τ y) (fderiv ℝ τ y u) (fderiv ℝ τ y (v s))) := fun s => by
      rw [hB, ← Riemannian.fderiv_christoffel hg hg' hy hy' hτ hp]
      exact Function.comp_update (fderiv ℝ τ y) v s _
    have h4 : ∀ s, fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin n) => v s) y u = 0 := fun s => by simp
    simp only [h4, zero_add, h3] at h1
    exact (add_right_cancel h1).symm
  have hI : (fun s => EuclideanSpace.single (I s) (1 : ℝ)) =
      Fin.cons (EuclideanSpace.single (I 0) 1) fun s => EuclideanSpace.single (I s.succ) 1 :=
    funext fun s => by refine Fin.cases ?_ (fun s => ?_) s <;> rfl
  rw [← toForm_single (covariantDerivative g _) y, ← toForm_single (tensorPullback τ _) y,
    toForm_tensorPullback, hI, key]
  congr 1
  exact funext fun s => by refine Fin.cases ?_ (fun s => ?_) s <;> rfl

/-- **The inner product of tensors does not depend on the coordinates.** -/
theorem tensorInner_tensorPullback (hs : ∀ u v, g y u v = g y v u)
    (hpos : ∀ u, u ≠ 0 → 0 < g y u u)
    (hp : ∀ u v, g y u v = g' (τ y) (fderiv ℝ τ y u) (fderiv ℝ τ y v))
    (S T : CovariantTensor n m) :
    tensorInner g (tensorPullback τ S) (tensorPullback τ T) y = tensorInner g' S T (τ y) := by
  obtain ⟨b, hb⟩ := exists_orthonormal hs hpos
  have hb' : ∀ i j, g' (τ y) (fderiv ℝ τ y (b i)) (fderiv ℝ τ y (b j)) = if i = j then 1 else 0 :=
    fun i j => (hp _ _).symm.trans (hb i j)
  rw [tensorInner_eq_sum hb, tensorInner_eq_sum hb']
  simp only [toForm_tensorPullback]

/-- The curvature tensor on vectors. -/
theorem toForm_riemannTensor (hg : IsMetricOn g U) (hy : y ∈ U)
    (v : Fin 4 → EuclideanSpace ℝ (Fin n)) :
    toForm (riemannTensor g) y v = g y (curvature g y (v 0) (v 1) (v 2)) (v 3) := by
  let T : MultilinearMap ℝ (fun _ : Fin 4 => EuclideanSpace ℝ (Fin n)) ℝ :=
    MultilinearMap.mk' (fun v => g y (curvatureLM hg hy (v 0) (v 1) (v 2)) (v 3))
      (fun v i a b => by fin_cases i <;> simp [Function.update, -Riemannian.curvatureLM_apply])
      fun v i c a => by fin_cases i <;> simp [Function.update, -Riemannian.curvatureLM_apply]
  have h : T = toForm (riemannTensor g) y := eq_toForm fun I => rfl
  exact (congrArg (fun T => T v) h).symm

/-- **The curvature tensor does not depend on the coordinates.** -/
theorem riemannTensor_eq_tensorPullback (hg : IsMetricOn g U) (hg' : IsMetricOn g' U')
    (hy : y ∈ U) (hy' : τ y ∈ U') (hτ : ContDiffAt ℝ 3 τ y) (hp : PullsBackNear g g' τ y)
    (I : Fin 4 → Fin n) : riemannTensor g I y = tensorPullback τ (riemannTensor g') I y := by
  rw [← toForm_single (riemannTensor g) y, ← toForm_single (tensorPullback τ _) y,
    toForm_tensorPullback, toForm_riemannTensor hg hy, toForm_riemannTensor hg' hy',
    hp.self_of_nhds, Riemannian.fderiv_curvature hg hg' hy hy' hτ hp]

/-- The covariant derivative of a smooth tensor field is smooth. -/
theorem contDiffOn_covariantDerivative (hg : IsMetricOn g U) {S : CovariantTensor n m}
    (hS : ∀ I, ContDiffOn ℝ ∞ (S I) U) (I : Fin (m + 1) → Fin n) :
    ContDiffOn ℝ ∞ (covariantDerivative g S I) U := by
  refine (((hS _).fderiv_of_isOpen hg.isOpen (by simp)).clm_apply contDiffOn_const).sub
    (ContDiffOn.sum fun s _ => ContDiffOn.sum fun k _ => ContDiffOn.mul ?_ (hS _))
  exact (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.comp_contDiffOn
    ((hg.contDiffOn_christoffelCLM.clm_apply contDiffOn_const).clm_apply contDiffOn_const)

/-- The iterated covariant derivatives of a smooth tensor field are smooth. -/
theorem contDiffOn_iteratedCovariantDerivative (hg : IsMetricOn g U) {S : CovariantTensor n m}
    (hS : ∀ I, ContDiffOn ℝ ∞ (S I) U) (k : ℕ) (I : Fin (m + k) → Fin n) :
    ContDiffOn ℝ ∞ (iteratedCovariantDerivative g S k I) U := by
  induction k with
  | zero => exact hS I
  | succ k ih => exact contDiffOn_covariantDerivative hg ih I

/-- The curvature tensor is smooth. -/
theorem contDiffOn_riemannTensor (hg : IsMetricOn g U) (I : Fin 4 → Fin n) :
    ContDiffOn ℝ ∞ (riemannTensor g I) U := by
  have hC := hg.contDiffOn_christoffelCLM
  have hD := hC.fderiv_of_isOpen hg.isOpen (m := ∞) (by simp)
  refine (hg.contDiffOn.clm_apply ?_).clm_apply contDiffOn_const
  refine ContDiffOn.congr ?_ fun y hy => hg.curvature_eq hy _ _ _
  exact (((((hD.clm_apply contDiffOn_const).clm_apply contDiffOn_const).clm_apply
    contDiffOn_const).sub (((hD.clm_apply contDiffOn_const).clm_apply contDiffOn_const).clm_apply
      contDiffOn_const)).add ((hC.clm_apply contDiffOn_const).clm_apply
        ((hC.clm_apply contDiffOn_const).clm_apply contDiffOn_const))).sub
          ((hC.clm_apply contDiffOn_const).clm_apply
            ((hC.clm_apply contDiffOn_const).clm_apply contDiffOn_const))

/-- **Iterated covariant derivatives do not depend on the coordinates.** -/
theorem iteratedCovariantDerivative_eq_tensorPullback (hg : IsMetricOn g U)
    (hg' : IsMetricOn g' U') (hy : y ∈ U) (hy' : τ y ∈ U') (hτ : ContDiffAt ℝ ∞ τ y)
    (hp : PullsBackNear g g' τ y) {S S' : CovariantTensor n m}
    (hS' : ∀ I, ContDiffOn ℝ ∞ (S' I) U')
    (hS : ∀ᶠ z in 𝓝 y, ∀ I, S I z = tensorPullback τ S' I z) (k : ℕ) :
    ∀ᶠ z in 𝓝 y, ∀ I, iteratedCovariantDerivative g S k I z =
      tensorPullback τ (iteratedCovariantDerivative g' S' k) I z := by
  induction k with
  | zero => exact hS
  | succ k ih =>
    filter_upwards [ih.eventually_nhds, hg.isOpen.mem_nhds hy,
      hτ.continuousAt.preimage_mem_nhds (hg'.isOpen.mem_nhds hy'), hp.eventually_nhds,
      (hτ.of_le (m := 2) (WithTop.coe_le_coe.2 le_top)).eventually (by simp)]
      with z hz hzU hzU' hpz hτz
    intro I
    refine Eq.trans ?_ (covariantDerivative_tensorPullback hg hg' hzU hzU' hτz hpz (fun J =>
      ((contDiffOn_iteratedCovariantDerivative hg' hS' k J).contDiffAt
        (hg'.isOpen.mem_nhds hzU')).differentiableAt (by simp)) I)
    have h : ∀ J, iteratedCovariantDerivative g S k J =ᶠ[𝓝 z]
        tensorPullback τ (iteratedCovariantDerivative g' S' k) J :=
      fun J => hz.mono fun w hw => hw J
    show covariantDerivative g _ I z = _
    simp only [covariantDerivative, (h _).fderiv_eq, (h _).self_of_nhds]
    rfl

/-- **The function `|∇ᵏRm|²` does not depend on the coordinates.** -/
theorem tensorNormSq_iteratedCovariantDerivative_riemannTensor (hg : IsMetricOn g U)
    (hg' : IsMetricOn g' U') (hy : y ∈ U) (hy' : τ y ∈ U') (hτ : ContDiffAt ℝ ∞ τ y)
    (hp : PullsBackNear g g' τ y) (k : ℕ) :
    tensorNormSq g (iteratedCovariantDerivative g (riemannTensor g) k) y =
      tensorNormSq g' (iteratedCovariantDerivative g' (riemannTensor g') k) (τ y) := by
  have hS : ∀ᶠ z in 𝓝 y, ∀ I, riemannTensor g I z = tensorPullback τ (riemannTensor g') I z := by
    filter_upwards [hg.isOpen.mem_nhds hy,
      hτ.continuousAt.preimage_mem_nhds (hg'.isOpen.mem_nhds hy'), hp.eventually_nhds,
      (hτ.of_le (m := 3) (WithTop.coe_le_coe.2 le_top)).eventually (by simp)]
      with z hzU hzU' hpz hτz
    exact riemannTensor_eq_tensorPullback hg hg' hzU hzU' hτz hpz
  have h := (iteratedCovariantDerivative_eq_tensorPullback hg hg' hy hy' hτ hp
    (contDiffOn_riemannTensor hg') hS k).self_of_nhds
  refine Eq.trans ?_ (tensorInner_tensorPullback (hg.symm y) (hg.pos y hy) hp.self_of_nhds _ _)
  simp only [tensorNormSq, tensorInner, h]

end Metric

section Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  (h : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))

/-- On a Riemannian manifold every chart of the atlas gives the same function `|∇ᵏRm|²`. -/
theorem tensorNormSq_iteratedCovariantDerivative_chartMetric
    {e e' : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) (he' : e' ∈ atlas (EuclideanSpace ℝ (Fin n)) M)
    {x : M} (hx : x ∈ e.source) (hx' : x ∈ e'.source) (k : ℕ) :
    tensorNormSq (chartMetric h.inner e) (iteratedCovariantDerivative (chartMetric h.inner e)
        (riemannTensor (chartMetric h.inner e)) k) (e x) =
      tensorNormSq (chartMetric h.inner e') (iteratedCovariantDerivative (chartMetric h.inner e')
        (riemannTensor (chartMetric h.inner e')) k) (e' x) := by
  have hl : e.symm (e x) ∈ e'.source := by rwa [e.left_inv hx]
  have h0 : (e' ∘ e.symm) (e x) = e' x := congrArg e' (e.left_inv hx)
  rw [← h0]
  exact tensorNormSq_iteratedCovariantDerivative_riemannTensor
    (Riemannian.isMetricOn_chartMetric h he) (Riemannian.isMetricOn_chartMetric h he')
    (e.map_source hx) (h0 ▸ e'.map_source hx')
    (Riemannian.contDiffAt_transition he he' (e.map_source hx) hl)
    (Riemannian.pullsBackNear_chartMetric h he he' (e.map_source hx) hl) k

end Manifold

end Published3.Riemannian
