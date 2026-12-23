/-
The curvature of a metric in coordinates under changes of coordinates.
-/
import Canon.Lemmas.Riemannian.ChartMetric
import Canon.Lemmas.Riemannian.MetricPullback
import Canon.Riemannian.CurvatureNorm
import Canon.Riemannian.Ricci
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.LinearAlgebra.Trace

/-!
# Naturality of the curvature in coordinates

Let the map `τ` pull the metric `m'` back to the metric `m` near `y` and let `A` be its
derivative at `y`.

* `Riemannian.fderiv_christoffel`: `A Γ(u, v) = D²τ(u, v) + Γ'(A u, A v)`.
* `Riemannian.fderiv_curvature`: `A (R(u, v) w) = R'(A u, A v) (A w)`.
* `Riemannian.ricci_pullback`, `Riemannian.curvatureNormSq_pullback`: the Ricci tensor and the
  norm of the curvature tensor are the same in both coordinates.
* `Riemannian.pullsBackNear_chartMetric`: a transition map of an atlas is such a map.
* `Riemannian.ricciTensor_eq_ricci`, `Riemannian.curvatureNorm_eq_sqrt`: the Ricci tensor and
  the curvature norm of a manifold may be computed in any chart of the atlas.
-/

open Bundle Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

namespace Riemannian

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)

section Tensor

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {m m' : E → E →L[ℝ] E →L[ℝ] ℝ} {U U' : Set E} {τ : E → E} {y : E}

omit [FiniteDimensional ℝ E] in
/-- The derivative of a map that pulls a metric back to a metric is injective. -/
theorem injective_fderiv_of_pullsBack (hm : IsMetricOn m U) (hy : y ∈ U)
    (hp : PullsBackNear m m' τ y) : Function.Injective (fderiv ℝ τ y) := by
  refine (injective_iff_map_eq_zero _).2 fun u hu => by_contra fun h0 => ?_
  have := hm.pos y hy u h0
  rw [hp.self_of_nhds u u, hu] at this
  simp at this

/-- The derivative of a map that pulls a metric back to a metric is surjective. -/
theorem surjective_fderiv_of_pullsBack (hm : IsMetricOn m U) (hy : y ∈ U)
    (hp : PullsBackNear m m' τ y) : Function.Surjective (fderiv ℝ τ y) :=
  LinearMap.surjective_of_injective (f := (fderiv ℝ τ y).toLinearMap)
    (injective_fderiv_of_pullsBack hm hy hp)

/-- **The transformation law of the Christoffel symbols.** -/
theorem fderiv_christoffel (hm : IsMetricOn m U) (hm' : IsMetricOn m' U') (hy : y ∈ U)
    (hy' : τ y ∈ U') (hτ : ContDiffAt ℝ 2 τ y) (hp : PullsBackNear m m' τ y) (u v : E) :
    fderiv ℝ τ y (christoffel m y u v) =
      fderiv ℝ (fderiv ℝ τ) y u v +
        christoffel m' (τ y) (fderiv ℝ τ y u) (fderiv ℝ τ y v) := by
  set A := fderiv ℝ τ y with hA
  set B := fderiv ℝ (fderiv ℝ τ) y with hB
  have hBs : ∀ a b, B a b = B b a := fun a b => (hτ.isSymmSndFDerivAt (by simp)).eq a b
  have hτd : HasFDerivAt τ A y := (hτ.differentiableAt (by simp)).hasFDerivAt
  have hAd : HasFDerivAt (fderiv ℝ τ) B y :=
    ((hτ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have hmd : DifferentiableAt ℝ m y := (hm.contDiffAt hy).differentiableAt (by simp)
  have hm'd : HasFDerivAt m' (fderiv ℝ m' (τ y)) (τ y) :=
    ((hm'.contDiffAt hy').differentiableAt (by simp)).hasFDerivAt
  have hd : ∀ w a b, fderiv ℝ m y w a b = fderiv ℝ m' (τ y) (A w) (A a) (A b) +
      m' (τ y) (B w a) (A b) + m' (τ y) (A a) (B w b) := fun w a b => by
    have h := ((hm'd.comp y hτd).clm_apply (hAd.clm_apply (hasFDerivAt_const a y))).clm_apply
      (hAd.clm_apply (hasFDerivAt_const b y))
    have e : fderiv ℝ (fun z => m z a b) y w = _ :=
      congrArg (fun L : E →L[ℝ] ℝ => L w)
        (h.congr_of_eventuallyEq (hp.mono fun z hz => hz a b)).fderiv
    rw [fderiv_bilin_apply hmd] at e
    simp [← hA] at e
    linarith
  have key : ∀ x, m' (τ y) (A (christoffel m y u v)) (A x) =
      m' (τ y) (B u v + christoffel m' (τ y) (A u) (A v)) (A x) := fun x => by
    have h1 : ∀ (g : E → E →L[ℝ] E →L[ℝ] ℝ) (z a b c : E), (g z).IsInvertible →
        g z (christoffel g z a b) c = christoffelLower g z a b c := fun g z a b c hz => by
      rw [christoffel, hz.self_apply_inverse]
    rw [← hp.self_of_nhds, h1 m y u v x (hm.isInvertible hy), map_add, add_apply,
      h1 m' (τ y) (A u) (A v) (A x) (hm'.isInvertible hy'), christoffelLower_eq,
      christoffelLower_eq, hd, hd, hd, hBs v u, hBs x u, hBs x v,
      hm'.symm (τ y) (B u x) (A v), hm'.symm (τ y) (A u) (B v x)]
    ring
  refine sub_eq_zero.1 (by_contra fun hne => (hm'.pos _ hy' _ hne).ne' ?_)
  obtain ⟨x, hx⟩ := surjective_fderiv_of_pullsBack hm hy hp
    (A (christoffel m y u v) - (B u v + christoffel m' (τ y) (A u) (A v)))
  have k := key x
  rw [← hA] at hx
  rw [hx] at k
  rw [map_sub (m' (τ y)), sub_apply, k, sub_self]

/-- **The curvature tensor is a tensor**: `A (R(u, v) w) = R'(A u, A v) (A w)`. -/
theorem fderiv_curvature (hm : IsMetricOn m U) (hm' : IsMetricOn m' U') (hy : y ∈ U)
    (hy' : τ y ∈ U') (hτ : ContDiffAt ℝ 3 τ y) (hp : PullsBackNear m m' τ y) (u v w : E) :
    fderiv ℝ τ y (curvature m y u v w) =
      curvature m' (τ y) (fderiv ℝ τ y u) (fderiv ℝ τ y v) (fderiv ℝ τ y w) := by
  set A := fderiv ℝ τ y with hA
  set B := fderiv ℝ (fderiv ℝ τ) y with hB
  set C := christoffelCLM m with hC
  set C' := christoffelCLM m' with hC'
  set T := fderiv ℝ (fderiv ℝ (fderiv ℝ τ)) y with hT
  have hT3 : ContDiffAt ℝ 2 (fderiv ℝ τ) y := hτ.fderiv_right (by norm_num)
  have hTs : ∀ a b c, T a b c = T b a c := fun a b c =>
    congrArg (fun L : E →L[ℝ] E => L c) ((hT3.isSymmSndFDerivAt (by simp)).eq a b)
  have hBs : ∀ a b, B a b = B b a := fun a b =>
    ((hτ.of_le (by norm_num)).isSymmSndFDerivAt (n := 2) (by simp)).eq a b
  have hτd : HasFDerivAt τ A y := (hτ.differentiableAt (by simp)).hasFDerivAt
  have hAd : HasFDerivAt (fderiv ℝ τ) B y := (hT3.differentiableAt (by simp)).hasFDerivAt
  have hBd : HasFDerivAt (fderiv ℝ (fderiv ℝ τ)) T y :=
    ((hT3.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have hCd : HasFDerivAt C (fderiv ℝ C y) y := (hm.differentiableAt_christoffelCLM hy).hasFDerivAt
  have hC'd : HasFDerivAt C' (fderiv ℝ C' (τ y)) (τ y) :=
    (hm'.differentiableAt_christoffelCLM hy').hasFDerivAt
  have hev : ∀ᶠ z in 𝓝 y, ∀ a b, fderiv ℝ τ z (C z a b) =
      fderiv ℝ (fderiv ℝ τ) z a b + C' (τ z) (fderiv ℝ τ z a) (fderiv ℝ τ z b) := by
    filter_upwards [hm.isOpen.mem_nhds hy,
      hτd.continuousAt.preimage_mem_nhds (hm'.isOpen.mem_nhds hy'),
      hp.eventually_nhds, (hτ.of_le (m := 2) (by norm_num)).eventually (by simp)]
      with z hz hz' hpz hτz
    intro a b
    simpa [hC, hC'] using fderiv_christoffel hm hm' hz hz' hτz hpz a b
  have h0 : ∀ a b, A (C y a b) = B a b + C' (τ y) (A a) (A b) := hev.self_of_nhds
  have key : ∀ r p q, B r (C y p q) + A (fderiv ℝ C y r p q) = T r p q +
      (fderiv ℝ C' (τ y) (A r) (A p) (A q) + C' (τ y) (B r p) (A q) +
        C' (τ y) (A p) (B r q)) := fun r p q => by
    have e1 := hAd.clm_apply ((hCd.clm_apply (hasFDerivAt_const p y)).clm_apply
      (hasFDerivAt_const q y))
    have e2 := ((hBd.clm_apply (hasFDerivAt_const p y)).clm_apply (hasFDerivAt_const q y)).add
      (((hC'd.comp y hτd).clm_apply (hAd.clm_apply (hasFDerivAt_const p y))).clm_apply
        (hAd.clm_apply (hasFDerivAt_const q y)))
    have e := congrArg (fun L : E →L[ℝ] E => L r)
      (e1.unique (e2.congr_of_eventuallyEq (hev.mono fun z hz => hz p q)))
    simp [← hA] at e
    rw [add_comm] at e
    refine e.trans ?_
    abel
  have k1 := key u v w
  have k2 := key v u w
  have k3 := h0 u (C y v w)
  have k4 := h0 v (C y u w)
  rw [h0 v w, map_add] at k3
  rw [h0 u w, map_add] at k4
  rw [hm.curvature_eq hy, hm'.curvature_eq hy']
  simp only [map_add, map_sub, ← hC, ← hC']
  rw [hBs v u, hTs v u w] at k2
  linear_combination (norm := abel) k1 - k2 + k3 - k4

/-- The curvature tensor at a point of a metric in coordinates as a trilinear map. -/
noncomputable def curvatureLM (hm : IsMetricOn m U) (hy : y ∈ U) : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E where
  toFun u := LinearMap.mk₂ ℝ (curvature m y u)
    (fun a a' b => by simp [hm.curvature_eq hy, -christoffelCLM_apply]; abel)
    (fun s a b => by simp [hm.curvature_eq hy, smul_sub, smul_add, -christoffelCLM_apply])
    (fun a b b' => by simp [hm.curvature_eq hy, -christoffelCLM_apply]; abel)
    (fun s a b => by simp [hm.curvature_eq hy, smul_sub, smul_add, -christoffelCLM_apply])
  map_add' a a' := by
    refine LinearMap.ext fun b => LinearMap.ext fun c => ?_
    simp [hm.curvature_eq hy, -christoffelCLM_apply]
    abel
  map_smul' s a := by
    refine LinearMap.ext fun b => LinearMap.ext fun c => ?_
    simp [hm.curvature_eq hy, smul_sub, smul_add, -christoffelCLM_apply]

@[simp]
theorem curvatureLM_apply (hm : IsMetricOn m U) (hy : y ∈ U) (u v w : E) :
    curvatureLM hm hy u v w = curvature m y u v w :=
  rfl

end Tensor

section Coordinates

variable {n : ℕ}
  {m m' : EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
  {U U' : Set (EuclideanSpace ℝ (Fin n))}
  {τ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin n)}

/-- The standard basis of `ℝⁿ`. -/
noncomputable abbrev stdBasis (n : ℕ) :
    Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
  (EuclideanSpace.basisFun (Fin n) ℝ).toBasis

theorem stdBasis_apply (i : Fin n) : stdBasis n i = EuclideanSpace.single i 1 := by
  simp [stdBasis, EuclideanSpace.basisFun_apply]

/-- The Ricci tensor in coordinates is the trace of `u ↦ R(u, v) w`. -/
theorem ricci_eq_trace (hm : IsMetricOn m U) (hy : y ∈ U) (v w : EuclideanSpace ℝ (Fin n)) :
    ricci m y v w = LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
      (((curvatureLM hm hy).flip v).flip w) := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (stdBasis n)]
  simp [ricci, Matrix.trace, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply]

/-- **The Ricci tensor is a tensor.** -/
theorem ricci_pullback (hm : IsMetricOn m U) (hm' : IsMetricOn m' U') (hy : y ∈ U)
    (hy' : τ y ∈ U') (hτ : ContDiffAt ℝ 3 τ y) (hp : PullsBackNear m m' τ y)
    (v w : EuclideanSpace ℝ (Fin n)) :
    ricci m' (τ y) (fderiv ℝ τ y v) (fderiv ℝ τ y w) = ricci m y v w := by
  let e := LinearEquiv.ofBijective (fderiv ℝ τ y).toLinearMap
    ⟨injective_fderiv_of_pullsBack hm hy hp, surjective_fderiv_of_pullsBack hm hy hp⟩
  rw [ricci_eq_trace hm' hy', ricci_eq_trace hm hy,
    ← LinearMap.trace_conj' (((curvatureLM hm hy).flip v).flip w) e]
  congr 1
  refine LinearMap.ext fun a => ?_
  obtain ⟨a, rfl⟩ := e.surjective a
  simp [LinearEquiv.conj_apply, e]
  exact (fderiv_curvature hm hm' hy hy' hτ hp a v w).symm

/-- Contraction of a bilinear form with the inverse of a metric, in the standard basis. -/
theorem sum_inv_mul_pullback (G G' F : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ)
    {A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)} (hA : Function.Injective A)
    (hG : ∀ u v, G u v = G' (A u) (A v)) :
    let b := stdBasis n
    ∑ i, ∑ a, (LinearMap.toMatrix₂ b b G)⁻¹ i a * F (A (b i)) (A (b a)) =
      ∑ i, ∑ a, (LinearMap.toMatrix₂ b b G')⁻¹ i a * F (b i) (b a) := by
  intro b
  set P := LinearMap.toMatrix b b A
  have hGP : LinearMap.toMatrix₂ b b G = P.transpose * LinearMap.toMatrix₂ b b G' * P := by
    rw [show G = G'.compl₁₂ A A from LinearMap.ext₂ hG, LinearMap.toMatrix₂_compl₁₂ b b b b]
  have hFP : LinearMap.toMatrix₂ b b (F.compl₁₂ A A) =
      P.transpose * LinearMap.toMatrix₂ b b F * P := LinearMap.toMatrix₂_compl₁₂ b b b b F A A
  have hP : IsUnit P.det := by
    let e := LinearEquiv.ofBijective A ⟨hA, LinearMap.surjective_of_injective hA⟩
    exact LinearEquiv.isUnit_det e b b
  have key : ∀ (H : Matrix (Fin n) (Fin n) ℝ)
      (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ),
      ∑ i, ∑ a, H i a * L (b i) (b a) =
        Matrix.trace (H * (LinearMap.toMatrix₂ b b L).transpose) := fun H L => by
    simp [Matrix.trace, Matrix.mul_apply, LinearMap.toMatrix₂_apply]
  have h1 : P * (LinearMap.toMatrix₂ b b G)⁻¹ * P.transpose =
      (LinearMap.toMatrix₂ b b G')⁻¹ := by
    rw [hGP, Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv P hP, Matrix.one_mul, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (P.isUnit_det_transpose hP), Matrix.mul_one]
  have h2 := key (LinearMap.toMatrix₂ b b G)⁻¹ (F.compl₁₂ A A)
  simp only [LinearMap.compl₁₂_apply] at h2
  rw [h2, key, hFP, ← h1, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc]

/-- A bilinear form given by continuous linear maps, as one given by linear maps. -/
noncomputable def bilinLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v => B u v) (by simp) (by simp) (by simp) (by simp)

@[simp]
theorem bilinLM_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (u v : E) : bilinLM B u v = B u v :=
  rfl

/-- The matrix of the inverse of a metric, in the standard basis. -/
theorem gram_inv_eq (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :
    (Matrix.of fun i a => B (EuclideanSpace.single i 1) (EuclideanSpace.single a 1))⁻¹ =
      (LinearMap.toMatrix₂ (stdBasis n) (stdBasis n) (bilinLM B))⁻¹ := by
  refine congrArg Inv.inv (Matrix.ext fun i a => ?_)
  simp [LinearMap.toMatrix₂_apply, stdBasis_apply]

/-- **The norm of the curvature tensor does not depend on the coordinates.** -/
theorem curvatureNormSq_pullback (hm : IsMetricOn m U) (hm' : IsMetricOn m' U') (hy : y ∈ U)
    (hy' : τ y ∈ U') (hτ : ContDiffAt ℝ 3 τ y) (hp : PullsBackNear m m' τ y) :
    curvatureNormSq m' (τ y) = curvatureNormSq m y := by
  set A := (fderiv ℝ τ y).toLinearMap with hA
  have hinj : Function.Injective A := injective_fderiv_of_pullsBack hm hy hp
  have hG : ∀ u v, bilinLM (m y) u v = bilinLM (m' (τ y)) (A u) (A v) := hp.self_of_nhds
  have hR : ∀ p q r p' q' r', m y (curvature m y p q r) (curvature m y p' q' r') =
      m' (τ y) (curvature m' (τ y) (A p) (A q) (A r))
        (curvature m' (τ y) (A p') (A q') (A r')) := fun p q r p' q' r' => by
    simp only [hA, ContinuousLinearMap.coe_coe, ← fderiv_curvature hm hm' hy hy' hτ hp]
    exact hp.self_of_nhds _ _
  simp only [curvatureNormSq, gram_inv_eq]
  simp only [← stdBasis_apply, hR]
  set b := stdBasis n
  set h := (LinearMap.toMatrix₂ b b (bilinLM (m y)))⁻¹
  set h' := (LinearMap.toMatrix₂ b b (bilinLM (m' (τ y))))⁻¹
  set R := curvatureLM hm' hy'
  set Gm := bilinLM (m' (τ y))
  let F₂ := fun p p' => ∑ k, ∑ c, h' k c • Gm.compl₁₂ ((R p).flip (b k)) ((R p').flip (b c))
  let F₁ := ∑ j, ∑ l, h' j l • ∑ k, ∑ c,
    h' k c • Gm.compl₁₂ ((R.flip (b j)).flip (b k)) ((R.flip (b l)).flip (b c))
  have s₃ : ∀ p q p' q', ∑ k, ∑ c, h k c * m' (τ y) (curvature m' (τ y) p q (A (b k)))
      (curvature m' (τ y) p' q' (A (b c))) =
      ∑ k, ∑ c, h' k c * m' (τ y) (curvature m' (τ y) p q (b k))
        (curvature m' (τ y) p' q' (b c)) := fun p q p' q' => by
    simpa [R, Gm, b, h, h'] using
      sum_inv_mul_pullback _ _ (Gm.compl₁₂ (R p q) (R p' q')) hinj hG
  have s₂ : ∀ p p', ∑ j, ∑ l, h j l * ∑ k, ∑ c, h' k c *
      m' (τ y) (curvature m' (τ y) p (A (b j)) (b k))
        (curvature m' (τ y) p' (A (b l)) (b c)) =
      ∑ j, ∑ l, h' j l * ∑ k, ∑ c, h' k c * m' (τ y) (curvature m' (τ y) p (b j) (b k))
        (curvature m' (τ y) p' (b l) (b c)) := fun p p' => by
    simpa [F₂, R, Gm, b, h, h', LinearMap.sum_apply] using
      sum_inv_mul_pullback _ _ (F₂ p p') hinj hG
  simp only [s₃, s₂]
  simpa [F₁, R, Gm, b, h, h', LinearMap.sum_apply] using
    (sum_inv_mul_pullback _ _ F₁ hinj hG).symm

end Coordinates

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {e e' : OpenPartialHomeomorph M E}

/-- A transition map between two charts of the atlas is smooth. -/
theorem contDiffAt_transition (he : e ∈ atlas E M) (he' : e' ∈ atlas E M) {y : E}
    (hy : y ∈ e.target) (hy' : e.symm y ∈ e'.source) : ContDiffAt ℝ ∞ (e' ∘ e.symm) y :=
  contMDiffAt_iff_contDiffAt.1 <|
    (contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he') hy').comp y <|
      (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)).contMDiffAt
        (e.open_target.mem_nhds hy)

/-- The derivative of a transition map is the composite of the derivatives of the two charts. -/
theorem fderiv_transition (he : e ∈ atlas E M) (he' : e' ∈ atlas E M) {y : E}
    (hy : y ∈ e.target) (hy' : e.symm y ∈ e'.source) (u : E) :
    fderiv ℝ (e' ∘ e.symm) y u =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e' (e.symm y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y u) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) e' (e.symm y) :=
    (contMDiffAt_of_mem_maximalAtlas (n := ∞) (IsManifold.subset_maximalAtlas he')
      hy').mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y :=
    ((contMDiffOn_symm_of_mem_maximalAtlas (n := ∞) (IsManifold.subset_maximalAtlas
      he)).contMDiffAt (e.open_target.mem_nhds hy)).mdifferentiableAt (by simp)
  rw [← mfderiv_eq_fderiv, mfderiv_comp y h1 h2]
  rfl

variable (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x))

/-- A transition map of the atlas pulls the one coordinate expression back to the other. -/
theorem pullsBackNear_chartMetric (he : e ∈ atlas E M) (he' : e' ∈ atlas E M) {y : E}
    (hy : y ∈ e.target) (hy' : e.symm y ∈ e'.source) :
    PullsBackNear (chartMetric g.inner e) (chartMetric g.inner e') (e' ∘ e.symm) y := by
  filter_upwards [e.open_target.mem_nhds hy,
    (e.symm.continuousAt (by simpa using hy)).preimage_mem_nhds (e'.open_source.mem_nhds hy')]
    with z hz hz'
  intro u v
  rw [fderiv_transition he he' hz hz', fderiv_transition he he' hz hz']
  exact (chartMetric_apply_mfderiv g he' hz' _ _).symm

end Manifold

section ManifoldTensors

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))
  {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))} {x : M}

/-- The transition map from the preferred chart at a point, with its derivative there. -/
theorem transition_chartAt (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) (hx : x ∈ e.source) :
    (e ∘ (chartAt (EuclideanSpace ℝ (Fin n)) x).symm)
        (chartAt (EuclideanSpace ℝ (Fin n)) x x) = e x ∧
      ∀ v : EuclideanSpace ℝ (Fin n),
        fderiv ℝ (e ∘ (chartAt (EuclideanSpace ℝ (Fin n)) x).symm)
          (chartAt (EuclideanSpace ℝ (Fin n)) x x) v = mfderiv (𝓡 n) (𝓡 n) e x v := by
  refine ⟨congrArg e ((chartAt (EuclideanSpace ℝ (Fin n)) x).left_inv (mem_chart_source _ x)),
    fun v => (congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => L v)
      (LocalModels.mfderiv_eq_fderiv_comp_symm (X := M) ?_)).symm⟩
  exact (contMDiffAt_of_mem_maximalAtlas (n := ∞) (IsManifold.subset_maximalAtlas he)
    hx).mdifferentiableAt (by simp)

/-- **The Ricci tensor may be computed in any chart of the atlas.** -/
theorem ricciTensor_eq_ricci (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) (hx : x ∈ e.source)
    (v w : TangentSpace (𝓡 n) x) :
    ricciTensor g x v w = ricci (chartMetric g.inner e) (e x)
      (mfderiv (𝓡 n) (𝓡 n) e x v) (mfderiv (𝓡 n) (𝓡 n) e x w) := by
  have hc := chart_mem_atlas (EuclideanSpace ℝ (Fin n)) x
  have hy := (chartAt (EuclideanSpace ℝ (Fin n)) x).map_source (mem_chart_source _ x)
  have hl := (chartAt (EuclideanSpace ℝ (Fin n)) x).left_inv (mem_chart_source _ x)
  obtain ⟨h0, h1⟩ := transition_chartAt he hx
  have := ricci_pullback (isMetricOn_chartMetric g hc) (isMetricOn_chartMetric g he) hy
    (by rw [h0]; exact e.map_source hx)
    ((contDiffAt_transition hc he hy (by rw [hl]; exact hx)).of_le (WithTop.coe_le_coe.2 le_top))
    (pullsBackNear_chartMetric g hc he hy (by rw [hl]; exact hx)) v w
  rw [h0] at this
  exact this.symm.trans (congrArg₂ (ricci (chartMetric g.inner e) (e x)) (h1 v) (h1 w))

/-- **The norm of the curvature tensor may be computed in any chart of the atlas.** -/
theorem curvatureNorm_eq_sqrt (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) (hx : x ∈ e.source) :
    curvatureNorm g x = Real.sqrt (curvatureNormSq (chartMetric g.inner e) (e x)) := by
  have hc := chart_mem_atlas (EuclideanSpace ℝ (Fin n)) x
  have hy := (chartAt (EuclideanSpace ℝ (Fin n)) x).map_source (mem_chart_source _ x)
  have hl := (chartAt (EuclideanSpace ℝ (Fin n)) x).left_inv (mem_chart_source _ x)
  obtain ⟨h0, -⟩ := transition_chartAt he hx
  have := curvatureNormSq_pullback (isMetricOn_chartMetric g hc) (isMetricOn_chartMetric g he) hy
    (by rw [h0]; exact e.map_source hx)
    ((contDiffAt_transition hc he hy (by rw [hl]; exact hx)).of_le (WithTop.coe_le_coe.2 le_top))
    (pullsBackNear_chartMetric g hc he hy (by rw [hl]; exact hx))
  rw [h0] at this
  rw [curvatureNorm, ← this]

end ManifoldTensors

end Riemannian
