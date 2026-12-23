/-
Clifford contractions with derivatives, written in a chart as first order systems of Dirac type.
-/
import Canon.Lemmas.Analysis.DiracUniqueContinuation.Symbol
import Canon.Lemmas.Riemannian.ChartMetric
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Clifford contractions in a chart

Let `cl` give at each point of a Riemannian manifold a linear map from tangent vectors to complex
matrices with `(cl v)ᴴ cl v = g (v, v)`.  In a chart the expression
`∑ₖ cl (b k) dψ (b k)`, for an orthonormal basis `b`, is `∑ₘ γₘ ∂ₘ u`, where `γₘ` is the matrix of
the gradient of the `m`-th coordinate and `u` is `ψ` in the chart; these coefficients are of Dirac
type.

## Main results

* `Manifold.isDiracType_chartClifford`, `Manifold.sum_chartClifford_dirDeriv`.
-/

open Bundle Matrix Module Set
open scoped Manifold ContDiff Matrix RealInnerProductSpace

noncomputable section

namespace Manifold

open DiracUniqueContinuation
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

variable {n k : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))
  (φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))

/-- A complex matrix as a real linear map of the Euclidean space `ℂᵏ`. -/
def matrixRealCLM : (Fin k → Fin k → ℂ) →L[ℝ]
    (EuclideanSpace ℂ (Fin k) →L[ℝ] EuclideanSpace ℂ (Fin k)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => LinearMap.toContinuousLinearMap
        { toFun := fun z => WithLp.toLp 2 (Matrix.of A *ᵥ WithLp.ofLp z)
          map_add' := fun a b => by simp [mulVec_add]
          map_smul' := fun c a => by simp [mulVec_smul] }
      map_add' := fun A B => by ext; simp [← Matrix.of_add_of, add_mulVec]
      map_smul' := fun c A => by ext; simp [← Matrix.smul_of, smul_mulVec] }

/-- The value of a matrix read as a real linear map. -/
theorem matrixRealCLM_apply (A : Matrix (Fin k) (Fin k) ℂ) (z : EuclideanSpace ℂ (Fin k)) :
    matrixRealCLM (fun a b => A a b) z = WithLp.toLp 2 (A *ᵥ WithLp.ofLp z) :=
  rfl

/-- A matrix with `Aᴴ A = c` scales squared norms by `c`. -/
theorem norm_sq_matrixRealCLM {A : Matrix (Fin k) (Fin k) ℂ} {c : ℝ} (hA : Aᴴ * A = (c : ℂ) • 1)
    (z : EuclideanSpace ℂ (Fin k)) : ‖matrixRealCLM (fun a b => A a b) z‖ ^ 2 = c * ‖z‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ) z, matrixRealCLM_apply,
    EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm,
    star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hA, smul_mulVec, one_mulVec, dotProduct_smul,
    dotProduct_comm, smul_eq_mul]
  simp

/-- The derivative of the inverse chart, on coordinate vectors. -/
def chartPush (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] TangentSpace (𝓡 n) (φ.symm y) :=
  mfderiv (𝓡 n) (𝓡 n) φ.symm y

/-- The Riesz map, as a continuous linear map. -/
def rieszCLM : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun L => (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm L
      map_add' := fun L L' => map_add _ L L'
      map_smul' := fun c L => by simp }

/-- The operator of the metric in the chart. -/
def chartGram (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  rieszCLM.comp (chartMetric g.inner φ y)

/-- The coordinates of the gradient of the `m`-th coordinate function. -/
def chartCoframe (m : Fin n) (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  Ring.inverse (chartGram g φ y) (EuclideanSpace.single m 1)

/-- The coefficient of `∂ₘ` in a Clifford contraction with derivatives. -/
def chartClifford (cl : (x : M) → TangentSpace (𝓡 n) x →ₗ[ℝ] Matrix (Fin k) (Fin k) ℂ)
    (m : Fin n) (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℂ (Fin k) →L[ℝ] EuclideanSpace ℂ (Fin k) :=
  matrixRealCLM fun a b => cl (φ.symm y) (chartPush φ y (chartCoframe g φ m y)) a b

/-- The operator of the metric represents the metric. -/
theorem inner_chartGram (y : EuclideanSpace ℝ (Fin n)) (a b : EuclideanSpace ℝ (Fin n)) :
    ⟪chartGram g φ y a, b⟫ = chartMetric g.inner φ y a b :=
  InnerProductSpace.toDual_symm_apply

variable {g φ}

/-- In a chart of the atlas the operator of the metric is invertible. -/
theorem isUnit_chartGram (hφ : φ ∈ atlas (EuclideanSpace ℝ (Fin n)) M)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ φ.target) : IsUnit (chartGram g φ y) := by
  have hinj : Function.Injective (chartGram g φ y).toLinearMap :=
    (injective_iff_map_eq_zero (chartGram g φ y).toLinearMap).2 fun a ha => by
      by_contra hne
      have := (Riemannian.isMetricOn_chartMetric g hφ).pos y hy a hne
      rw [← inner_chartGram g φ y, show chartGram g φ y a = 0 from ha, inner_zero_left] at this
      exact lt_irrefl 0 this
  let L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (LinearEquiv.ofInjectiveEndo _ hinj).toContinuousLinearEquiv
  refine ⟨⟨chartGram g φ y, L.symm, ?_, ?_⟩, rfl⟩
  · exact ContinuousLinearMap.ext fun a => L.apply_symm_apply a
  · exact ContinuousLinearMap.ext fun a => L.symm_apply_apply a

/-- The defining property of the coframe: its metric product with `a` is the coordinate of `a`. -/
theorem chartMetric_chartCoframe (hφ : φ ∈ atlas (EuclideanSpace ℝ (Fin n)) M)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ φ.target) (m : Fin n)
    (a : EuclideanSpace ℝ (Fin n)) : chartMetric g.inner φ y (chartCoframe g φ m y) a = a m := by
  have h := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) =>
    L (EuclideanSpace.single m 1)) (Ring.mul_inverse_cancel _ (isUnit_chartGram hφ hy) :
      chartGram g φ y * Ring.inverse (chartGram g φ y) = 1)
  change chartGram g φ y (Ring.inverse (chartGram g φ y) (EuclideanSpace.single m 1)) =
    EuclideanSpace.single m 1 at h
  rw [← inner_chartGram g φ y, chartCoframe, h, EuclideanSpace.inner_single_left]
  simp

/-- The coframe is smooth in a chart of the atlas. -/
theorem contDiffOn_chartCoframe (hφ : φ ∈ atlas (EuclideanSpace ℝ (Fin n)) M) (m : Fin n) :
    ContDiffOn ℝ ∞ (chartCoframe g φ m) φ.target := fun y hy => by
  have hG : ContDiffAt ℝ ∞ (chartGram g φ) y :=
    contDiffAt_const.clm_comp
      ((Riemannian.contDiffOn_chartMetric g hφ).contDiffAt (φ.open_target.mem_nhds hy))
  obtain ⟨U, hU⟩ := isUnit_chartGram (g := g) hφ hy
  have hR : ContDiffAt ℝ ∞ Ring.inverse (chartGram g φ y) := hU ▸ contDiffAt_ringInverse ℝ U
  have hinv : ContDiffAt ℝ ∞ (fun z => Ring.inverse (chartGram g φ z)) y := hR.comp y hG
  exact (hinv.clm_apply contDiffAt_const).contDiffWithinAt

/-- A contraction of Clifford matrices with a smooth field of coordinate vectors is smooth. -/
theorem contDiffOn_clifford_chartPush (hφ : φ ∈ atlas (EuclideanSpace ℝ (Fin n)) M) {W : Set M}
    {cl : (x : M) → TangentSpace (𝓡 n) x →ₗ[ℝ] Matrix (Fin k) (Fin k) ℂ} {a b : Fin k}
    (hcl : ContMDiffOn (𝓡 n).tangent 𝓘(ℝ, ℂ) ∞
      (fun p : TangentBundle (𝓡 n) M => cl p.proj p.2 a b) (TotalSpace.proj ⁻¹' W))
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hv : ContDiffOn ℝ ∞ v φ.target) :
    ContDiffOn ℝ ∞ (fun y => cl (φ.symm y) (chartPush φ y (v y)) a b)
      (φ.target ∩ φ.symm ⁻¹' W) := by
  have hsymm : ContMDiffOn (𝓡 n) (𝓡 n) ∞ φ.symm φ.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hφ)
  have hT := hsymm.contMDiffOn_tangentMapWithin (m := ∞) le_rfl φ.open_target.uniqueMDiffOn
  have hsec : ContMDiffOn (𝓡 n) (𝓡 n).tangent ∞
      (fun y => (⟨y, v y⟩ : TangentBundle (𝓡 n) (EuclideanSpace ℝ (Fin n)))) φ.target :=
    contMDiffOn_vectorSpace_iff_contDiffOn.2 hv
  have hcomp := hT.comp hsec (fun y hy => hy)
  refine contMDiffOn_iff_contDiffOn.1 ((hcl.comp (hcomp.mono inter_subset_left) ?_).congr ?_)
  · intro y hy
    exact hy.2
  · intro y hy
    simp only [Function.comp_apply, tangentMapWithin, chartPush,
      mfderivWithin_of_isOpen φ.open_target hy.1]
    rfl

/-- **The chart coefficients are of Dirac type.** -/
theorem isDiracType_chartClifford (hφ : φ ∈ atlas (EuclideanSpace ℝ (Fin n)) M) {W : Set M}
    {cl : (x : M) → TangentSpace (𝓡 n) x →ₗ[ℝ] Matrix (Fin k) (Fin k) ℂ}
    (hcl : ∀ a b, ContMDiffOn (𝓡 n).tangent 𝓘(ℝ, ℂ) ∞
      (fun p : TangentBundle (𝓡 n) M => cl p.proj p.2 a b) (TotalSpace.proj ⁻¹' W))
    (hsq : ∀ x ∈ W, ∀ v, (cl x v)ᴴ * cl x v = (g.inner x v v : ℂ) • 1) :
    IsDiracType (chartClifford g φ cl) (φ.target ∩ φ.symm ⁻¹' W) where
  contDiffOn m := by
    refine matrixRealCLM.contDiff.comp_contDiffOn ?_
    refine ContDiffOn.of_le ?_ (by simp : (1 : ℕ∞ω) ≤ ∞)
    exact contDiffOn_pi.2 fun a => contDiffOn_pi.2 fun b =>
      contDiffOn_clifford_chartPush hφ (hcl a b) (contDiffOn_chartCoframe hφ m)
  conformal y hy ξ hξ := by
    set c := ∑ m, ξ m • chartCoframe g φ m y with hc
    have hsym : symbol (chartClifford g φ cl) ξ y =
        matrixRealCLM fun a b => cl (φ.symm y) (chartPush φ y c) a b := by
      ext1 z
      simp [symbol_apply, chartClifford, hc, matrixRealCLM_apply, map_sum, map_smul, sum_mulVec,
        smul_mulVec]
    have hc0 : c ≠ 0 := fun h0 => hξ <| funext fun m => by
      have := congrArg (fun z => chartMetric g.inner φ y z (EuclideanSpace.single m 1)) h0
      simp only [hc, map_sum, map_smul, _root_.sum_apply, FunLike.coe_smul, Pi.smul_apply,
        chartMetric_chartCoframe hφ hy.1, map_zero, _root_.zero_apply, smul_eq_mul] at this
      simpa [Pi.single_apply] using this
    have hpos : 0 < chartMetric g.inner φ y c c :=
      (Riemannian.isMetricOn_chartMetric g hφ).pos y hy.1 c hc0
    refine ⟨Real.sqrt (chartMetric g.inner φ y c c), Real.sqrt_pos.2 hpos, fun z => ?_⟩
    have h : ‖matrixRealCLM (fun a b => cl (φ.symm y) (chartPush φ y c) a b) z‖ ^ 2 =
        chartMetric g.inner φ y c c * ‖z‖ ^ 2 := norm_sq_matrixRealCLM (hsq _ hy.2 _) z
    rw [hsym, ← Real.sqrt_sq (norm_nonneg (matrixRealCLM _ z)), h, Real.sqrt_mul hpos.le,
      Real.sqrt_sq (norm_nonneg z)]

/-- A Clifford contraction with derivatives at `φ.symm y`, written in the chart. -/
theorem sum_chartClifford_dirDeriv (hφ : φ ∈ atlas (EuclideanSpace ℝ (Fin n)) M)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ φ.target)
    (cl : (x : M) → TangentSpace (𝓡 n) x →ₗ[ℝ] Matrix (Fin k) (Fin k) ℂ) {ψ : M → Fin k → ℂ}
    (hψ : MDifferentiableAt (𝓡 n) 𝓘(ℝ, Fin k → ℂ) ψ (φ.symm y))
    (b : Basis (Fin n) ℝ (TangentSpace (𝓡 n) (φ.symm y)))
    (hb : ∀ i j, g.inner (φ.symm y) (b i) (b j) = if i = j then 1 else 0) :
    ∑ m, chartClifford g φ cl m y
        (dirDeriv (fun m => EuclideanSpace.single m (1 : ℝ))
          (fun z => WithLp.toLp 2 (ψ (φ.symm z))) m y) =
      WithLp.toLp 2 (∑ i, cl (φ.symm y) (b i) *ᵥ
        (show Fin k → ℂ from mfderiv (𝓡 n) 𝓘(ℝ, Fin k → ℂ) ψ (φ.symm y) (b i))) := by
  have hd := mdifferentiable_of_mem_atlas (I := 𝓡 n) hφ
  set D : EuclideanSpace ℝ (Fin n) →L[ℝ] Fin k → ℂ :=
    (show TangentSpace (𝓡 n) (φ.symm y) →L[ℝ] Fin k → ℂ from
      mfderiv (𝓡 n) 𝓘(ℝ, Fin k → ℂ) ψ (φ.symm y)).comp (chartPush φ y) with hD
  have hu : HasFDerivAt (fun z => WithLp.toLp 2 (ψ (φ.symm z)))
      (((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => ℂ)).symm :
        (Fin k → ℂ) →L[ℝ] EuclideanSpace ℂ (Fin k)).comp D) y := by
    have h1 : HasMFDerivAt (𝓡 n) 𝓘(ℝ, Fin k → ℂ) (ψ ∘ φ.symm) y D :=
      hψ.hasMFDerivAt.comp y (hd.mdifferentiableAt_symm hy).hasMFDerivAt
    exact (((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => ℂ)).symm :
      (Fin k → ℂ) →L[ℝ] EuclideanSpace ℂ (Fin k)).hasFDerivAt.comp y
        (hasMFDerivAt_iff_hasFDerivAt.1 h1))
  -- the orthonormal basis in coordinates
  let P : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace (𝓡 n) (φ.symm y) :=
    LinearEquiv.ofBijective (chartPush φ y).toLinearMap
      ⟨fun a c hac => by
        have h1 := congrArg (mfderiv (𝓡 n) (𝓡 n) φ (φ.symm y))
          (show chartPush φ y a = chartPush φ y c from hac)
        have h2 := fun v => congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ]
          EuclideanSpace ℝ (Fin n) => L v) (hd.comp_symm_deriv hy)
        exact (h2 a).symm.trans (h1.trans (h2 c)),
      fun v => ⟨mfderiv (𝓡 n) (𝓡 n) φ (φ.symm y) v, by
        have h := hd.symm_comp_deriv (x := φ.symm y) (φ.map_target hy)
        rw [φ.right_inv hy] at h
        exact congrArg (fun L : TangentSpace (𝓡 n) (φ.symm y) →L[ℝ]
          TangentSpace (𝓡 n) (φ.symm y) => L v) h⟩⟩
  set a : Fin n → EuclideanSpace ℝ (Fin n) := fun i => P.symm (b i)
  have hPa : ∀ i, chartPush φ y (a i) = b i := fun i => P.apply_symm_apply (b i)
  have hab : ∀ i, (b.map P.symm) i = a i := fun i => rfl
  have hae : ∀ i j, chartMetric g.inner φ y (a i) (a j) = if i = j then 1 else 0 := fun i j => by
    change g.inner (φ.symm y) (chartPush φ y (a i)) (chartPush φ y (a j)) = _
    rw [hPa, hPa, hb]
  have hexp : ∀ v, ∑ i, chartMetric g.inner φ y v (a i) • a i = v := fun v => by
    conv_rhs => rw [← (b.map P.symm).sum_repr v]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hab]
    congr 1
    conv_lhs => rw [← (b.map P.symm).sum_repr v]
    simp only [map_sum, map_smul, _root_.sum_apply, FunLike.coe_smul, Pi.smul_apply, hab, hae,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  calc ∑ m, chartClifford g φ cl m y
        (dirDeriv (fun m => EuclideanSpace.single m (1 : ℝ))
          (fun z => WithLp.toLp 2 (ψ (φ.symm z))) m y)
      = ∑ m, WithLp.toLp 2 (cl (φ.symm y) (chartPush φ y (chartCoframe g φ m y)) *ᵥ
          D (EuclideanSpace.single m 1)) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [dirDeriv_eq _ hu, chartClifford, matrixRealCLM_apply]
        rfl
    _ = ∑ m, ∑ i, (a i m) • WithLp.toLp 2 (cl (φ.symm y) (b i) *ᵥ
          D (EuclideanSpace.single m 1)) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        conv_lhs => rw [← hexp (chartCoframe g φ m y)]
        simp only [chartMetric_chartCoframe hφ hy, map_sum, map_smul, hPa, sum_mulVec,
          smul_mulVec, WithLp.toLp_sum, WithLp.toLp_smul]
    _ = _ := by
        rw [Finset.sum_comm, WithLp.toLp_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hsum : ∑ m, a i m • EuclideanSpace.single m (1 : ℝ) = a i := by
          conv_rhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (a i)]
          simp
        simp only [← WithLp.toLp_smul, ← WithLp.toLp_sum, ← mulVec_smul, ← mulVec_sum, ← map_smul,
          ← map_sum, hsum]
        rw [hD, ContinuousLinearMap.comp_apply, hPa]
        rfl

end Manifold
