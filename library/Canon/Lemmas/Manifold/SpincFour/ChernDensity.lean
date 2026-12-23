/-
The Chern-Weil density of the determinant line of a spin-c structure.
-/
import Canon.Lemmas.Clifford.DimensionFour.Basic
import Canon.Lemmas.Manifold.HermitianLineConnection.ChernSquare
import Canon.Lemmas.Manifold.HodgeDecomposition.TopDensity
import Canon.Lemmas.Manifold.SelfDualForms.Wedge
import Canon.Lemmas.Manifold.SpincFour.Weitzenbock.Curvature

/-!
# The square of the first Chern class as the integral of a density

With `θ a b` the curvature of the determinant line on a positive orthonormal frame, the density is
`(4 π²)⁻¹` times the coefficient `θ ∧ θ` of the volume, and `c₁(L)²` is its integral.

## Main definitions

* `Manifold.SpincStructureFour.DeterminantConnection.chernDensity A`: the density.

## Main results

* `OrthonormalChart.chernDensity_point`: its value in a positive orthonormal chart.
* `DeterminantConnection.isChernSquare_iff_chernDensity`: `c₁(L)²` is its integral.
-/

open Module MeasureTheory Set
open scoped Manifold ContDiff Bundle

noncomputable section

namespace Manifold.SpincStructureFour

/-- The wedge product of two-forms is a continuous bilinear map. -/
private theorem exists_bilinear_wedgeAt_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∃ B : (E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] E [⋀^Fin (2 + 2)]→L[ℝ] ℝ,
      ∀ a b, B a b = wedgeAt a b := by
  refine ⟨LinearMap.mkContinuous₂ (LinearMap.mk₂ ℝ wedgeAt (fun a a' b => ?_) (fun c a b => ?_)
    (fun a b b' => ?_) (fun c a b => ?_)) 6 (fun a b => ?_), fun _ _ => rfl⟩
  · refine ContinuousAlternatingMap.ext fun v => ?_
    refine (wedgeAt_two_two_apply _ _ v).trans (Eq.trans ?_ (congrArg₂ (· + ·)
      (wedgeAt_two_two_apply a b v) (wedgeAt_two_two_apply a' b v)).symm)
    simp only [ContinuousAlternatingMap.add_apply]
    ring
  · refine ContinuousAlternatingMap.ext fun v => ?_
    refine (wedgeAt_two_two_apply _ _ v).trans (Eq.trans ?_ (congrArg (c * ·)
      (wedgeAt_two_two_apply a b v)).symm)
    simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    ring
  · refine ContinuousAlternatingMap.ext fun v => ?_
    refine (wedgeAt_two_two_apply _ _ v).trans (Eq.trans ?_ (congrArg₂ (· + ·)
      (wedgeAt_two_two_apply a b v) (wedgeAt_two_two_apply a b' v)).symm)
    simp only [ContinuousAlternatingMap.add_apply]
    ring
  · refine ContinuousAlternatingMap.ext fun v => ?_
    refine (wedgeAt_two_two_apply _ _ v).trans (Eq.trans ?_ (congrArg (c * ·)
      (wedgeAt_two_two_apply a b v)).symm)
    simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    ring
  · have hn : ∀ (f : E [⋀^Fin 2]→L[ℝ] ℝ) (x y : E), |f ![x, y]| ≤ ‖f‖ * (‖x‖ * ‖y‖) :=
      fun f x y => by simpa [Fin.prod_univ_two] using f.le_opNorm ![x, y]
    have t : ∀ x y z w : E,
        |a ![x, y] * b ![z, w]| ≤ ‖a‖ * ‖b‖ * (‖x‖ * ‖y‖ * ‖z‖ * ‖w‖) := fun x y z w => by
      rw [abs_mul]
      calc _ ≤ (‖a‖ * (‖x‖ * ‖y‖)) * (‖b‖ * (‖z‖ * ‖w‖)) :=
            mul_le_mul (hn a x y) (hn b z w) (abs_nonneg _) (by positivity)
        _ = _ := by ring
    apply ContinuousAlternatingMap.opNorm_le_bound
    · positivity
    · intro v
      change Fin 4 → E at v
      change ‖wedgeAt a b v‖ ≤ 6 * ‖a‖ * ‖b‖ * ∏ i : Fin 4, ‖v i‖
      rw [Fin.prod_univ_four, wedgeAt_two_two_apply a b v, Real.norm_eq_abs, abs_le]
      have t1 := abs_le.1 (t (v 0) (v 1) (v 2) (v 3))
      have t2 := abs_le.1 (t (v 0) (v 2) (v 3) (v 1))
      have t3 := abs_le.1 (t (v 0) (v 3) (v 1) (v 2))
      have t4 := abs_le.1 (t (v 1) (v 2) (v 0) (v 3))
      have t5 := abs_le.1 (t (v 3) (v 1) (v 0) (v 2))
      have t6 := abs_le.1 (t (v 2) (v 3) (v 0) (v 1))
      constructor
      · linarith [t1.1, t2.1, t3.1, t4.1, t5.1, t6.1]
      · linarith [t1.2, t2.2, t3.2, t4.2, t5.2, t6.2]

/-- The wedge product of two-forms is natural. -/
private theorem wedgeAt_two_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (a b : F [⋀^Fin 2]→L[ℝ] ℝ) (L : E →L[ℝ] F) :
    (wedgeAt a b).compContinuousLinearMap L =
      wedgeAt (a.compContinuousLinearMap L) (b.compContinuousLinearMap L) := by
  have h : ∀ (f : F [⋀^Fin 2]→L[ℝ] ℝ) (x y : E),
      f.compContinuousLinearMap L ![x, y] = f ![L x, L y] := fun f x y =>
    congrArg f (funext fun i => by fin_cases i <;> rfl)
  refine ContinuousAlternatingMap.ext fun v => ?_
  refine (wedgeAt_two_two_apply a b (fun i => L (v i))).trans
    (Eq.trans ?_ (wedgeAt_two_two_apply _ _ v).symm)
  simp only [h]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} {S : SpincStructureFour g o}

/-- The wedge square of a smooth two-form is smooth. -/
private theorem isSmoothForm_wedgeForms_self
    {β : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ} (hs : IsSmoothForm (𝓡 4) β) :
    IsSmoothForm (𝓡 4) (wedgeForms β β) := by
  obtain ⟨B, hB⟩ := exists_bilinear_wedgeAt_two (E := EuclideanSpace ℝ (Fin 4))
  intro x₀
  refine ((B.contDiff.comp_contDiffOn (hs x₀)).clm_apply (hs x₀)).congr fun z _ => ?_
  rw [Function.comp_apply, hB]
  exact wedgeAt_two_comp (E := EuclideanSpace ℝ (Fin 4)) (F := EuclideanSpace ℝ (Fin 4)) _ _ _

namespace DeterminantConnection

variable (A : DeterminantConnection S)

/-- The form `(i/2π) F` of the connection. -/
def chernForm : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ :=
  fun x => (-(2 * Real.pi)⁻¹) • A.curvature x

/-- It is `i/2π` times the curvature. -/
theorem hasCurvature_chernForm : A.lineConnection.HasCurvature A.chernForm := fun i x hx => by
  have h : A.curvature x = extDeriv (𝓡 4) (A.form i) x :=
    A.lineConnection.extDeriv_form_eq (S.indexAt x) i (S.mem_baseSet_at x) hx
  show extDeriv (𝓡 4) (A.form i) x = -((2 * Real.pi) • (-(2 * Real.pi)⁻¹) • A.curvature x)
  rw [← h, smul_smul, mul_neg, mul_inv_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero)]
  ext v
  simp only [ContinuousAlternatingMap.neg_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    neg_mul, one_mul, neg_neg]

/-- The density of the square of the first Chern class. -/
def chernDensity (x : M) : ℝ :=
  topDensity g o (wedgeForms A.chernForm A.chernForm) x

/-- The density is continuous. -/
theorem continuous_chernDensity : Continuous A.chernDensity :=
  continuous_topDensity
    (isSmoothForm_wedgeForms_self A.hasCurvature_chernForm.isSmoothForm)

/-- **The density on a positive orthonormal basis.** -/
theorem chernDensity_eq {x : M} {B : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) x)}
    (hB : ∀ i j, g.inner x (B i) (B j) = if i = j then 1 else 0)
    (hBo : (B.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm)).orientation =
      o.toFun x) :
    A.chernDensity x = (4 * Real.pi ^ 2)⁻¹ *
      CliffordFour.wedge (fun a b => A.curvature x ![B a, B b])
        (fun a b => A.curvature x ![B a, B b]) := by
  rw [chernDensity, ← apply_eq_topDensity hB hBo]
  refine (wedgeAt_two_two_apply
    (show EuclideanSpace ℝ (Fin 4) [⋀^Fin 2]→L[ℝ] ℝ from A.chernForm x)
    (show EuclideanSpace ℝ (Fin 4) [⋀^Fin 2]→L[ℝ] ℝ from A.chernForm x) B).trans ?_
  have hswap : ∀ a b, A.curvature x ![B b, B a] = -A.curvature x ![B a, B b] := fun a b =>
    (show EuclideanSpace ℝ (Fin 4) [⋀^Fin 2]→L[ℝ] ℝ from A.curvature x).apply_pair_swap _ _
  have hv : ∀ a b, (show EuclideanSpace ℝ (Fin 4) [⋀^Fin 2]→L[ℝ] ℝ from A.chernForm x)
      ![B a, B b] = -(2 * Real.pi)⁻¹ * A.curvature x ![B a, B b] := fun a b => rfl
  simp only [hv, CliffordFour.wedge, hswap 1 3]
  field_simp
  ring

variable [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- **The square of the first Chern class is the integral of its density.** -/
theorem isChernSquare_iff_chernDensity (q : ℝ) :
    A.lineConnection.IsChernSquare o q ↔
      q = ∫ x, A.chernDensity x ∂Riemannian.volumeMeasure g := by
  rw [A.hasCurvature_chernForm.isChernSquare_iff]
  exact Iff.of_eq (congrArg (q = ·) (integral_eq_integral_topDensity
    (isSmoothForm_wedgeForms_self A.hasCurvature_chernForm.isSmoothForm)))

end DeterminantConnection

namespace OrthonormalChart

variable (C : OrthonormalChart S) (A : DeterminantConnection S) {z : EuclideanSpace ℝ (Fin 4)}

/-- **The density in a positive orthonormal chart.** -/
theorem chernDensity_point (hz : z ∈ C.domain)
    {B : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) (C.point z))} (hB : ∀ a, B a = C.tangent a z)
    (hBo : (B.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm)).orientation =
      o.toFun (C.point z)) :
    A.chernDensity (C.point z) = (4 * Real.pi ^ 2)⁻¹ *
      CliffordFour.wedge (fun a b => C.lineCurvature A a b z)
        (fun a b => C.lineCurvature A a b z) := by
  rw [A.chernDensity_eq (B := B) (fun a b => by rw [hB, hB, inner_tangent hz]) hBo]
  simp only [hB, lineCurvature]

end OrthonormalChart

end Manifold.SpincStructureFour
